import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s37934 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195173) (lf 17181261866) (lf 57349)) (node (lf 1035920284480454790) (lf 927848738507571264) (lf 1153049061915164752) (lf 1035920284480454790)) (node (lf 140200551833759) (lf 8855337962174994251806) (lf 140200551833759) (lf 140200551833759)) (node (lf 15906709733) (lf 8707493781512778776584) (lf 15906709733) (lf 15906709733))) (node (node (lf 92918464454791) (lf 3359063) (lf 8560036937906308562980) (lf 92918464454791)) (node (lf 59927477755949) (lf 7379409277394614468624) (lf 59927477755949) (lf 59927477755949)) (node (lf 114912455598217) (lf 864785690750468140) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315497005) (lf 6493920523659648335884) (lf 7315497005) (lf 7315497005))) (node (node (lf 9346855575561) (lf 734170311808974864) (lf 7674692302657953431590) (lf 9346855575561)) (node (lf 35737416605737) (lf 8855446040869469945872) (lf 35737416605737) (lf 35737416605737)) (node (lf 62128917192781) (lf 131948912148526) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057856689) (lf 1153049057351761932) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10330573011789929414664) (lf 107212987891742) (lf 1153035865627951152) (lf 10330573011789929414664)) (node (lf 135802505339063) (lf 900803496411463704) (lf 135802505339063) (lf 135802505339063)) (node (lf 761931) (lf 9371873840927309676616) (lf 761931) (lf 761931)) (node (lf 14093884496544902398014) (lf 6493992585651732906004) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1597587) (lf 3326251) (lf 127555295051826) (lf 1597587)) (node (lf 97318121824421) (lf 109959216431171) (lf 97318121824421) (lf 97318121824421)) (node (lf 141300197728441) (lf 9372026940224896368670) (lf 141300197728441) (lf 141300197728441)) (node (lf 15638257831) (lf 127552476479496) (lf 15638257831) (lf 15638257831))) (node (node (lf 7379454317793767399556) (lf 3342691) (lf 8560081973902582349860) (lf 7379454317793767399556)) (node (lf 97318390243469) (lf 9371702673355143708688) (lf 97318390243469) (lf 97318390243469)) (node (lf 7181279307) (lf 864785691555921964) (lf 7181279307) (lf 7181279307)) (node (lf 69826438324303) (lf 130851279847436) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 97316511015053) (lf 900827137522073616) (lf 846777896424407082) (lf 97316511015053)) (node (lf 97318390276241) (lf 711652312061558808) (lf 97318390276241) (lf 97318390276241)) (node (lf 132505178546321) (lf 8855301946572114755638) (lf 132505178546321) (lf 132505178546321)) (node (lf 16577896691) (lf 130851414065166) (lf 16577896691) (lf 16577896691))) (node (node (lf 2080595987) (lf 864785697394393132) (lf 1153055656971763762) (lf 2080595987)) (node (lf 101717040758936) (lf 1143997876692516888) (lf 101717040758936) (lf 101717040758936)) (node (lf 778319) (lf 139646433427532) (lf 778319) (lf 778319)) (node (lf 141304358772929) (lf 9002812830075578630164) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 10000375941) (lf 3277119) (lf 127555966140476) (lf 10000375941)) (node (lf 128104984289417) (lf 113262784872526) (lf 128104984289417) (lf 128104984289417)) (node (lf 11953940559313576148996) (lf 927833887449923624) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 108807751456828358694338600) (lf 6494019600652427411464) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 9887797105876965343236) (lf 3375473) (lf 7010609514903689986084) (lf 9887797105876965343236)) (node (lf 26941189349391) (lf 1008885487811018768) (lf 26941189349391) (lf 26941189349391)) (node (lf 61028331806735) (lf 1144008871808434220) (lf 61028331806735) (lf 61028331806735)) (node (lf 1144046262788374758) (lf 828755799320117260) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 3422724115) (lf 878288798956634136) (lf 8560226092389193351210) (lf 3422724115)) (node (lf 3691405331) (lf 7600833261072361553944) (lf 3691405331) (lf 3691405331)) (node (lf 729159) (lf 9371954895824997842998) (lf 729159) (lf 729159)) (node (lf 8121147447) (lf 140749837549582) (lf 8121147447) (lf 8121147447))) (node (node (lf 122058542669966) (lf 1144021519279570988) (lf 1071986466035187820) (lf 122058542669966)) (node (lf 137451705614506) (lf 774706002426953758) (lf 137451705614506) (lf 137451705614506)) (node (lf 140752589668568) (lf 140747018493966) (lf 140752589668568) (lf 140752589668568)) (node (lf 3514795) (lf 12349374500) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11208351879) (lf 3424585) (lf 129756331606096) (lf 11208351879)) (node (lf 1053936882281627786) (lf 6346364587667236257808) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 57729259970569) (lf 9371846801737359360040) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040960235) (lf 7231970428395444469768) (lf 16040960235) (lf 16040960235))) (node (node (lf 43433863667727) (lf 3219847) (lf 1153055656032239652) (lf 43433863667727)) (node (lf 61026049777679) (lf 8855301925681393827856) (lf 61026049777679) (lf 61026049777679)) (node (lf 8781650092566125265038) (lf 1144014369366392878) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13577312605488510992464) (lf 855785093665898508) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 2080563207) (lf 1144003925751349272) (lf 7010609521500759752752) (lf 2080563207)) (node (lf 7852040213) (lf 819738700165857304) (lf 7852040213) (lf 7852040213)) (node (lf 1630359) (lf 8855365002464456196160) (lf 1630359) (lf 1630359)) (node (lf 1007731) (lf 90169885884436) (lf 1007731) (lf 1007731))) (node (node (lf 774711505958748292) (lf 139651063988270) (lf 8707908141265799938108) (lf 774711505958748292)) (node (lf 69823350956063) (lf 7379517371482252951582) (lf 69823350956063) (lf 69823350956063)) (node (lf 1892515) (lf 122607895871524) (lf 1892515) (lf 1892515)) (node (lf 3490065) (lf 114360350015526) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1106053) (lf 3162407) (lf 104465416306736) (lf 1106053)) (node (lf 26940786663461) (lf 1080971125838446656) (lf 8781713156148537688168) (lf 26940786663461)) (node (lf 1441187619047702576) (lf 1008893184392658974) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16443613413) (lf 81372987424776) (lf 16443613413) (lf 16443613413))) (node (node (lf 110512261111943) (lf 3318163) (lf 6936741473815424745508) (lf 110512261111943)) (node (lf 59926403915789) (lf 8855148803294062952464) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107668971721) (lf 1008900880973807660) (lf 128107668971721) (lf 128107668971721)) (node (lf 131957302051044) (lf 90169349013516) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 44531361898505) (lf 711647910458277904) (lf 1153051258119880742) (lf 44531361898505)) (node (lf 62126769446957) (lf 9372026932528314974224) (lf 62126769446957) (lf 62126769446957)) (node (lf 53331750363153) (lf 113257751363630) (lf 53331750363153) (lf 53331750363153)) (node (lf 141303419314385) (lf 81373390077966) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 101715094462613) (lf 92369915854888) (lf 8781713125362212110384) (lf 101715094462613)) (node (lf 135801968418983) (lf 1080947480969445400) (lf 135801968418983) (lf 135801968418983)) (node (lf 679963) (lf 1080973869785677896) (lf 679963) (lf 679963)) (node (lf 141304358985967) (lf 8707601874500905631764) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 1409359877) (lf 3457327) (lf 12617973820) (lf 1409359877)) (node (lf 97318121824393) (lf 1144024264971190339) (lf 97318121824393) (lf 97318121824393)) (node (lf 9445602264933595545776) (lf 7084324435803647606824) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16577781927) (lf 17180983304) (lf 16577781927) (lf 16577781927))) (node (node (lf 9597722763) (lf 3309929) (lf 828760198977306660) (lf 9597722763)) (node (lf 130304007577741) (lf 7379472327789397770256) (lf 130304007577741) (lf 130304007577741)) (node (lf 1053955576127045770) (lf 864785694508711980) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 110621361578709332567834670) (lf 6493992581253686394892) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 114910844559503) (lf 1008895936393117712) (lf 1062950678538584106) (lf 114910844559503)) (node (lf 132503030833297) (lf 7084306412609045069848) (lf 132503030833297) (lf 132503030833297)) (node (lf 1080987069898670224) (lf 900819989085880374) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16846315699) (lf 6936714440123032567822) (lf 16846315699) (lf 16846315699))) (node (node (lf 1540244) (lf 900827139401121836) (lf 1062952878501363772) (lf 1540244)) (node (lf 12819341483) (lf 7084306415907579953182) (lf 12819341483) (lf 12819341483)) (node (lf 1827023) (lf 1080987063925211232) (lf 1827023) (lf 1827023)) (node (lf 141304291655872) (lf 1098979474081218580) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 13221666949) (lf 3440961) (lf 17181409340) (lf 13221666949)) (node (lf 8560118009301034123400) (lf 123156242038880) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1630279) (lf 1144006672784932904) (lf 1630279) (lf 1630279)) (node (lf 132506789388457) (lf 7674611221371986198536) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9887797121270329483268) (lf 3482023) (lf 8781496945983028166692) (lf 9887797121270329483268)) (node (lf 61026184060967) (lf 7084369458605781860368) (lf 61026184060967) (lf 61026184060967)) (node (lf 100949364644900102929432590) (lf 8855446056262632734764) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1144045712696983758) (lf 1153014972490792972) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 97866602414227) (lf 89620398587928) (lf 8781713122063677227050) (lf 97866602414227)) (node (lf 12282388627) (lf 9371720692151699734552) (lf 12282388627) (lf 12282388627)) (node (lf 974919) (lf 900825483691229248) (lf 974919) (lf 974919)) (node (lf 16577880247) (lf 8560136005003482988558) (lf 16577880247) (lf 16577880247))) (node (node (lf 352291) (lf 109964249595950) (lf 7231979464182001549372) (lf 352291)) (node (lf 4362575917) (lf 774706005379743774) (lf 4362575917) (lf 4362575917)) (node (lf 827459) (lf 14966636582) (lf 827459) (lf 827459)) (node (lf 3227913) (lf 114360215797796) (lf 3227913) (lf 3227913)))) (node (node (node (lf 7305658333200028598407) (lf 3391821) (lf 129757942218856) (lf 7305658333200028598407)) (node (lf 26941055131661) (lf 7379382255796850196496) (lf 26941055131661) (lf 26941055131661)) (node (lf 99135164195684672269221896) (lf 92367030419496) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16846282987) (lf 8781496930589865377800) (lf 16846282987) (lf 16846282987))) (node (node (lf 87420906365063) (lf 3441021) (lf 828759099599880230) (lf 87420906365063)) (node (lf 91277957943850287122137102) (lf 8265042144118633463824) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 53331750412365) (lf 1008911876090232878) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507192107241) (lf 1098979473544347660) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10268893319) (lf 878296495940796446) (lf 8707709976285125509168) (lf 10268893319)) (node (lf 1387172460931350548) (lf 9371765728147973521432) (lf 1387172460931350548) (lf 1387172460931350548)) (node (lf 6510288969) (lf 1008911877701107776) (lf 6510288969) (lf 6510288969)) (node (lf 2089211) (lf 97866467393556) (lf 2089211) (lf 2089211))) (node (node (lf 1026915284114751620) (lf 1008906383028650038) (lf 9003074060844199149628) (lf 1026915284114751620)) (node (lf 69823216607263) (lf 819742001653530654) (lf 69823216607263) (lf 69823216607263)) (node (lf 1990851) (lf 140752455090226) (lf 1990851) (lf 1990851)) (node (lf 3408153) (lf 134151559610406) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1597573) (lf 3326247) (lf 129754184122416) (lf 1597573)) (node (lf 57727649128487) (lf 927851485340483656) (lf 1153052362329145452) (lf 57727649128487)) (node (lf 175926223028272) (lf 8265069173412979130398) (lf 175926223028272) (lf 175926223028272)) (node (lf 16443547813) (lf 91268592222216) (lf 16443547813) (lf 16443547813))) (node (node (lf 110511187435657) (lf 3473761) (lf 8781415881189735350308) (lf 110511187435657)) (node (lf 97318390292621) (lf 756683905322778640) (lf 97318390292621) (lf 97318390292621)) (node (lf 8560262142083443769540) (lf 7084369473998944649260) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 130307833233580) (lf 97865930522636) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 44533509398541) (lf 79169333870608) (lf 7231916403891613597738) (lf 44533509398541)) (node (lf 62125695639569) (lf 711652307095502872) (lf 62125695639569) (lf 62125695639569)) (node (lf 123709085573321) (lf 1144037459110920238) (lf 123709085573321) (lf 123709085573321)) (node (lf 9445818464107210014928) (lf 96766553096206) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 119309428007061) (lf 1008898686447255592) (lf 1153055656837546032) (lf 119309428007061)) (node (lf 9076653868811560468630) (lf 8855364980474223640600) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827019) (lf 1080977167783411788) (lf 1827019) (lf 1827019)) (node (lf 141304358887615) (lf 828755799856988180) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 4630618117) (lf 3326257) (lf 15570763880) (lf 4630618117)) (node (lf 101716705222821) (lf 8053686307) (lf 101716705222821) (lf 101716705222821)) (node (lf 565315) (lf 8264916056523206393896) (lf 565315) (lf 565315)) (node (lf 66528037642341) (lf 828752500516749320) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 13624270987) (lf 3244397) (lf 1153019372147982372) (lf 13624270987)) (node (lf 6936768500368374268044) (lf 8855211853688846254096) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 59928551661581) (lf 8265042159511796252716) (lf 59928551661581) (lf 59928551661581)) (node (lf 140203907735787) (lf 8707601870102859120652) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 114910844559497) (lf 1080943082922860560) (lf 7674692304856976687146) (lf 114910844559497)) (node (lf 132504104607889) (lf 8855193843688383250456) (lf 132504104607889) (lf 132504104607889)) (node (lf 14564237461) (lf 1080963973643862070) (lf 14564237461) (lf 14564237461)) (node (lf 958579) (lf 828755799454334990) (lf 958579) (lf 958579))) (node (node (lf 1302559) (lf 927848737165393964) (lf 1062953978012991550) (lf 1302559)) (node (lf 16845873323) (lf 8264898036627138740254) (lf 16845873323) (lf 16845873323)) (node (lf 12986944728738600517712) (lf 14966390792) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3162371) (lf 1153035863748902932) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2617319431) (lf 3547567) (lf 134153170223166) (lf 2617319431)) (node (lf 58827026571307) (lf 1144037459110920259) (lf 58827026571307) (lf 58827026571307)) (node (lf 13490512007) (lf 8265006128515753967656) (lf 13490512007) (lf 13490512007)) (node (lf 8855486620552901755048) (lf 7231916385199915925512) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 9731940485) (lf 3375481) (lf 8560172045895129923620) (lf 9731940485)) (node (lf 34637770743847) (lf 8264961079325340647440) (lf 34637770743847) (lf 34637770743847)) (node (lf 114912858300559) (lf 9372026947921477763116) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129856946225) (lf 7231916387398939181068) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1220755) (lf 107212584878104) (lf 8707664940288851722288) (lf 1220755)) (node (lf 4094058517) (lf 83567984361496) (lf 4094058517) (lf 4094058517)) (node (lf 1827033) (lf 900825486644019264) (lf 1827033) (lf 1827033)) (node (lf 1144050111280365750) (lf 7674701296663068655630) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1400995) (lf 123156241842222) (lf 7674728343549600366652) (lf 1400995)) (node (lf 1548461) (lf 900806791724908574) (lf 1548461) (lf 1548461)) (node (lf 1892581) (lf 14966734898) (lf 1892581) (lf 1892581)) (node (lf 3195149) (lf 134151425392676) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13745036271621) (lf 3359055) (lf 130857722298476) (lf 13745036271621)) (node (lf 59926403964965) (lf 8855121781696298680336) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912455614661) (lf 9371873823335123632168) (lf 114912455614661) (lf 114912455614661)) (node (lf 15772246187) (lf 1153035862943596552) (lf 15772246187) (lf 15772246187))) (node (node (lf 113810124955783) (lf 3359103) (lf 8707655927592038826022) (lf 113810124955783)) (node (lf 26941189365777) (lf 927820693310636048) (lf 26941189365777) (lf 26941189365777)) (node (lf 62127843434569) (lf 109956263641134) (lf 62127843434569) (lf 62127843434569)) (node (lf 141303419363561) (lf 7674692288364302270476) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10671546503) (lf 900809546275553310) (lf 8707718983484380266544) (lf 10671546503)) (node (lf 11437512780695877238806) (lf 8265006119719660945432) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 5973286937) (lf 1144019866925072448) (lf 5973286937) (lf 5973286937)) (node (lf 1711434936395595868) (lf 107762072190996) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 88859811120685952419553314) (lf 107214598504502) (lf 8781713133058793504830) (lf 88859811120685952419553314)) (node (lf 12953575583) (lf 7600923336363444011038) (lf 12953575583) (lf 12953575583)) (node (lf 7315726437) (lf 140752455172156) (lf 7315726437) (lf 7315726437)) (node (lf 3522841) (lf 12349423658) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1597575) (lf 3195179) (lf 12349489202) (lf 1597575)) (node (lf 57727112224777) (lf 1080973872671359048) (lf 57727112224777) (lf 57727112224777)) (node (lf 106115691389105) (lf 8855446048566051340318) (lf 106115691389105) (lf 106115691389105)) (node (lf 7449927719) (lf 12349145096) (lf 7449927719) (lf 7449927719))) (node (node (lf 7379382255801213173892) (lf 3162467) (lf 828759099465662500) (lf 7379382255801213173892)) (node (lf 130303739125925) (lf 756683907336044560) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560262142083443769480) (lf 8855256905078282829868) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 69826572574823) (lf 107761535320076) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10035389090457605750796) (lf 864780748316999696) (lf 9002803834970951778346) (lf 10035389090457605750796)) (node (lf 91882494582086001678942224) (lf 711652309108768792) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 123709085573265) (lf 7379562420672666271798) (lf 123709085573265) (lf 123709085573265)) (node (lf 9445818463007429755056) (lf 104463134605326) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 972878684850667668) (lf 94562496659500) (lf 140749837844530) (lf 972878684850667668)) (node (lf 106115288604825) (lf 1008889887468552216) (lf 106115288604825) (lf 106115288604825)) (node (lf 6510321741) (lf 123153356161100) (lf 6510321741) (lf 6510321741)) (node (lf 9445881518900173848766) (lf 8707655917696434176020) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 9463472261) (lf 3359031) (lf 2097336) (lf 9463472261)) (node (lf 128105521160357) (lf 139651063988300) (lf 128105521160357) (lf 128105521160357)) (node (lf 1630403) (lf 819747494782418984) (lf 1630403) (lf 1630403)) (node (lf 62129453998121) (lf 8707601867903835865096) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 42332338626571) (lf 3211631) (lf 1044936279626416164) (lf 42332338626571)) (node (lf 8707709974640019669132) (lf 864770297587679248) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939109294114947084) (lf 927836086473424940) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 140203907735759) (lf 6936723446222775697420) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 936845489248256140) (lf 79172890812432) (lf 1153024870108856362) (lf 936845489248256140)) (node (lf 1080969475564863632) (lf 6715389545532692463640) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 14497120404) (lf 8855364996966898057270) (lf 14497120404) (lf 14497120404)) (node (lf 2023543) (lf 7010555459613533536270) (lf 2023543) (lf 2023543))) (node (node (lf 10551960982613777367054) (lf 1080971124496269356) (lf 1098992670636671056) (lf 10551960982613777367054)) (node (lf 104466222563498) (lf 774706000413687838) (lf 104466222563498) (lf 104466222563498)) (node (lf 1585320401457315920) (lf 1004407179904008204) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3293443) (lf 91270471270436) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10134560903) (lf 3293509) (lf 129755526299716) (lf 10134560903)) (node (lf 10994736873683535806474) (lf 1144046257687216240) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8486430125394151096454) (lf 7600959370658021179432) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925227) (lf 1153018270757289992) (lf 1925227) (lf 1925227))) (node (node (lf 1171471) (lf 3473785) (lf 8781695104366632828964) (lf 1171471)) (node (lf 61027123585067) (lf 7379562399781945344016) (lf 61027123585067) (lf 61027123585067)) (node (lf 131405532717199) (lf 927841584031383598) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129722695761) (lf 828760197366693900) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1220741) (lf 1008913529116033048) (lf 1044936280431722544) (lf 1220741)) (node (lf 7852154901) (lf 83570937151512) (lf 7852154901) (lf 7852154901)) (node (lf 1827015) (lf 1080969471202000960) (lf 1827015) (lf 1827015)) (node (lf 1693419988264484952) (lf 1153035863346249742) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 2751766533) (lf 8053440547) (lf 8560226102284798001212) (lf 2751766533)) (node (lf 35738356211743) (lf 1080950779504082974) (lf 35738356211743) (lf 35738356211743)) (node (lf 1876131) (lf 14966980688) (lf 1876131) (lf 1876131)) (node (lf 3326223) (lf 97867675353126) (lf 3326223) (lf 3326223)))) (node (node (node (lf 40134926082057) (lf 3490127) (lf 17181868148) (lf 40134926082057)) (node (lf 33538393350181) (lf 6346391609265000529936) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912455614601) (lf 1080956277599633448) (lf 114912455614601) (lf 114912455614601)) (node (lf 7584194637) (lf 78074720927756) (lf 7584194637) (lf 7584194637))) (node (node (lf 927828394321764490) (lf 3473791) (lf 1044936279760633894) (lf 927828394321764490)) (node (lf 62125695688745) (lf 1143993478645645328) (lf 62125695688745) (lf 62125695688745)) (node (lf 62127843434513) (lf 109959216431150) (lf 62127843434513) (lf 62127843434513)) (node (lf 141303419363505) (lf 1153024868095590412) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 13745439023113) (lf 1008895937332641822) (lf 8707746005082144538672) (lf 13745439023113)) (node (lf 101717107957911) (lf 900803493458673688) (lf 101717107957911) (lf 101717107957911)) (node (lf 1777817) (lf 1144024264971223112) (lf 1777817) (lf 1777817)) (node (lf 1711431637323710524) (lf 130851816718356) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 100616656707719) (lf 900827140743299136) (lf 9003074065242245660740) (lf 100616656707719)) (node (lf 140200686117023) (lf 9371810767442782191646) (lf 140200686117023) (lf 140200686117023)) (node (lf 7852630117) (lf 6051162634893771505672) (lf 7852630117) (lf 7852630117)) (node (lf 3473695) (lf 114360618450986) (lf 3473695) (lf 3473695)))))) (node (node (node (node (node (lf 90117) (lf 3227941) (lf 97868346441776) (lf 90117)) (node (lf 8486322021408760414342) (lf 1008911880586788928) (lf 8781713142954398154832) (lf 8486322021408760414342)) (node (lf 1144019871287656606) (lf 900806794946347038) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 16443580645) (lf 1152998479547695112) (lf 16443580645) (lf 16443580645))) (node (node (lf 110510650499207) (lf 3424599) (lf 6494019616045590200356) (lf 110510650499207)) (node (lf 59926672416781) (lf 711647911062257680) (lf 59926672416781) (lf 59926672416781)) (node (lf 128107668906181) (lf 900814488306303020) (lf 128107668906181) (lf 128107668906181)) (node (lf 110016382146554406048989228) (lf 828743704692031500) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 26939175854093) (lf 684626312694005776) (lf 8560136018197622521894) (lf 26939175854093)) (node (lf 26941055115281) (lf 1008885489422041104) (lf 26941055115281) (lf 26941055115281)) (node (lf 53331750395921) (lf 8053686318) (lf 53331750395921) (lf 53331750395921)) (node (lf 141303419347153) (lf 1153051256375050252) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1261056275853262856) (lf 1144021518340046878) (lf 8707908134668730171440) (lf 1261056275853262856)) (node (lf 101717107859607) (lf 9371846792941266337816) (lf 101717107859607) (lf 101717107859607)) (node (lf 1007709) (lf 8855446071655795523656) (lf 1007709) (lf 1007709)) (node (lf 14093884496544365527102) (lf 6567779561946705330196) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 7158066364012550996100) (lf 3391789) (lf 129754318340146) (lf 7158066364012550996100)) (node (lf 101716168335525) (lf 109964249989192) (lf 101716168335525) (lf 101716168335525)) (node (lf 141300197728433) (lf 1144001175227400222) (lf 141300197728433) (lf 141300197728433)) (node (lf 16577847527) (lf 129751499767816) (lf 16577847527) (lf 16577847527))) (node (node (lf 1006739467) (lf 3178857) (lf 8707655926492527198244) (lf 1006739467)) (node (lf 130304007577765) (lf 774698303832293392) (lf 130304007577765) (lf 130304007577765)) (node (lf 5167996939) (lf 7600923344060025405484) (lf 5167996939) (lf 5167996939)) (node (lf 69826438291535) (lf 134149814779916) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 114908697059469) (lf 79169938022416) (lf 882806693443436586) (lf 114908697059469)) (node (lf 132503030833321) (lf 9371657641756916432920) (lf 132503030833321) (lf 132503030833321)) (node (lf 132506252353681) (lf 864791192066850870) (lf 132506252353681) (lf 132506252353681)) (node (lf 16846332147) (lf 134149948997646) (lf 16846332147) (lf 16846332147))) (node (node (lf 2080595979) (lf 864785690951942188) (lf 855787295641944124) (lf 2080595979)) (node (lf 864792845495894168) (lf 6346436652957855711262) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1040479) (lf 8855446074954330406990) (lf 1040479) (lf 1040479)) (node (lf 141303419248833) (lf 1153019371074240532) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 11074117765) (lf 3350935) (lf 129754989428796) (lf 11074117765)) (node (lf 128105521160329) (lf 1144027568137027662) (lf 128105521160329) (lf 128105521160329)) (node (lf 15369576645) (lf 1008898681950552104) (lf 15369576645) (lf 15369576645)) (node (lf 132506789404873) (lf 828755799051681800) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 81000834017446539126980612) (lf 3408241) (lf 7674692301558441803812) (lf 81000834017446539126980612)) (node (lf 61026184060971) (lf 1080943082922688528) (lf 61026184060971) (lf 61026184060971)) (node (lf 100949364644900102929465414) (lf 8265069181109560524844) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1080995317913796814) (lf 6936741460621285212172) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10134659219) (lf 878294296514854936) (lf 8707800044979138199594) (lf 10134659219)) (node (lf 7717969971) (lf 8264916047727113371672) (lf 7717969971) (lf 7717969971)) (node (lf 974937) (lf 1080963974181027894) (lf 974937) (lf 974937)) (node (lf 8523800679) (lf 7010609502809062080526) (lf 8523800679) (lf 8523800679))) (node (node (lf 999903581552427150) (lf 100066497314862) (lf 1099008063799459948) (lf 999903581552427150)) (node (lf 1548349) (lf 7600833264370896437278) (lf 1548349) (lf 1548349)) (node (lf 140752589668560) (lf 14966489108) (lf 140752589668560) (lf 140752589668560)) (node (lf 3547567) (lf 103365099356196) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355835527) (lf 3457353) (lf 130855843250256) (lf 13355835527)) (node (lf 1417261) (lf 684626311284719632) (lf 1417261) (lf 1417261)) (node (lf 57729796874249) (lf 927833887450169384) (lf 57729796874249) (lf 57729796874249)) (node (lf 16846266603) (lf 7674692286165279014920) (lf 16846266603) (lf 16846266603))) (node (node (lf 81605370723237347941498886) (lf 3375485) (lf 828755801064947750) (lf 81605370723237347941498886)) (node (lf 61027123585039) (lf 864770301345923088) (lf 61027123585039) (lf 61027123585039)) (node (lf 8781650092016033906830) (lf 900825483422728238) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13577312605488510795824) (lf 882806691430170636) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 3691241495) (lf 774706000279396382) (lf 7231970450385677025328) (lf 3691241495)) (node (lf 1387172460931465252) (lf 8264961083723387158552) (lf 1387172460931465252) (lf 1387172460931465252)) (node (lf 2023575) (lf 927847084408291392) (lf 2023575) (lf 2023575)) (node (lf 1007723) (lf 91269397528596) (lf 1007723) (lf 1007723))) (node (node (lf 1026915284316102818) (lf 900819985864507427) (lf 8781695117560772362300) (lf 1026915284316102818)) (node (lf 34638307647519) (lf 819741998700740638) (lf 34638307647519) (lf 34638307647519)) (node (lf 1990891) (lf 140752454975524) (lf 1990891) (lf 1990891)) (node (lf 3522833) (lf 127554489745446) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1138821) (lf 3211559) (lf 107763951239216) (lf 1138821)) (node (lf 22542605918217) (lf 105564055994432) (lf 1153051262549065832) (lf 22542605918217)) (node (lf 1441187619047702576) (lf 1080950779504328734) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15906676933) (lf 6936642379230459625480) (lf 15906676933) (lf 15906676933))) (node (node (lf 84122371432581) (lf 3375457) (lf 7674611236765148987428) (lf 84122371432581)) (node (lf 59927477723149) (lf 711647914015047696) (lf 59927477723149) (lf 59927477723149)) (node (lf 119311039013001) (lf 1080958476085477420) (lf 119311039013001) (lf 119311039013001)) (node (lf 1080994218402152620) (lf 91268860657676) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 44533509398543) (lf 878288798419763216) (lf 6567833617236861780010) (lf 44533509398543)) (node (lf 62125695672337) (lf 1143993478646005776) (lf 62125695672337) (lf 62125695672337)) (node (lf 62127843385361) (lf 1144027563506122798) (lf 62127843385361) (lf 62127843385361)) (node (lf 141303419314353) (lf 90169483231246) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 101715094462601) (lf 819747502097350696) (lf 9003074054247129382960) (lf 101715094462601)) (node (lf 105015642742935) (lf 83570937397272) (lf 105015642742935) (lf 105015642742935)) (node (lf 1007691) (lf 9372026963314640552008) (lf 1007691) (lf 1007691)) (node (lf 141304358985919) (lf 9002749779680795328532) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 2483101701) (lf 3178801) (lf 12752191550) (lf 2483101701)) (node (lf 128104984289447) (lf 113262784528460) (lf 128104984289447) (lf 128104984289447)) (node (lf 1153027620231151800) (lf 7379472340983537303592) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15503777959) (lf 6125057697579801018376) (lf 15503777959) (lf 15503777959))) (node (node (lf 11476770955) (lf 3342697) (lf 6936777502612443775012) (lf 11476770955)) (node (lf 103915460010125) (lf 774698305845559312) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928820162629) (lf 9371810775139363586092) (lf 59928820162629) (lf 59928820162629)) (node (lf 110620845065368920025317422) (lf 6567779557548658819084) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 97316510998665) (lf 1008885487811190800) (lf 1098979475557613610) (lf 97316510998665)) (node (lf 106114751733905) (lf 756688305382555672) (lf 106114751733905) (lf 106114751733905)) (node (lf 1080987069898621072) (lf 9371846809433940754486) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 1126035163149394098) (lf 8560027918612425900046) (lf 1126035163149394098) (lf 1126035163149394098))) (node (node (lf 1540236) (lf 94568939356204) (lf 1098981675520393276) (lf 1540236)) (node (lf 16845889725) (lf 7379454321087469649950) (lf 16845889725) (lf 16845889725)) (node (lf 2089183) (lf 9372026976508780085344) (lf 2089183) (lf 2089183)) (node (lf 1157564758318907584) (lf 9002857866071852417044) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 13221798021) (lf 3473729) (lf 114361960628286) (lf 13221798021)) (node (lf 8560118009301034107016) (lf 123158389522528) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 5302198343) (lf 9371765736944066543656) (lf 5302198343) (lf 5302198343)) (node (lf 132506789159081) (lf 8560054936911655288840) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 9731940491) (lf 3506545) (lf 9002857874867945439268) (lf 9731940491)) (node (lf 34637904994319) (lf 7379517363785671557136) (lf 34637904994319) (lf 34637904994319)) (node (lf 100949364644899552838074382) (lf 1008900882584829996) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1974385) (lf 6567833600744187363340) (lf 1974385) (lf 1974385))) (node (node (lf 1220629) (lf 107212584632344) (lf 9003074050948594499626) (lf 1220629)) (node (lf 16308953267) (lf 819738698689396760) (lf 16308953267) (lf 16308953267)) (node (lf 581655) (lf 7600959383852160712768) (lf 581655) (lf 581655)) (node (lf 17114783975) (lf 8707709957593427836942) (lf 17114783975) (lf 17114783975))) (node (node (lf 417827) (lf 5100650531) (lf 8707718990081450033212) (lf 417827)) (node (lf 499757) (lf 9371720695450234617886) (lf 499757) (lf 499757)) (node (lf 876647) (lf 14966669354) (lf 876647) (lf 876647)) (node (lf 3293449) (lf 127554355527716) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1122313) (lf 3440973) (lf 130857453863016) (lf 1122313)) (node (lf 59926672416811) (lf 684626313297985552) (lf 59926672416811) (lf 59926672416811)) (node (lf 99135754527523827993837576) (lf 1144006672785178664) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16040943819) (lf 1153024867827154952) (lf 16040943819) (lf 16040943819))) (node (node (lf 113809185431687) (lf 3473789) (lf 6936768496512700645414) (lf 113809185431687)) (node (lf 1450033) (lf 8855337954478412857360) (lf 1450033) (lf 1450033)) (node (lf 62127843434573) (lf 1080969471201902638) (lf 62127843434573) (lf 62127843434573)) (node (lf 141303419363565) (lf 140749837533196) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 12282175639) (lf 89620801241118) (lf 8781496952580097933360) (lf 12282175639)) (node (lf 1499191) (lf 7379562404179991855128) (lf 1499191) (lf 1499191)) (node (lf 8120967257) (lf 9371954901322555981888) (lf 8120967257) (lf 8120967257)) (node (lf 2056435) (lf 12349243412) (lf 2056435) (lf 2056435))) (node (node (lf 1368103) (lf 1008913531129298998) (lf 1153051259596275772) (lf 1368103)) (node (lf 11732696719620923899950) (lf 9371765731446508404766) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 1990819) (lf 127555697705043) (lf 1990819) (lf 1990819)) (node (lf 3424537) (lf 17181229094) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1138823) (lf 3424553) (lf 130853695766576) (lf 1138823)) (node (lf 57727112241161) (lf 927851487487967304) (lf 1153055660864077932) (lf 57727112241161)) (node (lf 175926223011888) (lf 8855364983772758523934) (lf 175926223011888) (lf 175926223011888)) (node (lf 15369543845) (lf 93467615510536) (lf 15369543845) (lf 15369543845))) (node (node (lf 110512261177481) (lf 3490145) (lf 9002776810074652622884) (lf 110512261177481)) (node (lf 130304007577771) (lf 6715371526736136437776) (lf 130304007577771) (lf 130304007577771)) (node (lf 7969930299079227113608) (lf 7379517379178834346028) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 131957302001836) (lf 12349177868) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 44533509398537) (lf 107212047761424) (lf 7674638261661448142890) (lf 44533509398537)) (node (lf 62126769446929) (lf 6715326495137909162008) (lf 62126769446929) (lf 62126769446929)) (node (lf 132505178595529) (lf 131949449314350) (lf 132505178595529) (lf 132505178595529)) (node (lf 9445818464107210014896) (lf 97866064740366) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 119309428007049) (lf 1144006675268616232) (lf 846777896961278002) (lf 119309428007049)) (node (lf 106115288719529) (lf 927825094175735832) (lf 106115288719529) (lf 106115288719529)) (node (lf 2056415) (lf 113257751363660) (lf 2056415) (lf 2056415)) (node (lf 9445881521099734106334) (lf 8707628896098669903892) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 2483200005) (lf 3326259) (lf 15839199340) (lf 2483200005)) (node (lf 97318121808009) (lf 8053686339) (lf 97318121808009) (lf 97318121808009)) (node (lf 581699) (lf 8855211866882985787432) (lf 581699) (lf 581699)) (node (lf 66527500738633) (lf 6936714436824497684488) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 13624500363) (lf 3309933) (lf 846777896021753892) (lf 13624500363)) (node (lf 8707709976289488486564) (lf 774698308798349328) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344827939109294114947140) (lf 8855337969871575646252) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507192090831) (lf 1153011673955860492) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 792713258540826760) (lf 1080971122617221136) (lf 8560136020396645777450) (lf 792713258540826760)) (node (lf 864788446778294416) (lf 756688308335345688) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 16443449493) (lf 100063611813942) (lf 16443449493) (lf 16443449493)) (node (lf 991349) (lf 6936741461720796839950) (lf 991349) (lf 991349))) (node (node (lf 10551960965571011592206) (lf 1008900885470511148) (lf 1062957276547874884) (lf 10551960965571011592206)) (node (lf 12819259563) (lf 8855193846986918133790) (lf 12819259563) (lf 12819259563)) (node (lf 12986944728738600517712) (lf 14966423564) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3195139) (lf 1153049057888632852) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2617368583) (lf 3178821) (lf 17181425726) (lf 2617368583)) (node (lf 10994466657705893576714) (lf 1144037463741677664) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 15503843527) (lf 8855301938875533361192) (lf 15503843527) (lf 15503843527)) (node (lf 1049465172316979368) (lf 7674638242969750470664) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 11611021453) (lf 3408249) (lf 8560226089090658467876) (lf 11611021453)) (node (lf 25841409253391) (lf 8855256889685120040976) (lf 25841409253391) (lf 25841409253391)) (node (lf 131405666967695) (lf 1144008871808794668) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129856913489) (lf 8560081960708442816524) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10268876933) (lf 927848735823216664) (lf 1153019372953288752) (lf 10268876933)) (node (lf 7852236851) (lf 927825091356901400) (lf 7852236851) (lf 7852236851)) (node (lf 1777863) (lf 9371846814931498893376) (lf 1777863) (lf 1777863)) (node (lf 13872496543863466164312) (lf 8707718964792682594318) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1466531) (lf 123158389325870) (lf 8560172059089269456956) (lf 1466531)) (node (lf 12953559213) (lf 86866519244830) (lf 12953559213) (lf 12953559213)) (node (lf 1925349) (lf 1827000) (lf 1925349) (lf 1925349)) (node (lf 3244301) (lf 17181212708) (lf 3244301) (lf 3244301)))) (node (node (node (lf 22541666230281) (lf 3408207) (lf 134156257230956) (lf 22541666230281)) (node (lf 33538124898317) (lf 684626316250775568) (lf 33538124898317) (lf 33538124898317)) (node (lf 128106595147973) (lf 8855446054063609479208) (lf 128106595147973) (lf 128106595147973)) (node (lf 9224444023324234301610) (lf 8707908112678497615880) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 711647915559436422) (lf 3383707) (lf 1153018272770555942) (lf 711647915559436422)) (node (lf 62125695688749) (lf 1008885487811264528) (lf 62125695688749) (lf 62125695688749)) (node (lf 44535523123217) (lf 927851479636181038) (lf 44535523123217) (lf 44535523123217)) (node (lf 132507192074449) (lf 8560136003903971360780) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12282224791) (lf 900827138461597726) (lf 9002866888664269963312) (lf 12282224791)) (node (lf 11437512784544503480342) (lf 8855301930079440338968) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 8120901657) (lf 1008916274136842312) (lf 8120901657) (lf 8120901657)) (node (lf 1711434936395595836) (lf 114359142055956) (lf 1711434936395595836) (lf 1711434936395595836))) (node (node (lf 88859811084653856798556166) (lf 900825483422728227) (lf 8707800059272789360708) (lf 88859811084653856798556166)) (node (lf 17114341567) (lf 8265006123018195828766) (lf 17114341567) (lf 17114341567)) (node (lf 7852597349) (lf 1062977062656868435) (lf 7852597349) (lf 7852597349)) (node (lf 3359007) (lf 103365502009386) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204363) (lf 3244331) (lf 103366038880306) (lf 1204363)) (node (lf 57727649128457) (lf 1080973874818842696) (lf 57727649128457) (lf 57727649128457)) (node (lf 141300197744825) (lf 1008893186003435550) (lf 141300197744825) (lf 141300197744825)) (node (lf 16040927463) (lf 103363220307976) (lf 16040927463) (lf 16040927463))) (node (node (lf 7379454313395251101828) (lf 3195235) (lf 6936768495413189017636) (lf 7379454313395251101828)) (node (lf 103915460059277) (lf 8264898028930557345808) (lf 103915460059277) (lf 103915460059277)) (node (lf 8560262142083443753096) (lf 819749698234925100) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 69826572574799) (lf 114358605185036) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10035389090457605750792) (lf 864770297789153296) (lf 1153018273038991402) (lf 10035389090457605750792)) (node (lf 91882494649641645491159056) (lf 7600770210677578252312) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 132505178595473) (lf 864791189114060854) (lf 132505178595473) (lf 132505178595473)) (node (lf 1990771) (lf 114358739402766) (lf 1990771) (lf 1990771))) (node (node (lf 7969822186296669536392) (lf 107213926809644) (lf 9002857882564526833714) (lf 7969822186296669536392)) (node (lf 864792845495894168) (lf 9371954879332323426328) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 794717) (lf 1144037459110920268) (lf 794717) (lf 794717)) (node (lf 9408965512754617893054) (lf 1153018271562596372) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 10000343173) (lf 3424567) (lf 104466221613116) (lf 10000343173)) (node (lf 128104447385737) (lf 1008919579315667022) (lf 128104447385737) (lf 128104447385737)) (node (lf 1663171) (lf 864783491727212584) (lf 1663171) (lf 1663171)) (node (lf 66527500509225) (lf 6494001586253917896712) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 42332338626565) (lf 3244399) (lf 1062950678135930916) (lf 42332338626565)) (node (lf 8707709976289488437388) (lf 900799095143514128) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344827939107644646129676) (lf 1008900880974053420) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 140203773485263) (lf 1153012773467504652) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 936845489248256136) (lf 107212048367632) (lf 7674728333653995716650) (lf 936845489248256136)) (node (lf 1080969475564830864) (lf 7084324427007554584600) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 16376332436) (lf 927841586850152502) (lf 16376332436) (lf 16376332436)) (node (lf 8121147507) (lf 8707655914397899292686) (lf 8121147507) (lf 8121147507))) (node (node (lf 105014031999119) (lf 94568939716652) (lf 1062977067757174888) (lf 105014031999119)) (node (lf 137451705696434) (lf 6715389548831227346974) (lf 137451705696434) (lf 137451705696434)) (node (lf 141302345441489) (lf 1004410478438940684) (lf 141302345441489) (lf 141302345441489)) (node (lf 3326211) (lf 93469494558756) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11208302727) (lf 3342661) (lf 134153572876356) (lf 11208302727)) (node (lf 10994736874783047434250) (lf 139651063988344) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1646665) (lf 8265042157312772997160) (lf 1646665) (lf 1646665)) (node (lf 7449976939) (lf 846777894142705672) (lf 7449976939) (lf 7449976939))) (node (node (lf 25840603766799) (lf 3506553) (lf 8781713118765142343716) (lf 25840603766799)) (node (lf 61026049810447) (lf 864770298393133072) (lf 61026049810447) (lf 61026049810447)) (node (lf 8781650092566125297862) (lf 1008906378532012078) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129722695729) (lf 8707664920497642422284) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1237015) (lf 1080953530968047640) (lf 1062950678941237296) (lf 1237015)) (node (lf 4093943829) (lf 1143997876691910680) (lf 4093943829) (lf 4093943829)) (node (lf 2023647) (lf 105561169952832) (lf 2023647) (lf 2023647)) (node (lf 1693419988130267224) (lf 1153049057485979662) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 88255274378863047984037892) (lf 8053612590) (lf 8707800054874742849596) (lf 88255274378863047984037892)) (node (lf 69823350956087) (lf 86869472034846) (lf 69823350956087) (lf 69823350956087)) (node (lf 1925351) (lf 15839518828) (lf 1925351) (lf 1925351)) (node (lf 3375377) (lf 12349390886) (lf 3375377) (lf 3375377)))) (node (node (node (lf 79790579942186610048679940) (lf 3539279) (lf 6494001601647080685604) (lf 79790579942186610048679940)) (node (lf 26941055082509) (lf 711647909048991760) (lf 26941055082509) (lf 26941055082509)) (node (lf 128106595147913) (lf 9372026945722454507560) (lf 128106595147913) (lf 128106595147913)) (node (lf 7584194605) (lf 6936615359831718608908) (lf 7584194605) (lf 7584194605))) (node (node (lf 927828394321764486) (lf 3506559) (lf 1062950678270148646) (lf 927828394321764486)) (node (lf 35737416622097) (lf 8265069165716397735952) (lf 35737416622097) (lf 35737416622097)) (node (lf 53331750395977) (lf 1144024264971190318) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507191877809) (lf 8707718963693170966540) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1261021641035644936) (lf 1008913529518686238) (lf 8560226095687728234544) (lf 1261021641035644936)) (node (lf 135802102669491) (lf 7600959361861928157208) (lf 135802102669491) (lf 135802102669491)) (node (lf 15101272265) (lf 8265069196502723313736) (lf 15101272265) (lf 15101272265)) (node (lf 2089087) (lf 134150351650836) (lf 2089087) (lf 2089087))) (node (node (lf 127005875298439) (lf 105564055633984) (lf 1153051260133146692) (lf 127005875298439)) (node (lf 12819292319) (lf 900806791993557022) (lf 12819292319) (lf 12819292319)) (node (lf 7315693637) (lf 6493884492663606050824) (lf 7315693637) (lf 7315693637)) (node (lf 3490079) (lf 127554758180906) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 90119) (lf 3309861) (lf 12349472816) (lf 90119)) (node (lf 1035927981061849222) (lf 1008913531800387648) (lf 1153051260938453072) (lf 1035927981061849222)) (node (lf 1581121) (lf 9371846796239801221150) (lf 1581121) (lf 1581121)) (node (lf 15638241477) (lf 78074452492296) (lf 15638241477) (lf 15638241477))) (node (node (lf 92919001325703) (lf 3473751) (lf 6567806592340562624548) (lf 92919001325703)) (node (lf 33538124849165) (lf 7600770206279531741200) (lf 33538124849165) (lf 33538124849165)) (node (lf 119310502109321) (lf 94563100639276) (lf 119310502109321) (lf 119310502109321)) (node (lf 132507057873069) (lf 8707529812508821061644) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 44531361898509) (lf 878285499884830736) (lf 8781496947082539794470) (lf 44531361898509)) (node (lf 62125695672361) (lf 9371954874934276915216) (lf 62125695672361) (lf 62125695672361)) (node (lf 62127843418129) (lf 139646433067054) (lf 62127843418129) (lf 62127843418129)) (node (lf 141303419347121) (lf 1153052355886694412) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1261056275853246472) (lf 774711505823563816) (lf 8781695110963702595632) (lf 1261056275853246472)) (node (lf 135802102669479) (lf 927825091357147160) (lf 135802102669479) (lf 135802102669479)) (node (lf 761883) (lf 1008916275747618888) (lf 761883) (lf 761883)) (node (lf 14093884494345342271550) (lf 828752501322055700) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 1089541) (lf 3457325) (lf 134152364916786) (lf 1089541)) (node (lf 92919941079177) (lf 1144024264971190307) (lf 92919941079177) (lf 92919941079177)) (node (lf 141300197695665) (lf 774711497971826728) (lf 141300197695665) (lf 141300197695665)) (node (lf 16040911047) (lf 130851011411976) (lf 16040911047) (lf 16040911047))) (node (node (lf 2885787659) (lf 3211625) (lf 9002803831672416895012) (lf 2885787659)) (node (lf 103915728511117) (lf 6715389541134645952528) (lf 103915728511117) (lf 103915728511117)) (node (lf 15772278987) (lf 8265006130714777223212) (lf 15772278987) (lf 15772278987)) (node (lf 69826438094895) (lf 17181016076) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 97316511015049) (lf 107212048007184) (lf 936849888971980842) (lf 97316511015049)) (node (lf 106114751766673) (lf 6346436649659320827928) (lf 106114751766673) (lf 106114751766673)) (node (lf 1008921229322158224) (lf 9371810780636921724982) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16443662515) (lf 17181032462) (lf 16443662515) (lf 16443662515))) (node (node (lf 12684796045) (lf 878307491996762156) (lf 936852088934760508) (lf 12684796045)) (node (lf 105565532782744) (lf 756691601904173086) (lf 105565532782744) (lf 105565532782744)) (node (lf 778271) (lf 1080977168320561230) (lf 778271) (lf 778271)) (node (lf 141304291786976) (lf 846777894948012052) (lf 141304291786976) (lf 141304291786976)))) (node (node (node (lf 13221601413) (lf 3375425) (lf 130854501072956) (lf 13221601413)) (node (lf 8560118009301034123428) (lf 1080987066810892384) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 13490495621) (lf 1080956277062221864) (lf 13490495621) (lf 13490495621)) (node (lf 132506789404841) (lf 6936741458422261956616) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 9887797121270329483274) (lf 3441009) (lf 8560136017098110894116) (lf 9887797121270329483274)) (node (lf 34637904994343) (lf 79172890640400) (lf 34637904994343) (lf 34637904994343)) (node (lf 100948774286038799349235726) (lf 8855364991469339918380) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1144046262788374734) (lf 8560054939110678544396) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 12013707411) (lf 774708756306296856) (lf 8707908131370195288106) (lf 12013707411)) (node (lf 63225610002451) (lf 8855211858086892765208) (lf 63225610002451) (lf 63225610002451)) (node (lf 729111) (lf 9372026953419035902006) (lf 729111) (lf 729111)) (node (lf 8523800631) (lf 7231970431693979353102) (lf 8523800631) (lf 8523800631))) (node (node (lf 303139) (lf 107214597963822) (lf 140753327554668) (lf 303139)) (node (lf 4362575917) (lf 8264916051025648255006) (lf 4362575917) (lf 4362575917)) (node (lf 1153045214564909264) (lf 140752454844436) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3178761) (lf 104464611000356) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208417415) (lf 3539273) (lf 134154378182736) (lf 11208417415)) (node (lf 26941055131685) (lf 6715299469142098378768) (lf 26941055131685) (lf 26941055131685)) (node (lf 57730333745161) (lf 1008898681950797864) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906726091) (lf 8560136001704948105224) (lf 15906726091) (lf 15906726091))) (node (node (lf 87420906365067) (lf 3391869) (lf 6936741474914936373286) (lf 87420906365067)) (node (lf 91276186993368266130636814) (lf 9371810759746200797200) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1712209) (lf 105558217064494) (lf 1712209) (lf 1712209)) (node (lf 13577312605488242360368) (lf 1044936278015803404) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10268893331) (lf 774708756708950046) (lf 7674692308155511570480) (lf 10268893331)) (node (lf 1387172460931465236) (lf 8855256894083166552088) (lf 1387172460931465236) (lf 1387172460931465236)) (node (lf 1108007568620961942) (lf 9371873836529263165504) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 17114816755) (lf 93468420816916) (lf 17114816755) (lf 17114816755))) (node (node (lf 8412490009117514285188) (lf 900819991971561526) (lf 1153049060572987452) (lf 8412490009117514285188)) (node (lf 69823216672815) (lf 8264961087021922041886) (lf 69823216672815) (lf 69823216672815)) (node (lf 1925315) (lf 140752455073840) (lf 1925315) (lf 1925315)) (node (lf 3195157) (lf 129753513033766) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1204357) (lf 3227943) (lf 114361021104176) (lf 1204357)) (node (lf 57727112241189) (lf 107215269593152) (lf 1153052362060709992) (lf 57727112241189)) (node (lf 175926223028284) (lf 86869472280606) (lf 175926223028284) (lf 175926223028284)) (node (lf 15906676901) (lf 1153002877594271752) (lf 15906676901) (lf 15906676901))) (node (node (lf 92918464454789) (lf 3408225) (lf 8560054952304818077732) (lf 92918464454789)) (node (lf 90673421238059478307602444) (lf 9371657637358869921808) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 128107132035209) (lf 94566053429292) (lf 128107132035209) (lf 128107132035209)) (node (lf 1080994218402152620) (lf 93467883945996) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 26939175837705) (lf 774708755769425936) (lf 828759099868315690) (lf 26939175837705)) (node (lf 35737416572945) (lf 6198817661073102192664) (lf 35737416572945) (lf 35737416572945)) (node (lf 62128917192721) (lf 1080987063388209198) (lf 62128917192721) (lf 62128917192721)) (node (lf 132506789224625) (lf 91268994875406) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 101715094446217) (lf 864783498371137576) (lf 1153051258790969392) (lf 101715094446217)) (node (lf 9076653869361651925142) (lf 1143997876692156440) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 614427) (lf 1144024264971583560) (lf 614427) (lf 614427)) (node (lf 141304358953199) (lf 1153011674492731412) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 4630585349) (lf 3211569) (lf 13154844740) (lf 4630585349)) (node (lf 101716168335497) (lf 123156241842252) (lf 101716168335497) (lf 101716168335497)) (node (lf 1153027620231151792) (lf 774711499985092648) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1908841) (lf 6272631650169745866760) (lf 1908841) (lf 1908841))) (node (node (lf 13624254603) (lf 3178861) (lf 8707664933691781955620) (lf 13624254603)) (node (lf 130304812884133) (lf 7600833256674315042832) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535388872717) (lf 900814488574951468) (lf 44535388872717) (lf 44535388872717)) (node (lf 110621361578709332567638062) (lf 828752500785184780) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 114908697043081) (lf 1008913528579162128) (lf 140749837778986) (lf 114908697043081)) (node (lf 132504104607913) (lf 7600815246673852039192) (lf 132504104607913) (lf 132504104607913)) (node (lf 680003) (lf 927841584031563830) (lf 680003) (lf 680003)) (node (lf 2007157) (lf 8707601871202370748430) (lf 2007157) (lf 2007157))) (node (node (lf 12617678988) (lf 107213927055404) (lf 140750106329148) (lf 12617678988)) (node (lf 12685041835) (lf 756691603917439006) (lf 12685041835) (lf 12685041835)) (node (lf 1826975) (lf 1144037459111116896) (lf 1826975) (lf 1826975)) (node (lf 1157564758318907584) (lf 1153024868632461332) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 1105927) (lf 3506497) (lf 127556100358206) (lf 1105927)) (node (lf 1400875) (lf 1144037459110920227) (lf 1400875) (lf 1400875)) (node (lf 13893181639) (lf 7379562412976084877352) (lf 13893181639) (lf 13893181639)) (node (lf 1080992019110461640) (lf 8707628889501600137224) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 95117487743115) (lf 3359091) (lf 1153024869706203172) (lf 95117487743115)) (node (lf 61027123601455) (lf 819734302119346192) (lf 61027123601455) (lf 61027123601455)) (node (lf 114912858300615) (lf 9371954890327439704108) (lf 114912858300615) (lf 114912858300615)) (node (lf 62129856946281) (lf 828759097855049740) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1243006692703223812) (lf 864780748853870616) (lf 1153051258388316202) (lf 1243006692703223812)) (node (lf 1089971177395601554) (lf 864774695634190360) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 974871) (lf 8265042170506912530496) (lf 974871) (lf 974871)) (node (lf 17114783927) (lf 8781496933888400261134) (lf 17114783927) (lf 17114783927))) (node (node (lf 1351843) (lf 5100822574) (lf 8781505966376422457404) (lf 1351843)) (node (lf 12953559213) (lf 819741997224280094) (lf 12953559213) (lf 12953559213)) (node (lf 843843) (lf 11811840048) (lf 843843) (lf 843843)) (node (lf 3326217) (lf 129753378816036) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13745036271623) (lf 3490125) (lf 134155988795496) (lf 13745036271623)) (node (lf 33538124898341) (lf 7600743184681767469072) (lf 33538124898341) (lf 33538124898341)) (node (lf 99135754527527676485877768) (lf 8265069178910537269288) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040943787) (lf 8707745983091911983112) (lf 16040943787) (lf 16040943787))) (node (node (lf 113810124972175) (lf 3506557) (lf 7010555472807673069606) (lf 113810124972175)) (node (lf 26941189365801) (lf 900799098364952592) (lf 26941189365801) (lf 26941189365801)) (node (lf 44535523155985) (lf 105561169854510) (lf 44535523155985) (lf 44535523155985)) (node (lf 132507192107217) (lf 7010609501709550452748) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10671546515) (lf 107212987285534) (lf 1153024870511509552) (lf 10671546515)) (node (lf 34638307680295) (lf 864774696439644184) (lf 34638307680295) (lf 34638307680295)) (node (lf 6510288921) (lf 1080969471739166784) (lf 6510288921) (lf 6510288921)) (node (lf 2056427) (lf 103364025614356) (lf 2056427) (lf 2056427))) (node (node (lf 30239724216359) (lf 1080963977066709046) (lf 1153052359107919932) (lf 30239724216359)) (node (lf 11732696719070564040734) (lf 7379562407478526738462) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 8929278100447367282850) (lf 134152767570003) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3473689) (lf 96768432144426) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1204359) (lf 3457321) (lf 134152230699056) (lf 1204359)) (node (lf 26940786647049) (lf 1008916278633300040) (lf 26940786647049) (lf 26940786647049)) (node (lf 106115691421873) (lf 927828392710619166) (lf 106115691421873) (lf 106115691421873)) (node (lf 7449944167) (lf 96766150443016) (lf 7449944167) (lf 7449944167))) (node (node (lf 110512261243017) (lf 3514795) (lf 1153014974101405732) (lf 110512261243017)) (node (lf 103915460059301) (lf 7084306408210998558736) (lf 103915460059301) (lf 103915460059301)) (node (lf 8560226109437932765320) (lf 819749695282135084) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1957999) (lf 103363488743436) (lf 1957999) (lf 1957999))) (node (node (lf 10035389073414974177288) (lf 819744752043212816) (lf 8560081977201117233194) (lf 10035389073414974177288)) (node (lf 91880723694654925561987088) (lf 7084261376612771282968) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 114912858284177) (lf 1144046255204073518) (lf 114912858284177) (lf 114912858284177)) (node (lf 8892402629997261095088) (lf 12349194254) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 828746454143238280) (lf 94561087356963) (lf 1062950679075455026) (lf 828746454143238280)) (node (lf 106115288719513) (lf 9371873814539030609944) (lf 106115288719513) (lf 106115288719513)) (node (lf 2056395) (lf 1144027563506122828) (lf 2056395) (lf 2056395)) (node (lf 9445881521099733975230) (lf 1153014973027663892) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 4630683653) (lf 3391797) (lf 15973417070) (lf 4630683653)) (node (lf 128104984289445) (lf 13087211596) (lf 128104984289445) (lf 128104984289445)) (node (lf 614467) (lf 774711502937882664) (lf 614467) (lf 614467)) (node (lf 66528037642313) (lf 7231862342004387381256) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 909820592747806859) (lf 3342701) (lf 855785095276511268) (lf 909820592747806859)) (node (lf 8707655931444491223180) (lf 9371720687753653223440) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344237589254090412032012) (lf 900814491527741484) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 140203907735783) (lf 6494001588452941152268) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 936828446616682632) (lf 79172890550288) (lf 8707709972986590625834) (lf 936828446616682632)) (node (lf 1080969475564863656) (lf 9371702677753190219800) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 16443285653) (lf 1144014369366573110) (lf 16443285653) (lf 16443285653)) (node (lf 958565) (lf 8707628892800135020558) (lf 958565) (lf 958565))) (node (node (lf 10551960982613777399830) (lf 1008913530458210348) (lf 140750643200068) (lf 10551960982613777399830)) (node (lf 16845889707) (lf 756691606870229022) (lf 16845889707) (lf 16845889707)) (node (lf 1585320401457348696) (lf 1004393985764278284) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3227907) (lf 1153051256911921172) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2617434119) (lf 3195205) (lf 114362363281476) (lf 2617434119)) (node (lf 10994736874783114616866) (lf 131952335061104) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 13893165191) (lf 864783495485456424) (lf 13893165191) (lf 13893165191)) (node (lf 1080992019110232232) (lf 8560081958509419560968) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 11610988677) (lf 3424633) (lf 8707800041680603316260) (lf 11610988677)) (node (lf 61026049810471) (lf 819734305072136208) (lf 61026049810471) (lf 61026049810471)) (node (lf 131405532717255) (lf 900819985864507438) (lf 131405532717255) (lf 131405532717255)) (node (lf 62129856913457) (lf 8707655913298387664908) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1253525) (lf 1008889885857439768) (lf 846777896827060272) (lf 1253525)) (node (lf 3422855189) (lf 1008889885857529880) (lf 3422855189) (lf 3422855189)) (node (lf 2023641) (lf 927847081589702720) (lf 2023641) (lf 2023641)) (node (lf 1693419988264583272) (lf 1153025967741452302) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1351717) (lf 131952334995502) (lf 8781532987974186729532) (lf 1351717)) (node (lf 1564735) (lf 927828389891784734) (lf 1564735) (lf 1564735)) (node (lf 1990885) (lf 14966816828) (lf 1990885) (lf 1990885)) (node (lf 3293453) (lf 93469628776486) (lf 3293453) (lf 3293453)))) (node (node (node (lf 40133852274697) (lf 3440975) (lf 17181802604) (lf 40133852274697)) (node (lf 59927477723179) (lf 9371630615761105649680) (lf 59927477723179) (lf 59927477723179)) (node (lf 110514274869385) (lf 1008898683561574440) (lf 110514274869385) (lf 110514274869385)) (node (lf 1941613) (lf 1153049057083326472) (lf 1941613) (lf 1941613))) (node (node (lf 7600770206283894702214) (lf 3408255) (lf 846777896155971622) (lf 7600770206283894702214)) (node (lf 35737416622121) (lf 1080943082922934288) (lf 35737416622121) (lf 35737416622121)) (node (lf 62128917192783) (lf 1008916274136809518) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192074417) (lf 8707709956493916209164) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12282159239) (lf 107212987531294) (lf 7674728336952530599984) (lf 12282159239)) (node (lf 105015777091763) (lf 864774699392434200) (lf 105015777091763) (lf 105015777091763)) (node (lf 1843417) (lf 1080973869248512072) (lf 1843417) (lf 1843417)) (node (lf 1711434936395464764) (lf 127553281785876) (lf 1711434936395464764) (lf 1711434936395464764))) (node (node (lf 88859811120682653817520134) (lf 900825489529700416) (lf 1153035866970128452) (lf 88859811120682653817520134)) (node (lf 106115691372703) (lf 8855301933377975222302) (lf 106115691372703) (lf 106115691372703)) (node (lf 7047258181) (lf 140753327874156) (lf 7047258181) (lf 7047258181)) (node (lf 3408159) (lf 104465013653546) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1335435) (lf 3260715) (lf 104465550524466) (lf 1335435)) (node (lf 10920688686960707141640) (lf 109959216431139) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 141300197744817) (lf 9371954882630858309662) (lf 141300197744817) (lf 141300197744817)) (node (lf 16577798375) (lf 104462731952136) (lf 16577798375) (lf 16577798375))) (node (node (lf 7379454317793297612932) (lf 3228003) (lf 7010555471708161441828) (lf 7379454317793297612932)) (node (lf 130303739125901) (lf 8855193839290336739344) (lf 130303739125901) (lf 130303739125901)) (node (lf 1663051) (lf 9371765739143089799212) (lf 1663051) (lf 1663051)) (node (lf 69826572574767) (lf 127552744914956) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10035389090457605734408) (lf 878307490117713936) (lf 828760199379959850) (lf 10035389090457605734408)) (node (lf 91882494649641645356941328) (lf 8264852997332330070040) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 132506252353737) (lf 7600923349557583544374) (lf 132506252353737) (lf 132506252353737)) (node (lf 7852679219) (lf 127552879132686) (lf 7852679219) (lf 7852679219))) (node (node (lf 972878684850667656) (lf 819749701120606252) (lf 1153024870645727282) (lf 972878684850667656)) (node (lf 105565532897448) (lf 1080947481506611224) (lf 105565532897448) (lf 105565532897448)) (node (lf 761933) (lf 131949449314380) (lf 761933) (lf 761933)) (node (lf 141304358904033) (lf 828760197903564820) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 11074084997) (lf 3506487) (lf 107764756545596) (lf 11074084997)) (node (lf 101716705222793) (lf 113257751363619) (lf 101716705222793) (lf 101716705222793)) (node (lf 1613893) (lf 900812289283047464) (lf 1613893) (lf 1613893)) (node (lf 108807751488355205487820840) (lf 6936723444023752441864) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 42334217707533) (lf 3285391) (lf 1098979475154960420) (lf 42334217707533)) (node (lf 26941189349415) (lf 79169937850384) (lf 26941189349415) (lf 26941189349415)) (node (lf 100344827939109294114897932) (lf 1080958476085723180) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 140203773452495) (lf 6494019602851450667020) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 936845489248239752) (lf 1143993478645571600) (lf 8560172049193664806954) (lf 936845489248239752)) (node (lf 8855301943827363070096) (lf 7379472332187444281368) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 134154915709076) (lf 8855446061760190873654) (lf 134154915709076) (lf 134154915709076)) (node (lf 8523817079) (lf 846777894545358862) (lf 8523817079) (lf 8523817079))) (node (node (lf 122056462221454) (lf 107213927415852) (lf 1099005864776204392) (lf 122056462221454)) (node (lf 137451705696426) (lf 7084324430306089467934) (lf 137451705696426) (lf 137451705696426)) (node (lf 1153045214564909264) (lf 1044957718492545036) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3350935) (lf 96768029491236) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355786375) (lf 3375433) (lf 17181474884) (lf 13355786375)) (node (lf 11611234443) (lf 5829855753602429288464) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874309) (lf 8855337967672552390696) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315742763) (lf 1062950676256882696) (lf 7315742763) (lf 7315742763))) (node (node (lf 43432789811215) (lf 3539321) (lf 9003074047650059616292) (lf 43432789811215)) (node (lf 34637770711055) (lf 7600923328666862616592) (lf 34637770711055) (lf 34637770711055)) (node (lf 8191291231262545068174) (lf 1080963973643681838) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129722499121) (lf 1153019370537369612) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 2080579607) (lf 1080971123154092056) (lf 1071957878195994672) (lf 2080579607)) (node (lf 7852236837) (lf 7084369463003828371480) (lf 7852236837) (lf 7852236837)) (node (lf 1826967) (lf 1144019866924712000) (lf 1826967) (lf 1826967)) (node (lf 2056315) (lf 8781713106670514438158) (lf 2056315) (lf 2056315))) (node (node (lf 95119098552453) (lf 13087211566) (lf 8781587031169715273788) (lf 95119098552453)) (node (lf 35738356146207) (lf 1144001175226794014) (lf 35738356146207) (lf 35738356146207)) (node (lf 1990887) (lf 16376389748) (lf 1990887) (lf 1990887)) (node (lf 3440913) (lf 103365233573926) (lf 3440913) (lf 3440913)))) (node (node (node (lf 79791760605864921497911300) (lf 3244369) (lf 828753601907441700) (lf 79791760605864921497911300)) (node (lf 59926672416805) (lf 6715326490739862650896) (lf 59926672416805) (lf 59926672416805)) (node (lf 119311039013061) (lf 1144006672785539112) (lf 119311039013061) (lf 119311039013061)) (node (lf 62129722466349) (lf 7010402336126691033100) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 927828394254614662) (lf 3539327) (lf 7010609516003201613862) (lf 927828394254614662)) (node (lf 62126769446959) (lf 8855364976076177129488) (lf 62126769446959) (lf 62126769446959)) (node (lf 62127843418185) (lf 113254932774958) (lf 62127843418185) (lf 62127843418185)) (node (lf 141303419347177) (lf 1153025967607234572) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10330573011789929414664) (lf 1080953531370700830) (lf 8707800048277673082928) (lf 10330573011789929414664)) (node (lf 105015777091751) (lf 8265042148516679974936) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101272217) (lf 8855365006862502707272) (lf 15101272217) (lf 15101272217)) (node (lf 69826975227967) (lf 17181081620) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 819747502366670982) (lf 107215269232704) (lf 8707908152260916215888) (lf 819747502366670982)) (node (lf 17114325175) (lf 7600959365160463040542) (lf 17114325175) (lf 17114325175)) (node (lf 7315693605) (lf 828739306377019400) (lf 7315693605) (lf 7315693605)) (node (lf 3522847) (lf 129753781469226) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3326245) (lf 103365904662576) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 1080969474624847936) (lf 1153055658985029712) (lf 1384489)) (node (lf 35738356260913) (lf 927828389892030494) (lf 35738356260913) (lf 35738356260913)) (node (lf 15638241445) (lf 6936615357632695353352) (lf 15638241445) (lf 15638241445))) (node (node (lf 110511187370119) (lf 3490135) (lf 828755800930730020) (lf 110511187370119)) (node (lf 59927477723173) (lf 8264852992934283558928) (lf 59927477723173) (lf 59927477723173)) (node (lf 128106595131529) (lf 927836086473179180) (lf 128106595131529) (lf 128106595131529)) (node (lf 132507057823917) (lf 1153002877862707212) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 26939175854089) (lf 734173610343907344) (lf 1153024869840420902) (lf 26939175854089)) (node (lf 35737416605713) (lf 1080943083460100112) (lf 35737416605713) (lf 35737416605713)) (node (lf 62128917192777) (lf 1008919572671741998) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507057660081) (lf 1153055654421626892) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 84122774184073) (lf 878296496611885096) (lf 1153049059767681072) (lf 84122774184073)) (node (lf 105015642841255) (lf 1008889885857775640) (lf 105015642841255) (lf 105015642841255)) (node (lf 680011) (lf 9371954905720602493000) (lf 680011) (lf 680011)) (node (lf 115457101795695841518534718) (lf 6936714443421567451156) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 872488965) (lf 3359023) (lf 17181327410) (lf 872488965)) (node (lf 101716705222823) (lf 1144024267454660680) (lf 101716705222823) (lf 101716705222823)) (node (lf 869299194305118384) (lf 6715389554328785485864) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16040911015) (lf 134149546344456) (lf 16040911015) (lf 16040911015))) (node (node (lf 2885804043) (lf 3228009) (lf 1153018272636338212) (lf 2885804043)) (node (lf 130304812916909) (lf 7084324422609508073488) (lf 130304812916909) (lf 130304812916909)) (node (lf 13893197963) (lf 8855301941074556616748) (lf 13893197963) (lf 13893197963)) (node (lf 110621361578709332567834702) (lf 6272631652368769122316) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 114908697059465) (lf 927820693310562320) (lf 1044936280029069354) (lf 114908697059465)) (node (lf 132504104607917) (lf 756688303369289752) (lf 132504104607917) (lf 132504104607917)) (node (lf 1080978823360086160) (lf 8265042165009354391606) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 16577880243) (lf 6272631653468280750094) (lf 16577880243) (lf 16577880243))) (node (node (lf 1212556) (lf 900814494413422636) (lf 1044938479991849020) (lf 1212556)) (node (lf 12819341491) (lf 6715371534432717832222) (lf 12819341491) (lf 12819341491)) (node (lf 1843423) (lf 1144027563506466894) (lf 1843423) (lf 1843423)) (node (lf 141304291786944) (lf 1062950677062189076) (lf 141304291786944) (lf 141304291786944)))) (node (node (node (lf 11074183301) (lf 3408193) (lf 134153036005436) (lf 11074183301)) (node (lf 8560081976655523119240) (lf 1080987068958376032) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1026930679425286276) (lf 92367030173736) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 132506789388489) (lf 7231889363602151653384) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 9887797121270128132100) (lf 3457393) (lf 8707709969688055742500) (lf 9887797121270128132100)) (node (lf 26941189316623) (lf 1143993478645399568) (lf 26941189316623) (lf 26941189316623)) (node (lf 100949364644900102929465358) (lf 927836089292013612) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1144046262788341966) (lf 8707628891700623392780) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 12013723795) (lf 878296495538143256) (lf 1153049059365027882) (lf 12013723795)) (node (lf 11289920813158002606098) (lf 774702706844860440) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 778263) (lf 1144014369366933558) (lf 778263) (lf 778263)) (node (lf 17114783987) (lf 7674692289463813898254) (lf 17114783987) (lf 17114783987))) (node (node (lf 319523) (lf 107215269134382) (lf 140753864425588) (lf 319523)) (node (lf 532541) (lf 8855211861385427648542) (lf 532541) (lf 532541)) (node (lf 843877) (lf 14966620196) (lf 843877) (lf 843877)) (node (lf 3211529) (lf 107763145932836) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13356032135) (lf 3375437) (lf 17181573200) (lf 13356032135)) (node (lf 33538393350187) (lf 7084234350616960499728) (lf 33538393350187) (lf 33538393350187)) (node (lf 99135754527527676485877828) (lf 1080956277062467624) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906726059) (lf 8707709954294892953608) (lf 15906726059) (lf 15906726059))) (node (node (lf 113809185431691) (lf 3416479) (lf 8707628905994274553894) (lf 113809185431691)) (node (lf 91277957943850287122169870) (lf 900799095412162576) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535523156041) (lf 927847081589604398) (lf 44535523156041) (lf 44535523156041)) (node (lf 13577312604388730732592) (lf 1062950676525318156) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10671562903) (lf 774706001822973982) (lf 8560136023695180660784) (lf 10671562903)) (node (lf 1387172460260261908) (lf 819738703118647320) (lf 1387172460260261908) (lf 1387172460260261908)) (node (lf 1777753) (lf 8855446067257749012544) (lf 1777753) (lf 1777753)) (node (lf 17114816747) (lf 96766955749396) (lf 17114816747) (lf 17114816747))) (node (node (lf 1026913085091496068) (lf 900819985864613942) (lf 8781713131959281877052) (lf 1026913085091496068)) (node (lf 69823216672799) (lf 8855256897381701435422) (lf 69823216672799) (lf 69823216672799)) (node (lf 1925283) (lf 122607895986226) (lf 1925283) (lf 1925283)) (node (lf 3375385) (lf 130853024677926) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1335429) (lf 3309863) (lf 127555160834096) (lf 1335429)) (node (lf 26940786663433) (lf 109964249628744) (lf 1153055660595642472) (lf 26940786663433)) (node (lf 1441187619047702576) (lf 1144001175227039774) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16443547845) (lf 90169080578056) (lf 16443547845) (lf 16443547845))) (node (node (lf 92919001391241) (lf 3440993) (lf 8707628904894762926116) (lf 92919001391241)) (node (lf 97318390292645) (lf 6346436645261274316816) (lf 97318390292645) (lf 97318390292645)) (node (lf 128107668906121) (lf 1144008871808188460) (lf 128107668906121) (lf 128107668906121)) (node (lf 131957302050988) (lf 96766418878476) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 44531361882121) (lf 878296495001272336) (lf 6936768498711723900970) (lf 44531361882121)) (node (lf 62126769446953) (lf 6346391613663047041048) (lf 62126769446953) (lf 62126769446953)) (node (lf 101553901283135817486237712) (lf 123153356161070) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 141303419117745) (lf 93468018163726) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 119307280490633) (lf 92369916100648) (lf 1153052358302613552) (lf 119307280490633)) (node (lf 9076653869361651826838) (lf 8265069170114444247064) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1007643) (lf 1008919572671742028) (lf 1007643) (lf 1007643)) (node (lf 141304358953151) (lf 6494019607249497178132) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 2483134469) (lf 3244337) (lf 13960151120) (lf 2483134469)) (node (lf 128105521160359) (lf 123158389325900) (lf 128105521160359) (lf 128105521160359)) (node (lf 1153027620096901296) (lf 7600833269868454576168) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 66528037642343) (lf 6493992579054663139336) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 11476787339) (lf 3195245) (lf 9002812838871671652388) (lf 11476787339)) (node (lf 130303739076749) (lf 8264916043329066860560) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928820162573) (lf 7600959372857044434988) (lf 59928820162573) (lf 59928820162573)) (node (lf 110621361578709332299202606) (lf 6936714439023520940044) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 114910844559501) (lf 1080953530431176720) (lf 7231970447087142141994) (lf 114910844559501)) (node (lf 132503030800529) (lf 8264898033328603856920) (lf 132503030800529) (lf 132503030800529)) (node (lf 942163) (lf 1008906378532192310) (lf 942163) (lf 942163)) (node (lf 8121131123) (lf 6936723447322287325198) (lf 8121131123) (lf 8121131123))) (node (node (lf 12617678988) (lf 927836092177694764) (lf 1044939579503476798) (lf 12617678988)) (node (lf 16845873331) (lf 7600815249972386922526) (lf 16845873331) (lf 16845873331)) (node (lf 1843297) (lf 1144046255204139120) (lf 1843297) (lf 1843297)) (node (lf 141303352131776) (lf 1153029266679037972) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 1006706695) (lf 3522881) (lf 129755123646526) (lf 1006706695)) (node (lf 25841543503883) (lf 1144037461594194016) (lf 25841543503883) (lf 25841543503883)) (node (lf 15503794375) (lf 864783492532666408) (lf 15503794375) (lf 15503794375)) (node (lf 1080992019110461608) (lf 6936768480020026228744) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 11610988683) (lf 3252619) (lf 7674728330355460833316) (lf 11610988683)) (node (lf 61026184060943) (lf 7600878292670588829712) (lf 61026184060943) (lf 61026184060943)) (node (lf 131405666967755) (lf 1080958476622889004) (lf 131405666967755) (lf 131405666967755)) (node (lf 62129856946257) (lf 6936768482219049484300) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10268876947) (lf 878307490654584856) (lf 828760199782613040) (lf 10268876947)) (node (lf 4094058533) (lf 900803493190025240) (lf 4094058533) (lf 4094058533)) (node (lf 103367511432038938879508502) (lf 8855337980866691924032) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16577781943) (lf 1153024868229808142) (lf 16577781943) (lf 16577781943))) (node (node (lf 1368227) (lf 13086851118) (lf 1153025970828460092) (lf 1368227)) (node (lf 1581245) (lf 864777994169073694) (lf 1581245) (lf 1581245)) (node (lf 106994141370981130044981282) (lf 14966718512) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178765) (lf 130852890460196) (lf 3178765) (lf 3178765)))) (node (node (node (lf 40133852209159) (lf 3539277) (lf 17181769832) (lf 40133852209159)) (node (lf 24741897609229) (lf 8264825971336519286800) (lf 24741897609229) (lf 24741897609229)) (node (lf 99135754527527676485861384) (lf 927833890268758056) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16846250155) (lf 8707800026287440527368) (lf 16846250155) (lf 16846250155))) (node (node (lf 113810124955787) (lf 3539325) (lf 8560081975002093977638) (lf 113810124955787)) (node (lf 35737416622125) (lf 9371846788543219826704) (lf 35737416622125) (lf 35737416622125)) (node (lf 53331750412361) (lf 1144019866924613678) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507192107185) (lf 7231970430594467725324) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12282159251) (lf 878307491057238046) (lf 8560145030894435418160) (lf 12282159251)) (node (lf 11437512784544503578646) (lf 7600923333064909127704) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8120901705) (lf 9372026958916594040896) (lf 8120901705) (lf 8120901705)) (node (lf 7852630077) (lf 104463537258516) (lf 7852630077) (lf 7852630077))) (node (node (lf 88858040197222780681601030) (lf 1080971125167358006) (lf 1153055657642852412) (lf 88858040197222780681601030)) (node (lf 12953575607) (lf 864777994974527518) (lf 12953575607) (lf 12953575607)) (node (lf 1876069) (lf 134155385372788) (lf 1876069) (lf 1876069)) (node (lf 3490073) (lf 97867943788586) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1335431) (lf 3162411) (lf 17181311024) (lf 1335431)) (node (lf 57727649128485) (lf 1008916280780783688) (lf 57727649128485) (lf 57727649128485)) (node (lf 141300197744829) (lf 9371873817837565493278) (lf 141300197744829) (lf 141300197744829)) (node (lf 7047274535) (lf 97865662087176) (lf 7047274535) (lf 7047274535))) (node (node (lf 6198790635083801870468) (lf 3539297) (lf 6567833613938326896676) (lf 6198790635083801870468)) (node (lf 95119232770189) (lf 7379454313390888255504) (lf 95119232770189) (lf 95119232770189)) (node (lf 8560262138234951729288) (lf 8264961094718503436332) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 62129856929839) (lf 104463000387596) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 82209907429028706310520840) (lf 819734301515366416) (lf 8707655929791062081578) (lf 82209907429028706310520840)) (node (lf 91882494649641645491191848) (lf 7379409281792660979736) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 132506252353743) (lf 139646433427502) (lf 132506252353743) (lf 132506252353743)) (node (lf 9445818464106941382832) (lf 103363622961166) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 972861642219094152) (lf 94568939110444) (lf 1098979476094484530) (lf 972861642219094152)) (node (lf 101717107875993) (lf 8855446045267516456984) (lf 101717107875993) (lf 101717107875993)) (node (lf 16779034826) (lf 1080987063388209228) (lf 16779034826) (lf 16779034826)) (node (lf 9445881521099197104318) (lf 828759098391920660) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 4630814725) (lf 3424565) (lf 16376070260) (lf 4630814725)) (node (lf 101716168319113) (lf 139648916504652) (lf 101716168319113) (lf 101716168319113)) (node (lf 1614019) (lf 9371720700947792756776) (lf 1614019) (lf 1614019)) (node (lf 66528037642281) (lf 8560027915313891016712) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1155085) (lf 3162479) (lf 936849888569327652) (lf 1155085)) (node (lf 8707709976289488486540) (lf 819734300642885648) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344827885064449117683724) (lf 9371846803936382615596) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132507192058063) (lf 828753600296828940) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 7674638247921714299016) (lf 89619862323216) (lf 8781496949281563050026) (lf 7674638247921714299016)) (node (lf 1080961228892078224) (lf 774702701878804504) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 16376332484) (lf 8265069186607118663734) (lf 16376332484) (lf 16376332484)) (node (lf 16443654372) (lf 6936768483318561112078) (lf 16443654372) (lf 16443654372))) (node (node (lf 10551960982613777399822) (lf 1080958479508570156) (lf 1062963873617641552) (lf 10551960982613777399822)) (node (lf 16845791403) (lf 9371702681051725103134) (lf 16845791403) (lf 16845791403)) (node (lf 1585320401457348688) (lf 122607895674892) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3252619) (lf 1153055654958497812) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9597689991) (lf 3227973) (lf 127556503011396) (lf 9597689991)) (node (lf 90068884478223274941366282) (lf 131954482544752) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15503777927) (lf 900812289551695912) (lf 15503777927) (lf 15503777927)) (node (lf 1080992018976014504) (lf 8707655911099364409352) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 774698310208405636) (lf 3449251) (lf 8707908128071660404772) (lf 774698310208405636)) (node (lf 34637770743823) (lf 9371765723749927010320) (lf 34637770743823) (lf 34637770743823)) (node (lf 113813078204559) (lf 100060658843694) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129856716849) (lf 1153018271025725452) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10268876933) (lf 1008889885857701912) (lf 855785096081817648) (lf 10268876933)) (node (lf 7852154917) (lf 1080947480969199640) (lf 7852154917) (lf 7852154917)) (node (lf 1777815) (lf 1008911876090331200) (lf 1777815) (lf 1777815)) (node (lf 1693419988264583256) (lf 9002947934765865107470) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 3020234789) (lf 131954482479150) (lf 1153029269363392572) (lf 3020234789)) (node (lf 35738356211759) (lf 1008893184392413214) (lf 35738356211759) (lf 35738356211759)) (node (lf 1876163) (lf 13959323728) (lf 1876163) (lf 1876163)) (node (lf 3293455) (lf 96768163708966) (lf 3293455) (lf 3293455)))) (node (node (node (lf 40134926016521) (lf 3457359) (lf 17181818990) (lf 40134926016521)) (node (lf 59926403964941) (lf 6198817656675055681552) (lf 59926403964941) (lf 59926403964941)) (node (lf 128107132035271) (lf 9371954888128416448552) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315742797) (lf 1153051256106614792) (lf 7315742797) (lf 7315742797))) (node (node (lf 927820697673220230) (lf 3441023) (lf 855785095410728998) (lf 927820697673220230)) (node (lf 26941189333009) (lf 79172890886160) (lf 26941189333009) (lf 26941189333009)) (node (lf 53331750412305) (lf 1080973869248479278) (lf 53331750412305) (lf 53331750412305)) (node (lf 141303419363537) (lf 8781496932788888633356) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1253401) (lf 927848736225869854) (lf 8560172052492199690288) (lf 1253401)) (node (lf 101717107957927) (lf 9371810764144247308312) (lf 101717107957927) (lf 101717107957927)) (node (lf 1777865) (lf 109959216463944) (lf 1777865) (lf 1777865)) (node (lf 1711434935858593852) (lf 129752305074196) (lf 1711434935858593852) (lf 1711434935858593852))) (node (node (lf 88859811120685952352403462) (lf 900825483422752832) (lf 8707908145663846449220) (lf 88859811120685952352403462)) (node (lf 140200686117047) (lf 864777997927317534) (lf 140200686117047) (lf 140200686117047)) (node (lf 7047258149) (lf 76974940848136) (lf 7047258149) (lf 7047258149)) (node (lf 3440927) (lf 107763548586026) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1597579) (lf 3309867) (lf 114361155321906) (lf 1597579)) (node (lf 10920940892388331929608) (lf 109962102505544) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 106115557171377) (lf 1080950780041494558) (lf 106115557171377) (lf 106115557171377)) (node (lf 15638257863) (lf 114358336749576) (lf 15638257863) (lf 15638257863))) (node (node (lf 7379454317793767399558) (lf 3309923) (lf 7674638258362913259556) (lf 7379454317793767399558)) (node (lf 103915728511141) (lf 756683910288834576) (lf 103915728511141) (lf 103915728511141)) (node (lf 5302231115) (lf 7379562415175108132908) (lf 5302231115) (lf 5302231115)) (node (lf 62129856700463) (lf 129751768203276) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 79724190736521) (lf 900799095143686160) (lf 8707664936990316838954) (lf 79724190736521)) (node (lf 106114751766697) (lf 8855148807692109463576) (lf 106114751766697) (lf 106114751766697)) (node (lf 123709085524113) (lf 8265006136212335362102) (lf 123709085524113) (lf 123709085524113)) (node (lf 111830139851395719213236274) (lf 129751902421006) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 972878684850651272) (lf 864785690750451747) (lf 1153051258925187122) (lf 972878684850651272)) (node (lf 105565532897432) (lf 9372026936926361485336) (lf 105565532897432) (lf 105565532897432)) (node (lf 794719) (lf 1144046255204073548) (lf 794719) (lf 794719)) (node (lf 141304358904001) (lf 6936777493816350752788) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 13221568645) (lf 3244351) (lf 114361826410556) (lf 13221568645)) (node (lf 128105521225897) (lf 113257751363651) (lf 128105521225897) (lf 128105521225897)) (node (lf 97926681079912863791333380) (lf 92364077383720) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108807456308923179341512744) (lf 8560036922513145774088) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 9887652990688889487364) (lf 3342703) (lf 140749837729828) (lf 9887652990688889487364)) (node (lf 34637904994347) (lf 927820693310390288) (lf 34637904994347) (lf 34637904994347)) (node (lf 1695823) (lf 94566053675052) (lf 1695823) (lf 1695823)) (node (lf 9372026984762366017742) (lf 6567806579146423091212) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1204243) (lf 734173610880778264) (lf 8707746001783609655338) (lf 1204243)) (node (lf 1466419) (lf 774702703892070424) (lf 1466419) (lf 1466419)) (node (lf 16376168596) (lf 1008906380142968886) (lf 16376168596) (lf 16376168596)) (node (lf 8121147495) (lf 855785093800116238) (lf 8121147495) (lf 8121147495))) (node (node (lf 122058542669974) (lf 1144008874291871788) (lf 140753059119208) (lf 122058542669974)) (node (lf 137451571396778) (lf 7379472335485979164702) (lf 137451571396778) (lf 137451571396778)) (node (lf 123709958062288) (lf 140752454778892) (lf 123709958062288) (lf 123709958062288)) (node (lf 3482023) (lf 97867541135396) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10134610055) (lf 3408201) (lf 127557308317776) (lf 10134610055)) (node (lf 15772000427) (lf 6198790635077291409424) (lf 15772000427) (lf 15772000427)) (node (lf 44535120437257) (lf 900812292504485928) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449960491) (lf 140749837500424) (lf 7449960491) (lf 7449960491))) (node (node (lf 43433863553039) (lf 3187075) (lf 1153051257985663012) (lf 43433863553039)) (node (lf 61027123585063) (lf 8265006115321614434320) (lf 61027123585063) (lf 61027123585063)) (node (lf 8781650092566125297806) (lf 100063611633710) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129454063665) (lf 846777894411141132) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3691192343) (lf 107212585238552) (lf 1098979475960266800) (lf 3691192343)) (node (lf 7852236821) (lf 7379517368183718068248) (lf 7852236821) (lf 7852236821)) (node (lf 2023623) (lf 8265069192104676802624) (lf 2023623) (lf 2023623)) (node (lf 1040507) (lf 1153051256509267982) (lf 1040507) (lf 1040507))) (node (node (lf 125905692598437) (lf 139648916504622) (lf 1153035866433257532) (lf 125905692598437)) (node (lf 69823350956079) (lf 7084369466302363254814) (lf 69823350956079) (lf 69823350956079)) (node (lf 1892547) (lf 2097375) (lf 1892547) (lf 1892547)) (node (lf 3457297) (lf 104464745218086) (lf 3457297) (lf 3457297)))) (node (node (node (lf 79791760605869319544422404) (lf 3293521) (lf 6936723459416915230756) (lf 79791760605869319544422404)) (node (lf 33538393350157) (lf 7084261372214724771856) (lf 33538393350157) (lf 33538393350157)) (node (lf 128107132035269) (lf 819749693805674540) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315693645) (lf 1152999579327774732) (lf 7315693645) (lf 7315693645))) (node (node (lf 1187857) (lf 89619861889040) (lf 7231970444888118886438) (lf 1187857)) (node (lf 62125695688721) (lf 927820696129224720) (lf 62125695688721) (lf 62125695688721)) (node (lf 44535388905489) (lf 123151745384494) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507057856721) (lf 1153029266142167052) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1261056275853262868) (lf 1080971123556745246) (lf 8781587024572645507120) (lf 1261056275853262868)) (node (lf 105015777091735) (lf 8855337958876459368472) (lf 105015777091735) (lf 105015777091735)) (node (lf 14564270233) (lf 927851482454802504) (lf 14564270233) (lf 14564270233)) (node (lf 14093884496544902529118) (lf 6272631656766815633428) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1035927981128999074) (lf 927847081589604387) (lf 8781695128555888640080) (lf 1035927981128999074)) (node (lf 17114325151) (lf 8265042151815214858270) (lf 17114325151) (lf 17114325151)) (node (lf 6778560549) (lf 6936606350433440595976) (lf 6778560549) (lf 6778560549)) (node (lf 3178789) (lf 134151828045866) (lf 3178789) (lf 3178789)))))))
set_option maxRecDepth 524288 in
private def p37934 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4cce47988f1266506ee4c2816702e20e8c8159039037630940fe93831e2a3f6c17082c7206a1be4802539b8b5a0ffc0df53998ade18d43ac534b8b460fa49a5539787de0f3c21345b18ad2141c2d8539580ea387a9c9d21f00454e4628d84e0a71f1524236538d8ebe4cba9c5c07502f94cce2d1874526654e1e2d69386a71315a428485b28ab7156c2b1938787e206fa9c2c8f311e24cda9aac845109a23cc44a87f311264d540da5383984a30a4619833505fa40129c0d32702ba225c0da87fd90a21ff29bfc3fb037d4cce9998780a6fb0d74858483b91ae20ea9bdc17f26f3223c9bbc8d70fd54ca618980dd26514bf697e81b4a6eb239c4728776a6e70cfc1dd536da6da4dc6422884d11e622543f98893036a16142da532387b64c8c99b52f9a5f223c29b7c84508154db61e3840ca6d71ae426d53698b560fe40df5347a68e1fca9b3c4d30d854d963b387650bd94cfe3b2872a8ff71fec99f840ea6c70b6c8b553618b561da41ff879aa6bf1dbc808535d909a4c140db535b829605fa9acc89511254d5e0aa853aa46748cc0bf40a188a2159204fc09f001202829a9d35303714d562a285b4a6a7036c612535187ae309298cd31908214d3e17e8410a69b1ac435a85eca6971a743c15349833a02a402b8152a68f23cc44543f58b5a0fd498d531f8b464c7a928c17124a14d1607281bca68710349a0c893267f2254426533d878e4bd299dc88b267323cc47853378b461d141ed8780a66b052c0d4533387ca3092998c15503514cbe2d1874507ce1e02996c3fb26354cae2c28774a65330bc28b8c32a64f15b42da53258f024c8e47888f3108a1032990c3e10b4a4c7e2cd92f5262223942a188e7111a16d298ec74507b64c420a9c153029e008a98dc173037d4c6617e8c24a62f169c2e05315a47e1dd2989c8e711c9217e473885ea623168c3af92f50f024c3e47288e711e94c360b38198a6171dd42da923fa47e2392984c0dd02354c1e2c78774a60b22543fd530380d6046a980c75725ff224c44a88daa5fb103497dc7f325f323cc422438d82d61d341c652f787b240aa97ac75f0ee94bce1ee8c24a5e3169c34941db806e076a977c5770a714bb62b98182a5d702ac935480980fa202446f87c48c5318ac3148564a5d319b436052e78ed21d343ca52b3839e18ac95952cb839e0e741c285650c564b2a972c8db25c722543f752e18c02193a96fc60508e6194a96ec6010d194a7e94f8800a5b7182434852d98e160cd296bc7010c021884115864ea5ab183c39b52d38cbe0b6c0538256a5a3188411592a2a59f017c2b252cd814e0b4c12b52cb80ce0802964c0af04c14b1e40b87fea58b074c392834ca587074c394834c90b3222442c52c1a53a1ffa12ac1d30baa0d320fbc2d104aa094c2e5800503ed4afe30e85eca57b114401144418862110295dc1d3002a0d3290cc65f24314ae6301928ea56f1b2c32752b58aee1592959c0670405229e46788a6a563198434547d191c21f42957c60725114ab647988d09037206c3db92688f631ec400347b38f66001a955c1bb01e522c646788b086374a4c18d521b839a486a3f8c1830f871f0c3f841e7839a181c0f352a98c1a4a9e0e681e6a54b019c2b242aba53e22ba0f0c1cd00860aac0f052a380c20802950c7d1253f238441648b58c22078e0e681e28f7b1ef445a529d91be202294dc1cd0096184c0f3480d8c36193a3dbc7b7101922862e787bd11414a6634492978cc64a563328596a527202446f882a83f717b401181fb0bda008c3a78175071d4a46415831883d30734308872503d200341a6528f8e4a1cda946c80b1033238440c52818442073494681e50ba2174c940528d8012002c10085db04c14a2e3338260a51307340f45287902e1f3a942c4370096184c2235283839a181c0f1481791be205a940c2010026098293fc557071d49f645987d591121f5293dc5770a7549e63e99277919e215a93ac23124e707340f05271839a012c30981e4a4df22c4401c8cf1005031e3e780c6913b1edc44e85cea4db02bc935c66d04c11a4e2ba85be8d1f1a3c2e98692a4d3072402982d303e5499e3ed80fb91e61fca07cc0f9002603ea932cc1f160e03746d2526380a2185c0f95261986a18e465a525f8166165a92ec0b10b2d496e20887c191aa235c42447bf91b2236c3df87c110c61fbc236854b0301496646c92579192218a92ac5a70af6147c2df5253962e2c7c31a8b20a4a303a40de46578e12195632b85d10ca9493e387833aa49b0c4c17d8b56a497169c2ba8564a49308441048e36a46b16a491a4473890611cc2b252478cda1b0a337c66f04c149161df849b8eda1dac2f644958936154c24a5241839a184c0f4466b81b64902334c66b0cd2165a921c57f0335490658880df163548fe473888ca47b127c25a523b9f8e08c480552399d1208c474748798f8221e291bc57b0b4e144491b87910b79151e2a685470f0148de2d38511246b113427046c78ed21e5a362c6c70bb61b12919c7f311e61f9a918c781245f1fec44a88fa833f098433786710b2d06560cf8557032948b630a865f0d5548ae301864ca45315cc3ab522782c606d2912c59f0a1a15b42dc52238b32167c28192218ada16c290fc0ad0b2d48762f385d32437011c0f4521983920b6412a5217828a0d3290ac1c503b5) (ReplayFast.packedGroup 6 0x167c2da8893111e225446b88db0fd61ccc3ab875b0a9a05fc0c1814b043214e493890bea82306ec59d8ca9193e18ec235540f81a205640d3540d835206ac0ac81512817032c01154098b5211342b2540786c242ca9a2c5ad26894fe618886e491631a0c42bc8b110ad4f76476886d912a21b2993c44b247a11a442fc85f10d11fbe2cf93271126223c44a88d711b61fac9ee446b80f215cc9fc854d0a92060c3f687ef1192225443188db08d61d6ca02c43d0e5a14da074c0e501d2008a9eec57300f218ec9ee540382ce4e6aa00c59f0b694ffe2908091032e158424c53f78ad64fda9fec7410ead4fe62b9863b27f21d642a588d911b6232444a88630fde11ac9fdc17b087a052c29c53f98ae601e431d818325ca1d629fbd3290ee94fd64698752a7e716940ae81b48f831f0420553f1829605ea9f7d2f908214fb60a5853a90c3235c43053eba6f205ea9f4c7eb11ae212420653dda7ba060a9f3c1670122065a9f2c4e7197523c647985a311e21e029f1c69f19014f863a08758a7bf02dc25c485d90e22172619c5a518654f762a68758a7b718dc31d8cb2a7b3112c23653d7889a328a9eac6e727a7235446b88c4a7a3140465047b9800e22243dc53cf87ba32329c0c5a5270149ae0e8926aa79b05740bf53cb841240129e4c0b7026d4f1e0398182a44f16941f39226a74316ac9d053c58a0632829e1c0db19014f060ca819702d60e729dfc0e119014ef62d283e3244d4dae226936a90a3495c3f647e390a21f8a9ddc17b27734ddc3ee487191e621c2945c30f061a2ac20c2c1d1251505ee0c2854502f54ede99c88c0a76b20e442253b382fe4ddc42453af8c7615bc03b844b09e611b29d5c897271f213c20948c79192231a936c74d24da4d829c1c84508214dfe1ef8bb8a6bb144c91a482991f2232441452fd8b4a4bf2994c75711cb4ca447253338b4a0bec06d935d081d4c969898846a4db1da41fe926d186930c62d18c30a5ef1ccc973c573266530de2d19324986b16b4617c17303852e8e1628f2e964b4bdc3ab47f38b3e166c3af93828b8315d42e041bb8fe60f3c3f981bb07ea2e8c6178c3525ce06a461b814b0e7a4cc459293538ae605743999332a65b4b943ab52e787de169c3d092e6a653239c469530b872a30a2918d38f0ea530c691881b4985305546144c2f8fe606ec1fa8ba3185e2c940ae8c31186a15ac979c59f0b3616d444788d70fd60f3c99a817e985f1fcc615c3cf266130a60b5857903312a3e2d6932c8fe74c2c2ba8c2926fe2e8c979930b0b4e16fc6158a8f18524dfc5d19329164a057461a85730b4a30bc47987f326a54e861fe92e6a65330a498585a70afa17042df937f174630ac1e38a8f2652103420983e127414ca698585a70afa16fc6158a8f09ca06ec0b5937f174630a442588c90fbe05540d38197016e01ac08a932902394dfe98585a7265a06ea985cc29186a30c42cf856b0b3616d4449888f112a235c42687eb27562c949bf8ba302ba05fc0a5930b03514dfe0dd817326fd4eae2cf8c35185215ac2cd85b5037605ac9bf8ba311262254426933126170f0c985537f837616b49bf4c33836a30b697d8410985730d492a8523185619546198c2d0d1e4e9e31a867920d14e7626980f8a70b4be4207530ba5e610324c2c5a70f464d420ddc1bb079e2612613c59f0ad6166c9854985984e26145d1816326622c940d48c27186a15cc3a0814b270a4cce0bf92e5245126160dd85ad266630c44c28c3726d21e842ab85c0a66730d461387410b3e15ac2cd85b51126225446d81a9270a05549148b24a55b00e406b4987a55a0dba41cc8f3107126164c3898503764d24592875f186a309c3a0938524524ccc46853858e6630d29a4c5ad02ce15f40df81bd0b82105c20d81ab269206a2956d2ad10714db699c88d0910323cc440854ea6331d1c3a585eca5ef0d7c0bf4c258b1e4cba2dec5a70a3a15ec2de41bb984e30d461481bb1746058c1ec9319164a0e8c2b99039184a4bdc3ce9385186d4bde61a8c33275e495461586550c6a40c2612cc27186a30a498c83a3207206ec5d192f7164a15cc1ec81630b4a30c49b884110f52166c3c885b5206a222c4798c250fe60b3c0dc5319a6da30c42d3857d0b82309c61481bb174616fc9ce8c33275a30d43a093190eae15bc615851f073a4eba98cc3d911aa235c4249318a73b4eac291851727394db66138c2903762e8c1ec81630b4a30d42b5936c89a30d3c7e041bb984e30d461484d1164a0e8c0af8573207206ec9d393af0f3a30dc9d8c3db270b1d7c9c28c2ea75f2a3c6148c33067a4e961899004909f21444274c2f908a1f9c206817f07864cd2268c5ad1852309c4c2898702ce06fc0de80d9037615f42e085bf274a2a3c9d58c33067a1e9c18987910f16404c61285970d3e134461741bba75e06ec3d453a58b5a059c0de925101ca4e929d7c39d20714eb63969356a75713943ce85170a3a30dc6178c2d1856168c3af844b093e4cdc26293a991f221de4648876a74f30d4613874124aa30ac9788c350ade13942918519186630bc61686350b42112c24f875911a223cc43884c30d3e30929d2c153073a06629d1c07503054e861898c370f3a30ca9cfc7330ead4e7654780dd185d4e0e3c0933b0b694d4629185c2a4db49b41de41bb984e30a49cd93510375)) (q (ReplayFast.packedGroup 6 0x15b43f893d6a4434884650536b96764daca1cc15f02ba3244a1bca8f17794dae0a5806f134226949b58bbd24a2503c0d38123019606f49fbc16d00454dae9fb8b3b194a01bc65493d7111621c407d943726d618caa1bc06f08d6112481c8521065e1c2464f903104961184942902ca7ef32946508b3b19524f5c447889b111621c42b6839f0e664fdc910cca70d1e1ebc91054358e7a50be3af8780a53f056c0ae81bd1779375e33c86e2990315b42dc49a38aae06f2319cca1194e1a3c33c8e2288933284a0c8ca6863b14e429d81798c1e111a037d2f1194a05e40378ca908d603fc103902f1c3e090c11b823d0126417c7e4900d193e18cc0198635242a4a7c18e406f994a01bc0bcc179177a26844d2902f08923dca4cfc58d09891126928815902a2008c1cf8173268905e659d856d02ba50bc0bf406f80d62cec652856d08d605e4817806f177a375c6548ca50b3e166c2d9906711161ebc438832f0892403409d8c9f01b203b46518c81089622042648741059a0b24648904b06fa3f823dac5f7242901be0148b3b02f201ac652856d01fe11ac10389a3133e166c2d9906711161ebc07d86cb065e1124806813b193e0c7406c806f105e06cc0d081a30f6950ce3dc8886a85b1d343ca542b8c0a111a9e4d42d0ea51126197888d10d2222c43885770c964c6c24c849519463284224843d093e131425a80d927914ffe44d93ff285610f4396853ea6d7148428d8c9f26d6328aa14d429030550c69fb8c90a483012c920542f967632a42b99429a6ee50a2a16c54908cd4fde3ab87390a921cf465585ab27ed50ae31a875aa853223c2dc5407911616e29ffc861113618d423385490eb14fde3b483fd0b2e1e6c24e86950d72130c65153d78ae616e29dfc49f09854e462c58776a713012422353718d3a0f943c2534b8ebe4d2a9b5c44b277e239a9aac4dd19454b3601d803f0a714a2e0ba926380ba1592924c67920c114f6396814b0a7923ce0b7802291cf16849eb48e18b364fda46fc59f26e1235e2cf935483ef071c0fb47bf8ae21efa0cfc1d1033d23562bf93fe919f010c92048cd86be501a464c51326d522fe180928a917b16a49c848b78b3e4e220edc5ff03b522be0e392cc9157083c92448958426498a0dbc5a5036d07be0e381ee8b73167c2dc434783960d1a0f9c1c703e507c60e381f084af072412b42538392094a12cc1c904b1096e0e4825a887f10c421f44c58b4213122dbc59f0b6d1e062d18780836716940d941b98b4a06e23c1c5a30f051dfe2d1877e8f0f168c3c344cb8b42132a264c5a10991130e2d084c2898f168426347bb912a1eea3f0c8950fc11ed646787b48f93233c3e4488591c222123d9c8e10f65215647088548fcb23843f2480191c2200244fc8e1115d209646488248fbf23243ef481591922052441c8d71105204e46b88129137235c46a483791ae20da434c8e710d120d647388349047239c411471f91e61c7a413c8f3104d210e42188be9113210c455485b9086216a43fc88910fd1f5e44487d68f9722243e54841917a21022e7c8df0b9d1ec646f87b09133237c45b471f919a1c7a2e7c8990b9d221e44f85ce910b226c2e7454f910a153a441c8830a9d1eee443854e800f1eec00347b58f6a001aa13c61703eb071c0fa45b18b3e16c2a12c6030e6d508e0b181b58b4a06d2a10c56d0b67167c2d941478e4a051c1bc834ca7cf059c0df47858b461e12914c74124514ebe2bf93e6a5a7072496952c983a24b22951c1cf25454bae0e892eaa4a316b4928466f83a219ba363c5ab0d8d07960e681e48407073c1014205839e08122e1c5a70b8516fe2d385be8403073c10041ff839e07fa0fec1cf03f912a621d84a8888f10dc22344dd8b5213722e2c5a70b89116621c845884c3074413044df8b52137a26dc5a909b513862d484e089c716a4271479b8b561e6a3c9c5ab0f251e5e2d58796869b074c1a6521783a6485a0dec5ad037907062d681c08f2b16ac3ca47998b561e629a8c3fb18694cfe3a3933ea5a3073c9685281851e4a02431c0d1019616d6011815302ca065a235c46b0b691a4e2d3935088d72cec0dd8ca908d650745538073283e027c714941d154e507c64f863b0ae6169c3ce8cab0e7a1d6446c88c910c64ebc65185170d25507e2d3857b0a3a16faa0ec5a70a461a4a235c46b0b83169c2e0446b995206ec6538637167611ac553833d00e60c44a0e809f0caa3952a0ec5730b4e15eca0d88d511ae23142df8ca109ca19e4373541b8e661d6a235c1bb24aa327c32a8ca9194e18dc23585bb20be13f4650446ba4aa327c0dd8ca70c6e11ac59d53c38296069a0e1c5ad038530be06c85ab27862ef42008c2e837f16b40df54198d1e19e4819444f889e1592a09c5ad24a2032c08f802302da06f2a08c5010cf248129ebc1b30b1a131298dc44d0a2a1262910c67920e9217642e8468a16f15b42cf818326f248823f8c7f1112d16d61d285b491274db43ab47ef8b56100498d47eb8072025a2dac1bb167632a465285b50aee327c2cd87ee8b6b2cec6548ca52822504c3d7859b0e6606ec2b6859f0b6a224c447889511ae236c3f587570eb61534316817f0306052c0358073043214e45538ca124e2148485b849909d24f5aa09d4131951505e2ee864ea82b166c3af873d27ed504e0dd859b0ada) (q (ReplayFast.packedGroup 6 0x15929bec26d04f2446a8d0d1a12a024df48ce550186a60d5c86651a1a1c246848f754fda9fa540a478c8f10b6553f6a7e83532a01548630682af2511547e9bd9222aa3b5004a8dc88f11364e7aa8cc15f02fd540e82395032049224e399875f11261e02a8bc75725fe16caa8ac73d0e822da2a89c73d0e823502a88c57311364ddc3ac854d02fd539e2b994e6aa1f1da4a5b87952a1b1c9c90b550b8e4a485aa84c3bb0cde0ee2a83c00b04c154160ae8be8aa070d3c7e8550186ba3efaa7ed4fd203553fe28b85c2a9fb0d5c7e154fb853a0612a7cc5850b0630c28d0c34f234153de2109316a9eb15ec98b54f38eea0f0c0d454f19cf238140868f10a9df11342898498a9db14342db54eb87b2058ca74c8df0819539e2cd8733297752eca004445888a056497748f191e2222aa72c07302f5538e0058098a9c34c4c3ba400790b6001aa6fc69d0f09537617f869d0dc9536e2e78852a9b302ac13054d7a44e222aa6ac36f10721f9a3f5c05b0fd5534e21d8596a9a3225c3f1811aa98f0fa4a6354cf8d72136aa66d22f0f09532e17f80db02354f8603a863527c153261f194c781b606e2a62c67101660982a61c0fb277920f641e883b260a309647b8c24a9831834a5fc043251152f639e8756a9774bfc91454b9910e216421f54b78ed20eeaa5ad2e3030552ce3af873d0ee21d4c366877ea8630374a1884c6a963037408a54af81ba06caa56c1e500120802653c73324511af642d88068d771af435d85ec91ab182c223406f80de055403788d50afa14e429d860f0b4e329c0d39255088a52ae06b8ca5243d116622c8564a9530374a1d54a790da23eaa0dd41b0f771eec46d549982c64e343a2946d910623da915d46d03654886301922b154f177439b48d580de328c553922111aa01ba9aad3592801235604a864b0af20554977853b11aa065c307855d216e32963918736954f2a9c0378ca38af22ef60aa8bbc994305542bc831c977b14ec29c860f194d2a9e037857902aa14ec3968539194a166c2228ca1194606540cc949900d6120423a855d02ce2a9c85b8bbd0a064cc40d3875d07861dd49aa87e311dd328e037857902aa328429c8445194a529c048848108ea062c5538503034e035c05680a9037a13745de8ca301ba3c6aa53c06f0af205549e054a58ed21e6aa51c55f093152860b5819ca93f113426d549d8c6e1d6aa4dc58b09714f2644d8861279151ee33c947b096552660488194a92f15542b18196a92b112c9df549381d6008aa48c44b11cd48c603b863b2461523e9a385b2a91b023c0ce472b86961caaa44c745285d52160b381bca6ab2a9c05b80d7022a02b40549354a907417c7f0820d1f9151fe43b8890a8db152c262545989d24efa9aac0dd26a916d60b485b4a86f1a6c26484c70a9650c62c681b2a78b1d7c34d877f0a92132285bc539034e32ae022945c995321dc47c8784994f069c29c8c9f808a111a648c729242d2cee05b93c29343168c0af87450f7623ec3bf4449a8b223e2037c4491342329c0378aa716763294a0f8c9f09fe328259dc06f278a2a9a4d0c4e500de2a9c286850b194a520c64f4449967611242b98ca888d7130c9d4877e889311242358c91194a15d498b8ca90f3a1ccc655873d0eae236c97189a099232cec2cd8ca90e6642da4d0cb3b287e32440c1815d286d11ae224806f154e2cec03a8c9f283e32942cd85b31116223c438889b19521ccc9149430889311242ce8ca0889326846538b3b0892327c235814b195218d43df941a985f057406e817d0c674ddca24446b80de51fc0d34449a8da15d498b92f1290a2684653806f154e11ac59d851119421a3c3198ca30cf21234240849f20d24bbc0a58ca90f4e511c224817b192208f43f3901110e230bc36a84c6a8db52144d08b3b194a32a485bc5b3111e226c3ab854d216d269607881bc9343488459d806f154e01d464f8577194e26844d285a7262e328434786790f4e11241cf874d185e3c7ca36948902b2054401180b129171da42cb5489a5de11140d394878152035aa42c7331951520e2bd85bea9032184236547fa88618caa3ec4b928f7162c3b854798ae21cb429f843d288b511423454778e9a10043cd54758ebe518e39e946291cf0374473547387fe51c63b48794a8df21dc3fc546d80be0282a35c69d0f0551a63af877ea8cf05fca32c54d0ead518e34d877ea8c3162c3bf545f8b1e1e02a2ed21f01ad489e07d9339184b3094913545b8cb617c431f8683113e2292a2cc877098d515e3af94558e7a1dfaa29c3b70b2d514606d83e90372513e9178780a7c350fc97293e0a89b00ec04c544b815e49aaa24c7f710ea239aa23d43f25ca48a2a1cc3e728724cbaa22c54b0305510e01c80d700260262a20c73d0f014fb639693ec89b319a426c84a8a87f057c0c1543d8e7a1fcaa1dc44b09894c6e304868a80df01bc27292f1263523ce0ba88f2a87323ec9e8d30503714c6e0378ca5194213ec64f846b01264f4432584e9194615dc98d53d1994a01bc9e88ca6a7c7222c9ebc0fb03654dae9d484c28fe313249d4878280df01bc3f88523194e147c64f8ca90c6a1464651844b1942127c33c93e3253f130c37088cb90f2232a42fc46710be12ca3f8cb3b28722cec6548ca50ada4f5c447937702fe32a40378b3b26d601ac093929f194a) (ReplayFast.packedGroup 6 0x38ac72a90a1041643bab35c2352ca959a60b58564871f05cc1c7566785261a32b32cf6906ae3d82b31c0e7094e13723bcc5051bad1dce3b985830ef1598633d86e2a703160c2c79380a95b002400980d69beb18841108607295937c66fa8df1050e378ab2fcdd51bb60a1c6e3565d83a607441df54fb815653ea949c053252522560e38894acb704ac19947eb82561faab28c5930b5616b4b2883baab8f010cae356598ba60792b2bcdc71b9e09946e556558c0e010c0f2565380b604d2b28c37d0805593e31081feac9b18841be81feac970a246fa56498c0e08ecb23c03d03c901ee40287cb00f5591603e87cb1009590e2d585a70f515906310963f8dfa4b82b1ec05b040558ee31381feac7301840fe563799ce037455c56358cb61a0ab19c05b040158c602d81fcac5f016cb16c621040158ae08080be974f2e9c5db83e318952e9e1f483e5174d58a640287d5017d589e0289610ac4b08a402d96238c4e0802b10c05103e9587e2d485ad2c3b03fc07c561b8cbe095ab0cc6d52c2f185431f561580a60b84b085613864e1e92b08c61903e5583e36595eaac1b02a407a560b83e6582631f960791122042b02c6272545580e9638256ac0302bc03080fcabff15f498b5279806210fc93c80c0abfb00ac90a55fb8c1a0a6434855f98cce0a4c96455f78bfa57d4937d26f0d054d9e33086270dda4d9aafac02f242957ce2409284abe3014caf852a186324a8406155f18c2e4a4e1638319252607ca2e3c5c70b961a0a7ced5f11f3a0d6c85455f186a20d3c7c255ef81a606baaf6c6a50f0557ae3308688830f01640c395d288a71adc22984da816b03bc05a54b189da52c2af4c5690b71579e03095a0811715e40458157032d57960aa85790a7214ec307940f034e032c22380910b6a065aaf1cecf21360a248b455e1807e18142438446abbf199c30682990d19577631b863518b541ae83890130db641aa9b6c73d26d9576e0aa8538ab3b15acace85b8abb3231c448559dab3a224283dc331085938ee22d864c9c5738ec10b8211043638aa71dd07b0432083471d55d7abae57648b6507ba0f638baaecd0a7050a3b5aaebd5d7219a09ec77c55d784f209fc75955d5abaa44cc862826522cd5756aea826704f24232aead0a104da44529edc6b90a4a1c62930c1bb27b6498466755d380760272ae1d5c32199574675282851fa556feae895bf1d8609c475755bf84ee56faae8cef5218e09bc89a55cfab9e09cc142908eab9f3b1c1368eb0ab9b15ac2809516ab970834108909a8dd31ba497055c9949618d450b55c78c1a0792ae2c7e3112d570e77c826f22715706746826d1d1156fe1449088ab7b010c93955b58cc21834ada9288a14b0994135826921524654a908ed8a127424c86e826b214942b68538eb30506437a842c2711eed41ee109907a9d7f08cc9394eab9d7e3aac138826f1db53aae85682771d553afe88f908505123afa84bd5bd212e454413290aca12f09ac1389096ab7b447c885827d210956ee306921aab73465c7ce8361215156de30681e2ab6b003c0089318ab6718743a855b1ab62140c2868b88ab6329c42808a6aab5f1ddc1e181aaab5b15aca0055ab8b3216caad4c5990a0216caad3c0f101de008aad2c1071e49001e0038440ab47011c0258538ab4308143a586270f3553e60b187410ad60f9ca7c94d7a9ae50029f6c89b26ee4fb2acfc1c703960dc2acec8c70dc5566e2bb94eeab33052ca9e55978ff221dc3fb85a52b2d11be2b9863500ea060c428846eab2f037422588830b0e1312acac57302fd4f862b993e0a7db15cc9f69228ab1f1674ac755938b16130aac8c43d08dd4fb69f6817eab1f1d7c33c857525e2139424f947511ea21a498984b3280a1dc2ac6c49f0d3612e4a53877eab171c94ac4c6090e6d561e39b860f0a71561639b853eab071d7c9b6c75726da1dfaac0c629040955fe2b0817109ba55f62538022aaf74944a0655798cca12a2abbc577093155d61638fe6aae701040228538a6d71a94225849f26d61e1a074d55101d1153e26288770a9d32461de8c91077103a607481c0aae34c643cc556f837e55442ab81710382069c29c80a9008a008a046c08d0102008aa90c0432a4155b605480f6aad70c2c8085569a482091aab3c771017a526aab2c4b9097a1284a6dd4db0881558e2b69400a8270344a095561812604eaaafc889100d54ee2fb9215258207caa97c0932a5d406e80d953b06aa0d447e1501b9ed2406c1ad8fbeaabb5004447889b26ee2c92aadc7450fe5502e068940aaab30d4c1b755578d02554aaaac6bd087d554e3ab88e50ef155460b681beaa9f4c04a00554d8c7e552e03e95498f9622a2aa3c4e92a8b127c263550582be54129fbc17127ed550e3528f20aa831e8498b855726d11eee22587baaa7f12a42cb553d879e06a2a9dcf6d069e3d82a9cc0d3057554de0838f22985f112c61755358ece1e6aa99c8030fa554c63408776aa5f192c2908494aa5354a4a98952f221e0a1475e553184ca09ec13c8ec2aa5f09b41378eceaa5354a484d8ea904e6420aa94d5291d4e09fc844552d84ca09f413c9134aa5709b41389168aa5309a41338eaeaa4f011ca92c611251148ce0ae923327e530be03a8c2eaa47160ca005503a67616caa80c16302be2c8223bc48908ee159230fc61f0c3a)))) (q (q (ReplayFast.packedGroup 6 0x16749948daaae3336aca1a83e51a19547e0af951e9e971ccc7a5569bad3606fa7a5c56b0b3254f40a597190e821d5c46d93592b5613942818f4aae4303b40de4f4b8b5a0f3c0d580412e42494406980cb0d1e0544b3d819f004617640e685eb136e1cdc3408f4aae43010449789332e370fc49c3969b838202a4b4d571987ea2d94b5dc56b2802223c44d937728cd4eb6a648cea92bb5c6c4ae8d670ad616645fa96ff275a34840b596bb1a9e13ec2d9888f2bb615e40aa8ca1087a4b349e4819b0c760e5c62956bbad7635bc39e856b2e321fcab5dc16b0b561d34b5d53ad92ba5c6cb7f8d67275a15ac2cc8d4f09f616ccb8fc88f2a9f226c9fe53adae3615fc9d6874112ba359c2b585992a9d5c6e4ae971b16e55c769df8d60ae3725746b396f9111e226c2b587af29ce348439987570e7a4e846b7571987d233aa7abc55528e12576615895d1eae3062b8bc73d2a9d3d5e7ab8b1eae2b1134a04966311e55bc630887369eaf1ccc2b9859d2802223c44d93772b32519a4aec95d172e15cc7ab8dab0e7a224c1f48d0c9eaf2e5cb8a8d3d0e660f3c1fb85ab0ed25c441de819f2dd20fdcb8887690b561d34a5286690b2e12a468684cf09aa13645228a471602036ca9e815911e6159495a85331b065bc47ab57158e6605743a0922911a20f3c41c9339271a36ac3b483f307760cfc1b783e31a1957ae26f84e3089a14aaa9ad5eb2a6a1a22b85d1a923d6106c8e5495dae1615ac2ce94011116223c99c9377079e54f4b89873312ba2e7ca1a83e916ad25761f7815912ba256c2d5874d0ed25c44a52859711e619a425484d5099e4ad42b28b7f0a6613ec832571382964f32b88c5ab0ed2497c1de570f8aee5022b86c6810ee55c2e2b5859d2802223c44d93772a7a052c9e68b652e131d049cf570780b60812ab3d31310d216743409566ae0b329439b834b07755c0e942853e90c75ab4431570189f62baab7fc72d2dfb15e49ab56fb81061262b7cc5992ac55bde1c9832b272d5bd69e696f3a6f2558ab78c4fb09fe2c02478c3e901b623c4b77c58f036d5bb60aa8ca12dd74b340cb56e981a60f440d548e5878e1cccb6588e50ea95b9e1848410a7df0f1c20692fd104f211c2c78697a62618be1e382e98e661dd2172c3df27de50d20b0c0db0a0a0bf41ee8c2d082215142a6816302c22114424884b01f6209c44d87df036e1d649cc81190236068c31b862f017a02ec03f87c5253a205cb1082e905ca1a5c12c56e588165b8e992877291971a7cb6f88cb0dc55b86282869f2dbe232c3bc56df8d3e5512b6ed325081d5b6e004800b01e530b606d83dd185a06e2b6cc8bf060e06eab6bc49f01ba06cca3784c4a7ab4f543ac430f861e0c240dd53b588224ed41b756c7a64a104a592c15d0e7a0f8459280fb26725b1ab6ac3c5060e104ab68c3d902ba511c91488d111ba03ec42796d0ada70f8497e858f186d5b460dc810708215b3e2ce83c90826211c434931329361dda3c0c8c111864ce443487812937160ca4d4b25908a2c9420656cd82a205640114b258ae623443f38b24ad971cccb64c6790ee55b1e1f0953fa882163c9f951e991ca1dc28a5c4fd0a0a2b6286ed0a32a56445a7a5d14b23d209b486e4f2d9e963cb41368f34a317033c0d5513f8872159288cc01b2a7d16c62cc85b08b6b155c2da5093a126446413e8265229544668c5827122314446888828304d244fa888d17904ee4442b62c16502915b0e0b48068ad83114403456bf80ae00e404d41998afe065c0cc809507395aeeb5d92b4ad7b15fcaed81550902065ab5dc57f2bb6055423a819695f7141428084eb15f55ae698b85bf0a3a1e9a3aac7550a861d6ab5bc73d0b3a1ccc1e39310ad6b1a6cb59c7852d634ea4aa256af82d6023c1cb819cad5b05a40438196ad571cf41f09310ad531d343a3834cad4f19e431a84fd093e112c94f56a58af614442df56a3878e1ccc99456a18aae16fa92cc53b2d261cb421e875b24b2119ab4fd43515ad55862909560ad3b14644d1c9a30b7d5a6e0b88143004557de14495f6abe30844af855838e7a560ab4cc573278d511e2b99446a93b15cca4e543982c650e2999c3dd2665599e3339666a6e31d149b855fb8cce57eaa95c2652a5553260b194c88e3f15cca1f452f8a5e1c7ab4bc75f266d1fae11487ea8dd3186c37440b5894e02d275fc03d1d7d23262d588c883b707140ed569582ce4e1ab49c5750a7155f627084df08aa55f2b48c891118e1b9a3cbc74b0e8e4d949a68796ad1f13bcb46c44b09855a2e3c6879d2496189426a86c2ad1305cc0e184d98b2e02c426c53298e7a4ca497a55c9886e17a42eb95c8ad0f40ac2039004acf710dc21c85df0bae15dcb3d5539864a54e2b42c7030d115a0e1e783f3296d5a0647a967fa6261dc2ac6c4eb2b1959f62ba8536a14310ec2f284390bbe1464850567b8922124c049864eab9b10dc2f485d70af2572639b8536a3ff47f48bd86d123fd428636084daa1031b0427141e58466079271fc5992b9938aeae48a46915738ac85088ab2102085471f56798f0259de2a681b4aceb0754adf82872b9d59ceb34912904fa4432b34c26504e2456a515c74d2cd1284e51584e909f6284a515ca2b09de283aaedc5792bb559c628d966cacdf3b34773826b1d8159b621d8439299d43be2908096a143) (q (ReplayFast.packedGroup 6 0x47a439e875714a2236c34092e3196606ec03c8180a3d333441b48c7aa35f169c90f859701ae146425450f78ba6178c39b4f3f880a06c40f692f109ca17043d187a10aea5724396814b23d20f4c8c596e9035602dc9dc895b173e5b3420281b103da5ba453883d303563cfc5b283e7271a5ce447c85410ade21dc5bf96a51722127c85ac0dd09893cfe1e983ef272e5c14150831f0c062d5c59883e901b646bc85a8f3f041a018487b53b982ba4ee49cb974b9e964b9a9dcc15d0ae60c7c68ad74b02ba31ec68a8b0901b601cc0c093b902295d3e97b9588a3d310140d881ed0b821e8c3d0872d029647a43408b4519a25d360ae974b8e7a4b9aba4c057012d5d1e39e875f14a1547e3af951ea85b1e841fb942cae8b1ccc81b57438e821cf46254f4b8e823d2aba0d1bb2176086472e573d85461a3ab93d1ab06b642f28e0d15b23761b548e05707848a5c1c125571585222932a53c59d17222e7c91e94a728695a062ce84bd27ba1dc2aeec74d0f31547eb409434aa3b0aa4347550f8aa2165aa49c7252de15056304860b0a7d4bde2ea85e30d1148c632a95dd20d147a63479032948b0f2c2b7955292af1e8c2e04833abb615e49ab860f2b9a1cdc2f595e483db0fe4a9e81d903da29144ab836b0ad620cc59197391eab0f945884a458ad616644ab8b132e322c8c39e8a4514ba140ca8d85b2948b0f3c39e856b0e665054ac1875707961a5446d93592b56139427d84e92dd22efc5e1896912ca48d4075940c92af052c2cc8a4483db2c74a8f8be5163a052c0f68a872e3230743af873d0b3a15cc3998a510eae560c33a8681178a0c9c0ac86952e3230741f783cf12f625e40a5939723160e4cb6688f3176201cc4ab8f5517fe47a460886a517ad47a62d48455256a144ca4f837b20f716541dd4f558c761efa4abc97b12f2139427684ff0e2a30445ff86430b521134a4f84a50c8e4ad43a485ec83db5bdc5d8873306d25ba45e241d983b25c9c0f6495589d256aa449c3e72e7107b60ec953d03da0fe2419c3cf0f3e0fcca8746778c1a4a220f6c1630e821674419895512ae3d545cd83e7271a1d7c47a88f72626226c41d873311261d541b783730ee215bc1a186170cfe19dc2e788a30c7e07b45aa48f182c64b9a419c14b02c60d9e3a092f683b354f41fc81d910660d9c2b58599079e41ec53285032802222c07d88f0a0f7239c5b48733282a0f2cb748b3891cf0f3c3cf83f320f520cea9e81d906ce0fe441988e694a347a43ab4a4d8156035a473d7190ad616640a58a4d07262cd4399836916925ba453a85032802222c44780fb10e2226c430815911cd0da61e5836905d92936b8c83ef079e15ac2cc972f14ea140ca00888d0e66559c5268b4891cf48c43ab875517061ce42a685490c5a15dc4738b95281253bc0ba8096949b0c9c9cb48338e7a15ac2cc951c81cf039ca49436983ae23a441b836886cf15ac0a596f9111e4ddc9e6434784ba0ef20ecd53d07f207645b19715068e2d541b383e90a8a5ce21b3c75f14de1cf4b994347879e0fbcb7b8b2f0e660564b748b4324e61a041e581d7218e432c304970483b30fe41e781d90f3e5c641f9972520f61ae45688cdb01f2036c79241d987f20764a9e42ed8d020f2c3b941d982960bb40ec8d4085db1cf49a941d985da16741e7815d0ae6052c5288a4d14a6293c6888b050e66036c0bf92e70fce1fa439f873b01f620d498981b30b1e06840d187710cea19fc3408677199a221c450832710660d1c1b381d50576033c9cb96cd0726013463b81d90f710bb62ce83310ae60bb46a0973f19b50bb61e785732dee0bb4b9e973f87d25ce2b9ec73326525ba41e58c8885db344463b81592dd2333493983cb03ae0bb484d573b8c224a9ab9cc73d1125547e1e797372a3e3072b9bc5730e82224c1f28bd69eab0f3c3cf83f32e4a41ec7aa5703a4f65c0ab9ac3e31a213d5635c8a6f16aa03e41f1866b1ea95ccea288b54984b1fdc6125731a272446c13c9094ae5f0cc42135715ae322e6a96ac57724f64bbc222971525a95cb6399932d0305561eac3853aae57127424f88c91a6d5ca6a288cdaae4f15ac2cc87332802223c44d971b8e825c6ab92c3f30d8d0ba698982e891e3547c478572387a654e2980c73d26015c563a485eb2e295c6e2b58756ae331e7c9d048f196d2545447856898d0a17b293fc55524fd4f6e9ed871299c3036c670551f8b561e7c1f987690d8e5c442cb86b10d7212a2a5dc3f3085528661f9947092bb1a0405e84b891e323c45a544298f3e0fcc21443f992ba0fe4b4a815502ce2a3c0cc8ca287f325741fc8b731ace28646a78a8f1a4215ac2cc84fb0b66223c44d8ca6943325741fc8d670ad62dcc5048a07143234843a094bb0296547c570844501d20f5444983ff1add52ee2b5859924f61cb4a5d4a1992ba0fe46b3859916e628640a58a458e665aea50cc56b0b3216b4a00888f113649ec977872d0c1e1d5c39c873d1ade100465296890f350fe65228a19172e54f40ac83f89433291c1e787330e8215ac3ab88db26b256ac27d85031432286cabd8aea948f54f40ac8a469e971cf46a24a4787ea27bc4f683cf2e3606aa522cf4b172e15cc222972307f31ccc1fa8d3d2452234499c83f51a7a291452383cf2e3206ac1fc969aae472914523927b035255bc39683c307f2) (ReplayFast.packedGroup 6 0x3cec7a8c59d27dd3cee592815d07aa0f7468887330b561d349d08769294a13642cb86f90dee1ac435c84a92e2202b41e88c8905da23b447792e3109e4bb4b6a806b026e2b0215fc0a10ae60afc1fc87af0b3a1ccc33c93a12e8e35aa79ac0fb267254fa15fc57301420afcb9c8d6b0b560ff43a693a10ed2529437586f70d621ae46748d5f1cfb038426c85971ea63d4425484af015a39f215fc0a107aa5e1c3a693a1294a1be437586b10d7233a46af80e10ed216ac1ea84d90b2e12a4b8880b307a201bc3408f3b057e3cd2bc3cd6b07d233a2bc2c7410ae62114424883911364ddc1b7922906b205fab6fc3c3081903ae27580e12dbd020647981f9010203ac22a8068a7a71d549e986e0af0717642f58736954f1744553578191e653da7cecf9d2166464c1aa8fa4aeff175c2f48736aefb18a4101516f8ba245ba89fc5df0bd21d4489f577b8bae177c32650818bbe10e42f2843b21015de600480d6aeef138c37b84dcaeeb02a46f45735ae6a3502bb9c351130d5dc61508ebe9bd3015c0794dc59bc637141aa8de8814330ac050576f82aa576c1cc8195012a00fc650576d87d2413abb5c0751c515da622a8022907b20f41f3836eaecf1d5c46880fb2672517c9f95765891a1952bb1c0a901e55d8602281acaebf14fc93d81af282a327abaec4550ac954e62b9932d2a715d6ea939759a50a59f2babc15d28a15d4e39087370ba21d42ba8c1fd03fe0194314574b91e24884b3e55b3ab6611daba2c5750a7605e4b49568189024b3422351bda386457c36d91bc899b0fcc1e78769077a5c442d584ccab4b106482955398ae605740c054f788a24ad2a5dc27921bd529e0e681d1056150ae1a790bc83f7074c1a481fa897b19f483a44b7896e160425e53b99ede0d4480e4f578f420fcc7ab9316a2e71e84a5d50dd885e109c1f987a481431ccc05048f188fe50aa266d6e9033d07b63b483bc814354f40f68679014215d42e087a111e253dc212841b22e6529c83983a125e213942ba95c90b4e056487b973b03565c1405b85d921ba5ba48c588f327721d741dd859706f612a4266924aa77319e42ce877111da23a443687e1113612e43aa849f0c6a18dca9c873d2a3e0fa45288573277154e66248aa101b60bfc08c50dd816e139433c859d235e1d743b888ed11d221b444d84b90eaa127c31a8637037654e452690dd05e60c2c5485539a4aa146462c54a783da45cc33c907311e20e4c0f685c1083615d4a7b92f10f4257240a881590d9614d487b92c5294e54e48c583b9077607442ca876b194a008c2e886030d821d44bab852708aa492c02f84e2aa730ee452681aaa94f5ba40a88393258a170420d857529ee0ee40d583bb01565d428b9c5a70d965d3cb3e860b294e1a24331859691e34bc427285a703da19e436588f1035602dc8b9967d087a5a043ae85972386529e30586650d1150663088297194a0efa9dccb4f2d4a2d4a918c69d0ae6560a478c1ed07a620163659418814354f40ac81ed0cf21b2c2ce93b9014223c41d0923107de201490981ab2a3a10b2402c6cb0a6a5d3cb9d970523f647ac86f8603241618d431b8804a4631b2c1e991a18d1e41d2478c15102960e4c1e791a107aa0fcca8f95131a8223c45cd51a1992248c4909868f25ee0a641a691a0a4635d3c96291eb233e0eec1a78ca50c22437a050d3b92a7a05640f686790d961e94210841b014248c43b483bd2e2206ac06b829d20e548c6a9e81ed0d961e942d593b908361084b748769077a5c440cf40a1aa7a07b436587a50b564ee420d842102a20564ba785332b9254e41d0874d246252dca538147014154e61c992c5296d48c633c86cb2461529ea5b971103a6008a9dcd0372a7a45ce0f686cb0cf245ca402c0370bfe110442c88050796076a8f4c6670d1145ceba79032a2df176c34450ed9c524276ad290169e7f1e8c193842e9e731a045a24d158ede482a0f6cf39080a06c40f6814b02b215d42e092f12cfa1e843d184e5087a3cfca7b8425083645bc84e81ab016e34545cf8a710e6645cc1c990eca2e72cc45ab83e905ee45ca68ac4e50e6605742b980b71a2945be20281b103da170479f857529ee3ce4b3e843d25e213943d187a1035602dc8b78b9f168a1ccc3af86812d0145be20281b103da4bc479c967d0aea3cfca7b85c10f421e8c20d81ab02b2169c0a5916f149a0ee464883bd06f20dec1c9875d0aca11c439993b8a2df10140d881ed25e23ce4b3e85751e7e53dc0d5815924aa111c2e991af0e665d4a876cb6507ce5ce4a53856f2d4a2dfa84ec3d324aa111c942860b2a713cfeba28f398a6a10140d881ed029605442ba85c125e257243d087a309ca3cfca7b8425083606ac05b91e923165ba4ba5895b173e29c4b66975907422cc4b8286110c062d5c1f482f701b642748b78f39041a0184876575987264b145b283bb07ce3294b9c86030ade2dfcbabc4510112125aba5c72d0ae6057468ad74b07263452ba5c15d2e9547a620281b103da15d479f94f7035643dc2e0841b084a1e8c3d092f102b21cb40a59527235e3294301975301ae293400983b919220ddc1c991e9012e1cf44558b312eab057497357538eba10140d881ed0aea53dc0d585c108361e8c3d0814b24aa032cba893b9168a0da459853b982ba4ee2ba8c3930cde32429dcc5730b3a))) (q (ReplayFast.packedGroup 6 0x1da405d91af073e294495e8f5329b54af60d8879d2f3a5e2495e949127af0384bd84a5187860f449eb949129b61ccc52854db9e762b4a528c76914a15246bc4947d9e762ada9ebc15d07ba0ba620692fd108e16142c782e8a75b15d429d52bdaf3a5e24567cf3b159d46be41a8769017605743a683fd27421e6c3ce91af077a4dcc95e8ac2a6e70f747a852bdadd24bac0d551af906a02ec39993a10f3a0f0c1e892bd15861da49d0879d14a31a3c2d38c8b281e29448d7868124be3a7c1348ffca57b05741ee840d10924ddcaca91b982964ef40d344938af611342888492906b5ae441a51af87921a04b718412a34310e495e514badaa0f2434096e29ac30c1c6474d1d86120f1420948eb86125b1a41ac0bb11d620d25c7c60b056527ce1e4970c906b55940a5873302ba56543f49313106a16741e387751ea20d943ae83d526e523ae05d83c307a223ac0ae96d31a2233ec64784ff017a1a0418396ce91d7057405d83c32da60f440ae978d156a54fc1ee8ac6838b21a4989947c8177071405d92550af623acbcc8ca71ac20e7c92a8b8f2f3215ec0ae914b0a2234749f687f7299214144f98ce69a3b14144f98d1ca2971414399867923725d3c8db4b8f9592167433c8733171e2ae26b0c15d15c234849f687f72759329e3b485a70b2e10ec222965d0af61d341fe979b0f365c441de866d0951281e28282ff119527de21e84b693e71ccc9eb48ebad7202ea318d4c919c511be3d391a08177329c4758769038a46bc2d38597093a55940a5914b02ba15cc503846f02fe27dc4f987e90f861674399867910d24c4c46e9755096612e43b8875b0e7e1cec05d87630c62536a503d56502962b643998635140e1d52653c8eb038a46bc3b4965d02ba15ccab2815902965e7c0bf87c311ba358465397ba9ac315cc0ae817f0fda495c3f3887101f61da42d385970aea572427f80750e665244a9c94470e721524234843d2cfa43dcbd08d611a42129c1fe93a111e65a2c3cd57a18f3a5e749d08d1caf3f2b84399879d27422b243a09754a35f1da47a9d6e903560344528d1af25e1281e7a988da91d707142b9978d11d616743998a51140e354c39e979f2ea9281e0ae857309fe01d40c187ed0f86495c3ef88dd0eae152439e84690962281c08a4a518e66057452895952f3f052cab2c1ad277b15d4ab9974494a305743f387e901f64c4c3b8858f0ebe06cc503c0db19dd23ae5729739104b0fa455c44bd867240420e2c57307a201bc503867d097a5ae422d83c302ba1674b65873311c623b447488eb2aa621c4971886d1136209439c85490e821cfc39d875b0c62294428280bd06165e840c1828d086a01c40e2956494a31da42bd925512322474564844507fa5e6c3cd8add0d2a4ef225ec4bd140e0f4403783c314a21ccc0ae914b0cfa15cc2ce96cb2aa623b4474873f0e764b8c436889b0eb618d43188ad913ee27cc0c180bd00e25592528c73300de19f43b485730b3a5b2caa988e311d21ce42a4874110e2226c3ad86351a324bc41fe84e50a321e6c6a58695277d12f650386cb0f4e0f4434784bd00dd281e1e8806f078615cc2d38a5124aa15ecb5c87692f322824570859d0d021ccc17684452aa623b42cb874110da1274690895d09da281ab5cc57b2d715c762ce932894a329442b983c307a201bcb8e97b502ba5edc3a0979f2f77353c68c97b98f3a4e82bdacae10b3a1a04399879d2aa64e843a08ac8ae3b1da41e8806f078615ccbc4859d0d021ccc176955311c61ce42a4874110e234841fe879b25e21a5427285192e3929461e8806f2f1a05742b98a512f6a1cf4bdbc7330ae61d5c469931305d95ed62b98d532f3f1ccc27f80752ace5e7a528cae50b3a1a043af873d0e662942b69c73d2da55ece1cf97b181f23d02bd7c23f0749501644d88610eb6501423357ad90921042bb3c5730e7a0f84bb357ab819e23ca9ebc67927ad5ea618996c7878e5b1abd3c69711a55b1eb6396caaf4b21cc43d93130ffa18bc2c781b2af4718d447257a18a0a02f433e84b8af3f1fa40c1579d8f3a53fa503d799140e3584bcdc74d0b4e5024226851111e6171425385970f12136abccc79d0b7911be23797932f2f10f4396967caf2b1e242cb53d78b3a05742b980dd2dae152452887570b1e4f5c46856d781ba127c2ce96d7098a163cb3f8872af2715cc03a863503064b943aa57918a324bc2bc7c265219946be2ba91af0ba643dc64f8536af1b1704bc5d2f10a461e9abc4c79d0d25497e92f819e901322540288808af0f336c6888ad0aee75dcc17e830919115dce68682ef19915d1eb71840caa7f16741e4868129ab103497e9375908e163c9ba40818102008aa61c0cb01a223ca9dec4eb277d4c1e3a5879a9ea74b8caca4b8f8e8215cc9148a5111a2163ca6142bf857e2e3c5b1816301422dc41ec8f509e770f640ae97851e7610325c7c2bf171d3cee3a0815d1e760d7c1a994d52b293cee3a0815d24525dccbaa4b8f971e05747a88e7d87ba0f6466d4b8f82ba15cc0508d1f0e821674399875711a2234c07d8839262633a41f1836f25ce4ef41a89306857f028415f8b710b3a1ccc1e396ab173616ac1fe874d27421da4a5287af0d621ae437586f716aa2e3c1ee8e7c9a230bec61642bf857e2c94050815d1e761ebc9d08f5107ba344279dc2bf02ba) (q (ReplayFast.packedGroup 6 0xe349658390a65313b424f859d0e7a1d7c994854108d61a9467453298e665ce499483d507860eea9ebc9290142353427f856f057e1ccca378c5127ae347c3a0875711a6559c2bc8155194201bcab9949187a206b2a37c4ff0ade01dc31d875b11b2576c92b9590a7af066c15f51198f521bdc79cc74d07fa52920cdc57902aa3284966819a925302849eb8adf057e524479c892928de2b42494c57f26ae576c30787370e4a24b449490f72632329422285ab02d653dca0491190b2e008c05983fd078152469eb8ae9057e524454d863b15d215bc2bc815526ae328439695730eb6234c98981ad07860f443b98681155d52469eb8ae90ade028456f82bf0af205549ab8ca10e5a55cc966819b15a21d041ec875711ba213cb6f81ac833705ac1cb819aa8fb576c21b95e4a8df0f649f7c1631ea14f5e41982bea4b70f44af7524382d602541cb9242a47b16741e495309e730afc79c883309262c1279cc0a1057e280c50295e515bd329e06d80dd16a52e4624f80dd15850afe050825d057d2e3e15982b10cea4f7a536d22f2881281e9428b8f088d24160dc946f1585209e31b87548feb496c3ab454f87c2281a12ec733017609742a78905104e169c5c887690b2e1fd491e8f39194e4e9c1ea924d2d8e29b29d3c7692e220ef4338c67109513ce61e183d1034a1a3c9d386791e714e9e3b98e9f11de02f44278b4526d70c4c209523d8b4e1da42cb857b0a7643dc25491afa43e069a5c8c9050a9e097405d84932f522e7a5b2c4ed2479252617d8118920b09741e380bb04ba16743fa97990a9e209c28e925503625aac5ca914b01ba13b45a483d101f23d1a413c7330fea14442e1857b2b92111412e854f0176209c3d3857b120a252433c895b2f3629b67a8816316c9252648283c72e8d24161ee83d9120a5ea45b249058af62524bcd4827817609742ce854f2f3a0f1cb558b5b07ba4ccc413840c8a9f1fd492a825d01762414536873324aa153c5388679078e1dcc471887101d6298a2a7d2552f32153a482c7f5088a02ec92a8905120215ec2ce825d0a22170c5c887a72f3629941ec816327dd2e4692a979d0a9d2b3e17d8163185923ae1f094348feb1fd407f859d04ba02ec0d888eb159e2decbd480dd16fe1ccc1e396ab17061e749d097b2959f02ec8d78acf0e664c0c5c851af8e6602ec8d7868126d61e7405d83c726062d041e893a126e70e7c81453038ade1674981536b8ade1674b518b952607037452888752f4a48de44d9464a35f1ccc27f856f0b3a0f1cba3955307ba15342a496d716a523ae3fa825d017623acbd48b7f2f3a124c5c148eb84ba1fd44758acf8e660c4c27f86790c6a1b9c462889b0ade1d6a475c56f0b3a02ec4758681100a2d141e883c72d4640a45cf839f07fa2d5c1ee903a91d723ac39983c72e8e0f745ab48eb8e6623aa172c2fb05c923aebce859d11d60f1cba38a0787ba2d6a475c3e12a3d1fd63fa8a0704ba02ec56792f12dd2503c347974b274e23ac59e4f538c6a41a2567d7a314d11fd6503859d04ba02ec5388b7f0ade1fd497884e50a322e4422587332dd22d141e4868105da554c47187390e8221c45b293bf07fa1a54a524a07940e02ec0d887f52f121e7453693a1073e4f5c5314a07af3a1fd612e80bb2f1a153e53a849387c25ada12ec0bb0a9e2dcc33c825d14ce124c5b780dd140e2d32249c0bb04ba299c2a78b73159e11142bd86790a0a16744a6894f0b4e14442e187a72f362d743b48597169a127406d82ff29921fd43fc88690fbe12cc08d843d00d6124a6e0c0d926052b3e05d825d14ce153c5b98b6b0c6a15bc33c85050b3a1ccc5a680db05fe1b9c46088c3118a03ec989889b0ee21d4c2c7854d0365153ea0f854e958713b4262454f84ba153a528c4ff093e52a22a7c0bb14ce2dac27f856f0b4a06c45a680db14a22ddc3ce979d27422dbc07c8b5d093e112c6e0874102c6153a528c0bb16d613fc39e875f07d24dac5b788058a2e4bc212ec0bb169a02ec92a8b6b04ba2dcc27e86350cf25ba403782f30dce230443880eb2f222dba12ed7892f1902ee05d88052f52097241ac68f067219e4808425d8176201441a825d2f3229440ae8d110e665b4466e4a5182ba3444bcc8a5107a2329a402c0bb106a0974561839f15862014bcc92550ed20574a3e83dd05fa1044422884901f621c49bb81b901d6565406c814b1ea60f440d691af246e2b3a7a9c6790d1e3cee19c915a9587201456192552d8e0c2465383d115452b0e1fe88052f3249540ae83dd05fa104442493772b2a052c5618cd987a206a2561c68f0cf20ce48b84805af3249540ae8f5107ba2b0a12ec835017605744028d1104ba0e7cbd4815d1a22336479d8cdc99b3057468880ff03621e74bce80f91e82037479d8cd884bb5ea412e4dd78786104c42588c71bad09769d0879d0ed21d341fe879b0b4e3d4cb2e83bd0cda275c528956504ba165c0ac88f32d153d4e9d0879d07a22946399914b1915201605d815d14a23d4c1cf88052dd24dcca3e52bda2aa0a4489051af877a0a448ab4f5394a220d43b480bb02ba46bc7a99373292146be1fe83d1235e4af4a4854db86f21592a48d7a315754af639986cb0ed20ff43a6879b2742169c97885970cd2497c28c968b07821b0c1bc8aa7206d46be365868f07ba19e48274a51906a) (ReplayFast.packedGroup 6 0x52da1b4c57311ce366cb9c83e919fd076615f80811d56355a040c2bf27de02041b48733079e5ba40d5868f016e07145c48b3f079619ec8f584cd0f4907162cd856b0362076433c85010b6607144464369add21ccc0d886cb11ce07645c68b3f0e7a1d7c1e588e081034fbc15f92d516da052c399894f129a166c2b5940f02a25ba403782ed11da23a49ac889b0b664ff427284fb09d22d745b58b6f089a598c040836916514b56399894f0b3615ac92d806f16da0bb447688e926b2226c2d984e509f613a45b58b6f27fa4b545ae53ef8ad64fbca73d59929354fbe2cd9563111e226c44693130ad60afc39994e729361d5c0a587390e7a496c9f7806f05da346c6ae85ab07fa4e84a5281a70b2e1ebc35886b9019612a2a8bc6752cde09dc141910ca6530f2c99452cf80c64b3aa88c70b0f5d53deb9787a5085553ce8d096faa9df1c14347549b8b365bd2a4accbb0d1e365c33d970aa8f71674a3d546faa465102a32c3d902c630caa2cc04301560a5cb2c8260a83349f4341411b85f6046a9f7c75d29e522fe0a59510861f22fcb6c830f15394f5e340867919314e3e34a8f38a6af487c25453298cf61dca981c06101e5493625997970ee106d63fd81b4a46f139ca4a4ac3a49a298c17e8a70910b222c4428c30925315ac4e642bf95860afc1e382e912520f7468251b9a37235d431d8c66a37318dc31a8c56a35f08dc0f04cd7888a5e04b6648858b0a500215fcac3057e1ccc1e382e907aa0f741ec8884939b166ca0049cb8b3646ba442c40519ae1d349d094a50f5e27344e58cff0d2a1ae42b5859b184e33f4a00858b0ec61d84445888d111e225c43893131136213cb4787730eaa1d5c20985f10e7e22142e788a5115a1b2c2f8863f06021a0a8d7c56b2a2d44669d091190f5d452e11f86549ea34e3c46e42bfa5e23d44ae68bbd2dfa576c0aa84450c1e120415f4bbd8aea2ef27a8c5c10f3a15d417483dd07aa0f1c3998ac31ea2452c8d796a516a215cc9e6814b2d2614ec3078aa721ee1cdc39086c3294946be39983c722960ba41ee8b510ae646e49e6514b8fd24ddc3e19313109223743b984130db61d527a8c5c10f3a0ba41ee8ac31a010ba61e38733081a212444d82e91cfb1514a324df38d2a0c24b304365867e20dc1b24dd78d0202f4a4d923c9a0f16743bb858b09652b0e68383c70b3a1cccb55840515860f7405085af0ad650043d4888d20924c4c17683d1191d34de80b8e29042a3f4a683c7330b3a10142d58769014216bc2b594011586222c446888f07aa0f74438931311360bb43ab87390a9251c4a5287af0d2a1ae4a2c8c8707a24e9a5b2c313156d2b0e1e387331ea210344248545246d274631a856f113650142a4939890f321e442649298e7a0f84464c75f186d21be1e385b58ad653aa253c6b91e71124e2be8bbd0afa0554aed85bf0a76183cb408437088a0afe2be81970b4e124a0b0cdf3283502860b082bf0afa2ef405082bf02c215f42df85a7012a1114aed81550a765af4ae684430927329439b85eb235e16d2050c493057e02841ce84a72bb632840aa803f0329129e0508493073a0afc0b0857d0b7e576c0aa84810329124e0b082bf0afa05acb7682bf02c215f42df816b2d790dce2b79738835b15f42df851d17790586399816083370bec67a416182c224a475582bf03361d041ec81ad07a24f5a0d6c1ad0ade1d5c46e884f2dbe4f5a0d6d14b1961066e0cd892915863aaa0cdc49307fa0afc3a681611d5624a40d6837305f6066c62143738336316c621856f26ad06b624994a50d2a05844948eab057e0c34a7b83dd28de4f5c6eb8cf5260650620b0c2bf2dfe124c3b481612a3e0afc2bf85ab12523aac07f8e7d11922b0c0b18d111886025422295db02aa165c21e8373060e0c4c6448d0d07a2192ca7781ad1a0e02dc2ce80dd16ca06e43fe886e86e7058c68889d313a210443fa88450a8203ec41c890503720dcc1b78d0701b207ac19f844d094e5b0c616d6c500452b0e07f88c91cfa336cbc382fb265123262a687412f0d05864948eab061a547c15f857f092603fc0bb81b127de036c1ee8c2d02c210442a2854b0a9a058c69e884510925cac438889b15861d6469b862d0d722324253851329de37a491a53ef9d56547c73e93ef19b54d5e1ee93571859547e249874d057e05ac2bf85ab0ed20ff4a5295db02aa49eca0485970cd2110c25480b30e6e1c941e054f7861a1044a8f88490a8a1504a7b551f861a10443fa88490a9a1524a7bc89b1a2224143aa863728314e9e9d38596a953213c1e38412a8df13b428294199a1a1ae468353d7abb632840aa9760a6af15343fa53298a8a1fd2249c73301421ea44948eab09260f1c8a58ccd0e9f0f44824449389263aaa227c74f089d241606e849f12094b2e14b8a4ca4870bec1868c429d5702849eb8a05140624a415f92430ed216ac2bf95db02aa4d5c222860f21ee1cdc98c87252d8a3aac1e881ad019e4684011816925693aae07f806f25125174348925f017a1a047558e8506aa3ac2921c0a12486347c39981630e820afc9eb857f0b3a35ac3d483e7271a547c47a88f70d024c4c41d806f25ea0dbc0aa935707a20cfc1a8834f035a50647c65243814224a49eb82bf0afe05acaed815526ae183c9218ca50e6e1c9439094091abe4ca46b585ab07fa))))) (q (q (q (ReplayFast.packedGroup 6 0x578ac01c287051209f476757cdb0065f34754828b2bc55f3614097ccb007428c758827f218d60068028217206111663148458afbf166428185b6a9bf0f7ca6f534f87ae4d3aa47c503291e5322b4ec3f1079e54f40d5946182b25a6aa18c74d0f35203e26484c70a9251823c9c0ed2d391e1e2b081bc836713dca18888b2fbe06ca1b6c1b9036e152c2a6858d0b1e132c9d4878684b31da43c940c78096402c0218e8f008e3d9c1ac8351200a4054803861106da3fb4052880f03c6098c15690110cba031c40b8258a80b0df4a02480f80863a3c0238f67200a0d448038359202a18441b68fed014a012c805803d1c2a009411c9801201e214c3d9c4610bea11021b6c0471ece05040e5804b2016010c747803d1c2a009414a81e3040e08e4111900f1fae11842fa80510172600c1b683a9201102e6218880b101e21543d987cb087e02e403e5803840e08e4a13900eb003012c8058431007a38540238f67004a072c0a090050f62088c0288fd6818f12c406357ff804e17c425897fd88c210fa129c0a704a55fee14c8676a80b088c0fe532d83220e7a993c5dd04093e9607f974b1a9a142c6b34c879f4a3ea41ae8f8490cb4e14b4b446f990a11bc551873d0ae61674978857509ca147428b8c83190e01d4432843d0a7259f40a5872d265a05ea432c44b00ea4c9c23480b710ca1f0c9f881a688df1dec237898500dd217e645885f2fd6323a42fcc8b190a167433c868f25e217042ba84e50a32147c3d08c87190601bc040844b093e15bc31a8bb910be10f4a02967d118a23a439686e70ee6101c1ff904e88df1014a0e8c85191619e423757f9880a32145518c8b0d1e0ce433c831320214eae18993ab29d95fde20297f71772059cbfc96b719195fe61ea81beafef01bc15f8c8cafeb0f1cbf9c3e108195fc633392c8a9cf15acbf897f329ce2cdabf9cc2b2fe30afc03757ef8f4210aabf6cc852fda31fc399874100de0afc5dc86cb1c7e32242e094030f4d5fb603782bf151e2ee24cdcc8d0b5e266c4cb8c8501424d245dc57eba5e21464bf4cc852b1e321abf3c5af191a0284642454787c24ce407d8546adc706e40db85452dc550c643880fb286106ce2db85b90b0206cabf2c59b0b6d5f8e00b801d01e51cae3a4872aad7f047cb5f56ad8afe5ab2aaec56d2ab9519e2b99466818f00c4063559789e6565aabfc16d2afd4f262b793c8a933168ca4c532789ce4c9ab77c3e92ddd342e06e8d0aaf9f037406d8d08addf03ecb7797ceafc302bc98141b38a8a06cab77c0db2ddd5f7e2c285b6836703740d984c6afbb038456257db87b20f7466f57d9878e103a913d2272f95151e0db81b90b1e151abebc5092bd15f569bd85b8a9c34bf4206858f29c2211a3c2c0fb26721e0c3c2858f2ced548e1f08845109a237c99c93592a46151abe9c75f078e4c8abe8c2b725520ac2bdfc3cb2f7d5f3e99c80fb07d2151ca6357cd85063ababe5c88b0b6d4d1ea6493470b6d5f26303921a82fb4de40be41fb869607eabe3c75f0eed317e54f807518bd4f469e895ecaf8b15b4a7553d191f603849e857c387d21a749c0878311f65f069ac93052ac616149f94c318ada05741f3874529ae4e042c28c30af7f19ec3bb57bd8ada526abddc3e92bd9267e43880fb01ba06e40db854b133d5ede0ae81b8af6b532468b57b38ada2732bd8c2fb15a53cd69a085b8910b4e040ae856b0e7a3cd4442494981b62522965c04325955ea62b593ccaf4b1da42d5925f07795e8e1f49434af430f64208579f8d0212e2bc6c3dd05d15e1e139911aaf0314342dc576189ee352aba5d74b15b214346a746258c4a1b0a370c6350dc15d2e284850715c15d1e2cd92f4ae5f1ae43d7572b82ba5652b68c313060e3262a14c307061a06ea915c87101f6163c2c5922a88530c9c21453ff8a1201d4a1442e785fe036c1f4869d05cd22fe2b586352da2141c44788bf27fd5c368ef876f240950c606e9430ae172994755c56b139a3aac4475431a862152c26456fb82965aeab7ac5a908a65bb624d8596adc716142d954cf8a36533a321c64309295b7e1a48148a72705a49c947598c761d62654c69b19524efa612d3ed18491e5e3cb8794adb309c47f956d79fa608247f556d381422cfab68c5070b715b3e3849048a46748cc9e685852de55b1e4218810ad8702846325355a6aa2132b55c04724e5227e44f88b8ad1738a47e9820b1fd551be2b5946eacc3058c1ec81b8a8df2114426933926b251bab2cc0a116f157be1cf9038ab231cb49d655618dae40baaa7c20f2c4d54c61979560aa3f2c9c0708b2ca92b419c3c8904aa7df074c0e883b8a5ab011cb9d525987ba4d3a755c7332a9d239e2be85230b7d1d4e22584e708d102060408753057e4bc42ba84e50a3e148c28c88e71ab22db46a48d550c6a15bc225815524b1239e04085af01411d6e30586090a6d06ce43d87fd03651d4e04088e70a32147c27282bf0ea63aac96a85750ae6057412e8d491aaa18d42259259029605fc3e1873311ba1d6a12ec17704b94b560508d589d57020429188e7a5e202023a9c5af010113366a983e919c50da627480e12a890d963a683fd269a52920ecc89b0ea5020641982bf01023aac5c38081057e3aac0ec83cf0e6654f4b74814b19760f2c1b48d97292a1a3c33d83d523d61dcc3d288e906ca) (q (ReplayFast.packedGroup 6 0x5ff62fa97fcb0d71da41ff83bc84af186432f82d504ad44ee1f0815d1209392689d84611c91433e23090cea60f07fcb1d9306aaeb3fb4803826d1f79496634e957524b161a63008688ad230c4ca76850d2d21619e8f6913905aa441ac32d21730c71ca42cb49a582d226929f5d3eb28014fe631b93f8b0c31ccca33585f8c2e617632e881ab0b7074c0e883c0b0b30bb405e93dd2f3d065632a823f04820652c2bcae31ada0bfc67657f98bb217ac39b96fcaf630afc53e56bd85fa0c4c5624c539a260bec5834b65af622d92187cd5917ea0c2e0508d6c860b2c1c15f8a8886070c3c037830318a60c2c54a430386060c145704165aff216aca11857d2bb657240aa96fd2ae6561cc1185eb0e460594b5e57f982aa069abfbca7f01422b6a058c0b101ed5fb674781011c295c9eba888aaaa5b16744ae552b8b561e2490f9393990a165a254c5e709514d5e2309278945716ac5155083a6ae165a334c6691f79322613b90828cd33fb41378e8e82cb05940d346258aca19a4312416582ca4e4a642c669099e12a2551c70f0671266e34e86a51989217e644846f93362cdc42f85c10f3a323c2378c8c90bf323442f8c8b190a19e434797f920ea01bc3d08aa3191d266e646952b1916266cbf6552b8afa321498b87a30f3a01bcbfb8c8e88e718742398654a41f483ca96952b221d483e84d90c704d6422268ac0730301321e68a920e919b321c4669726a1530d74854585586a6465a8c9d0b306ae464ac29c23525056146359949eb0970634c2552c1805658849609214b09f0ec492f584d853e3afac25c03b047a0494ba455f58bfa0a24afa584985921aaa224c6a501be11243bf44c98d361324a3a58478d3613e43af8779118261164389339277e15243bf58438a0216daa35c75f28d550f62b5943cb07f4d54207583b8b365d162b6934328015ab61eb840cad0f0f6417455758f0a2112a91c3db2e7152e62b9939ea8bf019c10054238afa16fa9b7d3132e8d235e422952311ae4ce4970c54328bd4b7e1fd93e6a5af47ac866827122713cd62b68f350819466e1f0878526dd432e3fd9422a15f4c4cbe3501ba59a0c727d5d2cd2e893de621894b8915f5a1c814481b903622ba7b8d4150a7e3c2629d8577193d38263c886c49b93188495146538956117c21f40c79f56031c9708e091e12372431081ff04020ddc7df901b06c2107c81283a50c065ab43294dc99e123f6485792e11f72372486586550c06051c32785770c3d3da61bb81fe9e133da47b183772c9d38267d5919b018e4b84aba8f611ec6382496b8f769c134b447848dc30c4260e42fe820100b63824015983b25be3dcc7b8845f021212ac21f927710fa60f47bc86f50c9e180c1ab8f7ab07b1b3cc1e55759f56031c9709575306e1884301864f0e1660fac20cf0b1f8a0b5c7dd583f86aa3f4ac1ec4c10a1d60ee38684770ca94b6696c9000b073155c1c192b2b06f0d541ac8fd0aaeb031c7d592e106aa3ee2970c607254e078c021829f035d031e7d58fd725c2593c1bb90030c0e031c95352b3a566080c0328564a5c33d9c7de8fd71f564b841bb835520054b867b3862104060e84b5686530c060d8480a519b9f5618748cd838503fd466e7d58f631fae42bc30e864f0c0e180c7dc90cb86c23fa2857c70b1fd542ae38092e09f5708fc1178fd69f43042c2608abe9f3f3e7c80995751e413e7e7cf82cf05c23f5a7cfcf1105923c327c5cd4d09e6357a7c3d00704123f727c1cf8323363e7c1ae834f1f413e0e7c18f8721960d648554f8786a20d7c8574f839f063e1c1a98f8a9f3f466c7cf83571f55466e1b0835b06aa466ac1ac1051d1d573e009800b012d56feadf95cf051609d475358338d9e58d2244c4890ca960c605392d30faf038c3eb881eb05f2044410825783e6001412b582da092414c20a9016b05703840b181b8b05315ec2e253a38ae24e8ab5ac7a30b895a0602b956c833b059c0ce812703794e0eb7e95db0c1e05542bc81952d024bc2986c3e12dde0bec9c14c2d82d605542bc930d27ce06f41ba81a7032e055c02b8c2c907b1d1441e519d89d65ad2858cf7d06aa409a7d1d19d1f463e341a890b09f470d6c1a78fa2a33b43347d683552339609e735846123ad609600e800f01ad608e3078c9eb0431294271581f802a006c07b581d8daa1b6c90857d180165f42654c4eb19515f4605797d0b0372ecc33c8bacb0331ccc3a089cab02f1ccc4e55815afbe5716ae28118b00360047e041f1a51a07c2c09c01f003a004ca0656eba5520adc93941578af2055cb7553a9a0261e4480b44c9a7521322bf5c04f004e040403e57e98be2185c23186d90c7d5f9e2fa8895087e215440557cd8bfe578e42a8440a8573f0c1328ff2a7c3015c04c800b01ed2d965b28cdca357578cbe64c8387fe31fe3b485ab274d11b62a2854b08d92a8e365877b0b821e9c4cd8b3715465f9c5dc4aa38b821b2c3bd97eb0f4e2a8c8d58c7f190546ae97885112fd131fe9f083f518fd30b608f80a9185a025a8cbd197285646aac08c5ad29a5603e2b585b8901f21c499c880eb01b0f843af8783245e4fcac05c1ab290e06f2c04c4db09be11540795807a4d6004c1005805807a079ac01c053058e07ca85cd0992172084483e4f859f0a0d6485e55e3b006578c13c827b1de9578ec018ed5050a) (ReplayFast.packedGroup 6 0x49d47f648599fe2582c7fb8fef027e3eec33a826330fe3f5411b82311c2630b442c987314713f567ff85fb08b649cc0f1800d008e00f42ea86071eca384c7fd844110a64a747ea55bd84c656f4a0a4441806a1102b05c13f1f764abe13192409fdf04fc7dd92af2f0a4abc09f8fbb04c63fbcc298ffa9fdf04fc7dd82632d56582c709813f1f76098c9388ff71eca56f474697ff10a64a74939800d116a078c7ff85d51fe23f561ac8fef069a0dac1bb8fd503eb014430b821303e94abe09f8fbb0cea098c6168a39008649cc33a8c2d14723fb41408ff3034a04fc7dd960b1c263d9442c92851fed2166131813f1f7619d46168a3900863fb4a928fff0bf24abc42c88a92f9a3fc2c43c607297d5f36103822304723f547fd861708c21b6c31f52af8052098c09f8fbb0cea30b451c80432a4a3ffc2fc844108c24abc7fd560b827e3eeca5582371fe152ae131803d24e5502e1318ebe827f19d413196d904fa09c41448fed1d1a04fc709812b31224b6620f8dcb847a0cca3f2c0590316025a1d7c20d0c2e014cb05413fb12209f41388fed0cea5b6420f8263027e08fc96c413f8cea09f41388fed2db2107c09f82891d1a0ebc36590010f5e0694b4943af8cea621c0ea813f3112118410c806b04e20a24746827d1fda17f41d7812f1ff212542558d75065e315a1d7c1d53112118410c802b2db2098cc4082271faa185cbe6863e827f09c41448e8d04fa3fb42fe86752db2098c1d7813f02ee3fc420f87e51ffe183cbd798871b960e7c1d2836b044e3f5430b8051284e2044444863f210b116c64f4dcb8c1e01146e586d91ff204bca5547e584e219d4b6c82891d1a06941b09084875f0694c4a413f84e20a2474686752db261cc13882891d1a0114015827d1fda372c33a96d904c60d541b098911fde3ffc1d7813f243e013c787814d8242035a09fc3af028e074c022843700d6487cc1180d708b6048403f87c70fca053409f92c5281646841bb8068b12b08641058ffb018e3fc2c44d8891f8d624e7e0989184e23fc2c3fc263116a1844a5f9891185a08c4c3f5891947208c4749588f90aa222421f867d0c7d5056a0a8e951d1a09d474f588d9f763f3413a8fc2b117169c2d587acb11341641388ff6a10b42147b258879ff609c483456d9b10e0a1cb6c58879ffa09b482157cdaf9a2292c42c23d031a0e92c39c1a51ec9079601e81e4a9df4f841319873310a09dc1378fcd29de3f4ac42d87327c2098c7dd82891ffa53bc8005883b1063eec1428ff2b10709cc1378fc2b103107c199587fa06609dc7f85873816e098cc399527034d61d6834846120b161ce9f0970304c661ccc3a587d9ff609cc8205875808e486c3069273046240cac39c04704c609dc939978584623fc2a0ad4151ffa09cc8215415851609dc7f953e184c64f84a0a942b2d36183490d97030c1a5b4687b8690ad375a6c74682651d115a6e13d82691f7555d61348ff2a8f33a541338e8ca85750549f08fed1d1e09bc7de82630c1a1a442f187371d1e09bc7de82630c1a486cb815415a7c2098ca3c96572d3650aca0a92970d2150aeaba826728555ae622d8098a82b0694a0a569ba8f2595c13193e11fda3eec13c8ff3034a3d9494b86910c120d847ff5479aa424f861318c2d14724f84a3c8ddb1ffa099c13290431f9a06940218f7728ba549483983af06b2408aa3cc263050209f41358fbb1b963fcc02181a528ba54941d78fef1eca0d647ff53e184c630b451c8fed2022373c13882751f7a401c021945d034a3d9c02183af2a4a400c1ac9014985b30b414182771fd930b67fe8269202128e67478e9f04d63a32236c46d274528de0af97848a5f1d0439783430a5d06662028a39146e0afc60793e1171a15e40aa81671946065c04a8c2d03314f860bb8405057e303ca3c96b925e217046bc87a70a46145c3878af900ea1ccca238d3502e606f468293e105f63852a3cc177080a1ea481c9479073d5716928940aa8f3368415f8a8f181d51be3d393168f0b0f843c253c58ffa23f43fc887701ba4f1235ec5ff08821af40ed544d8aee027a9f8c06101ed4f5ea2680990072069a857d009084640ea6a2c07509e604526a1d3f70ac934f6b7787db299534e605e8681096d1fc635287f092bb127c4ae4d3185f6103a690c2fb28de104208bc7df022d3376438923699330bac2134be789e650ea5b2d3f128f12b4e06d81b787d206da4f7c2f5081127b6ae285b6898f61cc26387af1a862b4c6908d3d30fa225c42796d519320f4443cc3c72091131e5f38d4330e634844f689ef098e0f4466c81ab00825a6c1ea83ff1a8a2d94bec8845267261d2263cbe70b5a350c56998731a423264b6883c919ba35143b4939b07fe155c2b181c1294a16fc2cb80d90d2a134c272849d1a72104c43c84c699bb350c56998731a4234c41ef8cdc9a631d7c64c83c92da2103c4239313247a34c25f3d87317ce34826a1d8731a4242bc5f3cd4317cd42be69898731a4227bc4f696e91932337417783c90b3a4f5ca0780e907aa0ffc2058d45215e211a6a1c2bf1a855eb69bb97acb0fb5f7c698587babfe61e60b287a68fc31f8442658778a8a2732c3ad4351a8561ce698987530e62f9ac3ac9ed13de5a72c39d8730b5e10141fc8d42b0e702846a1587189a61b12c37c611251e0ee2c36d6a91431))) (q (ReplayFast.packedGroup 6 0x127c224885e936326c44dd89bd2d3926c6aa089b1138226fcb4e49b1a54a26bc4d8969ca54b1cf43af86790b3a51d4ac688f5016e4c4cad752758af649d45e0941f262e5a945e48bc70f422f0cac78bcaa4eb15ec93a9255283e4c5cb5285bf197e2aac65e87a11972139466080dd28ea4f1447c8877286d49d62bd85af24aa507c98b80a12d4a1e846698ab3199e331c3af80dd308e50e41758311193606ec934c393272d48ee28b96b49107220c5df5239934e26a491c969d177d48e665a85af110702846564589ab2e220c2c494aea27715c49c550f9889644ea874c4012bb918ce06e84f30896057431993a29d432f1c5e48635177d09160e781cd04891166952845889a3406426890289d330fbc2154dcb8b32523a42cc02d2ff91f6687c821721d11f5e1f1982a8e7743ac79b82d3221d1a367dc82171fc513be10a8fb884b715b40af93c683c306acc0580410351053625795f6827f04fc27793e4827f32c42748cac81c74de4a8c40c78cc21bbc346407fb01203e201ac07f006a624a053c0a705b613043eb825a806b01fc01a92af205901fe01a885904ee09ac13a813f0cea098c03f988d207a401c118927080ff01fc0638e99247249c2063d4bf03c2184c91d407f818e17c47de8e891f8e107c022814d01c63f2406b81a5015a02a4785807f2856081c1138fb90c2e0b4c44a881111121cec22d863f0d961b347e98fcf2a561e9a39dc179275a0c7429585250aa61bec27140e3829a038c96c8e0e832b15941c2977c81c71b640a6841f0be2118c0718f0b032a1cec7dc88cf1f9e1f6419c48cf8c2a18fc451929d05aa225239dc2270e75065610382130e763ee2071c06b01b2029c027810901c505362f880ff025604840978e0f1e163f24053804f0db2038e0a68fcf05b61304916819501c505367078f0b08c605347dc8227083e0cd43ecc6f91fa5053630b82130c7e581c93440c7829a233c7448fcb018e3f1a1a2c6cf0c32130407186ab032b210c3ec40c79f7a107c11f865d018e0d1419e40c79f7a107c11f8ea11f9201ac07f81211e16029c02781950d961bd47e782db0982038c3ec88430d5618640d280c6832b372c11f841f034a065424193c09b97107cbd748cfab7a402c4678e8e806b216413b826b027e098c93a80351b964ea4ade8e8f310e403aadec23130a6078474e53a99f7a3f2c20f823f068a0cd2750c70d025e0cf26e5d893006a40c442c82770cea098c3d8985314711ec61319886868b1c2c7e9414d868a3ef47448e0f083e08f4b2d4035a4ea216413b826b027e098c01a846108ba053403fc07f068b0d140f09273007a37da1a2c231046e385203fcfbd1d12383c20f807f1b95053609f8859029a00d493a845d08c209dc7448fc904c609ac7de807f2c163f4a19bc70f0f5d053601a846124ea21641359005309a386203fc12b025e387a01ad27510b209dc135813f029a00d47de81e11d1d00d60a6927510b200d413b826300fe0784939984d03c600246fb85d104023a2c16cc2132b7901fe12782770cba09ac0e4826303c20b6474b841506660cd419b8e8b0c2e0b4c73c81251bee00b4109807e866f0b6474b83371cf20b6c75086270df6594c1004337ac720df474942d985a20b6416b8e8b1d42581473c4035829a49d442c8277027e098c74483451f721cec785803505b661047e7963b06fa624a01ac62d066e08043138034866f10f4004801300b6035c0978fc9092a12ac6784035806a1cec7858fcf0f6212ac7e4812f27520cdaa15c41f067a4ea63878fd28f6317ec21f86150d9a197442988990d5248b47e9877b0982108c3d3870f1f911cee054812126060ccc1fa9638868b216413b865d04d6072409f8617068a1cec7078213275256f4934824f05a201fa39dc13f10b209dc744814d24ea098c09598811f810d1609f885904ee3a2493a8035806a5f320a6d27510b209dc09f814d005a00d4bf3834504d608cc39d434584d650ac70a414d90b209ac09f814d0c2e5e140a686172c1204fc0a686172bc5053642c826b027e0d143d89785068a1ec442c827704c65ffc1108e8b1e1a010c0a657ff827e0d143d895e39f72089cc494345840e4ea493a85fb10b209ac09f9269068a578abf3ce892f9b06947b055e3840e17ec131863f0cfa1b6421f885b0f9a578cbc2cfbd1fae088c80255e3840e578c027807d01fe58247e98fc92c17108c5515609846208847ed55e3abc638441108e0eabc708a41198fb8a75317ec405988f10211ec610393a92b7a216413b826b027e098c39d87b128573ef411b9004a753081c93a85fb10b209dc32e826b039204fc131824f05a60b54168807f0e764ea431f88a510aa10fc25587b128563a3c096900ca7531b2c36c8f7904663a247e28fc91fa604ac20a8aa29ef33c448099009201a4ea4c3847b184663a2478580390256521a39dce0f1c2a08c470c407f8bf601fc1a2d5e3114901fe02885fb0862190431f97e90cfa5ff47bc885310b61cec94e87b10f9a588403f807d02be0d1408c836f10761f7293ac85904d609d409f867504c66234a0a9007008649d41038233046a088470d90411fba56f41698f17029b02a40a655bd8c2e118401685fb2fce225433e9608a4eb19d409f95bd31193fbe0218fd584c649ca42cc13f0cea098c7dd8ff110b250547f980430502) (q (ReplayFast.packedGroup 6 0x1ccc0e24925a856154451780208f7713cc61745e98aa200842f487bb014227f22f4c0210b5e15442f285d70bd21ebc3dd8a0901021a244fe852928211eee2a882bf004117a601085af0aa206c44a9801f0bbe006404080f5124a295c7928f1b0f521bdc3878f39040a3e7c15f89c68aa315444bd913f12aa008492d8953284225644f5815f0e8215cc2d084370bd2175c39b949b073e1ccc50b939f1bda1eeaa10ca8f0aa144fe2a88a8f26f615449cd85510b5a15d489f525ba4b615440b385ad151e15e489f525ba8061542278c87511ee13c24aac55112f625527aec74102be22024bdd37b270d249627b84e9124925562a885af28aa1ea421b95db151e57ba29ed2290a7a54622a8d42b12a600844bd859b0ad6556c2d98975111621c421d95c90aa215dc2cb89730ed2255491b4a5b8732523252bc0dd01c2244a1b3c4f906cd283601a901093e315b49a793412b5126f640797ca92ef038434f8f5c92ab260c352896c8ab70bec0dbc3d7082106ce34d87450efd03f607081b681d71c148334021ab9a28d44a981b32856292c0108a2312a613a42cc895f0ada127c0d9895511162234447889710e221a49bb884f0ab628340758a8f13e22774a8c83d7029610341e1925b01fa06ba2adc9530ada2554445887109d2156c07540fd92ee26f2075c9810366254c00f801913ba03f407080eb1e36148452b455b87e2156c0e089dd01b2508434a86a526c2296a010d42b149628d400885d72dd24a244de84e90b32257c2b6849f12aa222c446888f10e221a49bb92370d2a00841e781ab12ef02dcbcf40218bd2257c2b68021141a0f144bb89f1069a0e7ca8c8f35a0320d547e04977941a3ce45478a5b13020f8479a41b3836625dc3b48a5b1276254c2f2801f0bbe00644ee80f70d92037caa141b39276254ca3a801f003203dc0d954218b36508444588712a8906ce0d98981127657344af8a4b12a613dc2cd9421111621c4ac786952a8b551451a558f83823c844ee83ff0d4a296a0d9c953149624ec0d9958f2b2716ac3b494d2ab1f296c35289dcab1b4d64ad4555b89d225d2889d131222609e4845554186261042a4dc5770a6d523e4bd8a2f814228ba34bc697111951d606f89dca87f09a47525437a27245b413591ea8fc31f8420853f5887215e4515537b8aae572285ec5772b9142a6b4995272cf930d62008c349f531dd498993f49f0b508444793770ada50fa521cfa92b720d5c7c24a41acea56fa51dd1972152464a500d37b139925de2d394d292a710dc85e8977148650dc50095cd12a628ec2b689cd111a4c4c3af859b0c5e29024bbc97728ab1da4c084977948250dc50082bf12ed513e3b784b2a86f50ac51d8a410ad610dcaed95c92a7a254c2ab814b29364e1c4bb542b886e42f62f485d70e6e59f27d4d5b91f520d5485e423b847660129f6d6d931193ab61f2955a8d5f3ab476082711dcd1ab61e783b88b971ab42e586aea7cb0a7c45a53c78d0e5a229e2c84310414f063a687ac868b196c1a244418be6118422053b1846e5cea9d4d87d1d394e2e0818df6a6f3155c98b533781525de4ab64f3f87a63cfa96cd2d9164e01d461e52d980e601dc5a752a5939a150ca1752759c66083c83f520f8796483a91cd40f01d13d2e1fc8cbc9e7723e443b92369a234ddc89d4cad80ea15c4bd68182992705746884c25a5164b3404b44f1889613c434d959328a92cf603a86350a164e6446c88db24ae4b8c2364aab999e028465e4aa9b0e241da4d8c14b2e5526a61868412934f0e54a50499bad1606ea465c57d0f464c5a224c15d184902ee22488cb017523064608a789197232c615806e9197101427548c195560284559488381422f2a275d41f30f5112665a89a7135202ec2d7844900de4d244414449996a02ec0b28cb70e7a508c27285af09d632cc2918517195a2aa42248cae89d7101405d86cb30f50d9e34d93c501ba0db205dc0bb06ce32cc27588358f3a1702275c0bb196e26c403780bb167a32d42b985af195a02845df84eb151e324a275c15f27610d9e05d8cad017626c403785af0cf20d9c41a8bbf0f2632bc275885f0d3e0bf446586e3118221c499c93bf0a9251a40e083ff196d20d61b380bb1362020465a4367817619e4365868f136201bc5548313097902ee4d880bb06ce20d2465c4eb01b2232c42f4835967e1b2c03792552d4a29845a083130d1e19e4c238b49168e27043f7839f1e750d9e05d89b124aa1b2c3478367155601bc2d7883505fa217a41ac6790d9612f21b3c57b24aa5a941b3806f06261b2c41a436780de0c4c2d78cb906ce32fc15f8bc10fde32544cd83d710bd266e0af841127da21221b3c06f062633043af869b078e466c5e0836707aa0f6c0df817319290d9e9c28782817726c4a0f857b0b5e32f45a292552d4a16fc2728f4b01762f1c4cd81a7098e052c0af8367199d02ee05d8b449ef31524a274f4b968a49542bd85bf09ca5a9465e85af1e96266c5e380bb8176333a4cdccc5156201bc3f7885f067233441ef899b01be0bec7bc4f4b80de2d1492a94f5197a15ec2d385af098e057c66780a1178e11149f680d728ba23dc054875d03824cdc3c58cd093830afc58749b1a47249d44d889ad13565a724d8d2750af6507c92a96a50b7e13941fa95410b5e26c46688cc5199e3d2c55884498ebe) (ReplayFast.packedGroup 6 0x50d2616c6cf0dae404251ccc2d147141f6144907cacd71abc13b8289210d596eb3e9389275951162b8886126ee5112b29c3ff296d58d63669634ac9b17ec018843ea8b71b34a2d561b815e03da702ce051c3e3c6c083900c9c0b586c08581131c09586e70a81091e21582e8068e1f021a3a6ab04c6f50df612623e3c7c707be0f845e847c799f60f7460247958f361be43ca40c18f8e1f4406056078bee086490a4809804e2022ab8c1212ad9506e01a8e9f1ffa09bc7e6437f86fe1592955c05f255541ae8358e9aa69b31142868a90855b1834156921a9bd737aca0d481b8c2e206a3b3c7650ece4d34ab8554faa9e38f2af7d6f12eb151d621c802128ea275c35c84e2abc718143018536ab9b003404d55c78aee561aadfd6dd0eed553eaa79102ab7b15d4ac355b98af2561aad7d0eb05c245aaac9c21322cd553e10c907ea85f59dca17551798920f9c5d24657859e0c62246c48d0cad540e1089466a637198498d4225844a58caa65c2c32c35523611c81e6a8cf185cc0153f58bee083430b863ea677116c04f52f98592553a960c37d2c61493e094924ea57f013c083807ca4b31c0c2955249845258ba0f7c05305ba07ba0a4c1a50292008a43ec10910f90d16082834490fb12ac43e51978c325854355d6c70d5545a61338ef4a2b7456c8b48ebd04ea3b3a8b4c28b04ee443a8adced5222e09cc8b4508faa2e59bc13491289d63545c8ad4ea79d4e09ec1418269211d3a9e7538eb104ca3b1a753c26b04fa3a9a8c9d28525aa14da737c69d0ef137064e48d5c9ae70f1c98f4b658df21eaa51dc5d10ba61b024f0d26729952776284850d1ae9275e00c801f01e5274e6498d16939f273c282850115d1273e573850d1ae5135e2d484d70b2d27260cc8da0938f02bc07949c588224be43c1494b992633e2489c9132326465a499c015003603ca489d855147522de30c92c0876b0ed42cb434580a60d1243ec65308be49dc43e983c868b0b84051834490df1d2495f4669ad3619a2153c2a706711b861f092588a7b1b844e989dd0ad624cc272859b0b662234989853d13c21d7c437862f138d21be49989dd0dc2274c2b584e50b3616cc4479377113621bc45b453d804214f449985131392277437089d30ad613942cd85b3111e4ddc430889b086e244caed894b16ca39f497649138a7a008449985131392277437089d30ad613942cd85b3111e226c28d891300ea252c9fa9709138922de4ee86e113a6008429e8933139e166428d89130a26272421d8439003e006407984e3116e1a5435c888b13c24ce4a2b496d8b3615aca819456926714f4a4689e1004210e421d84db0d2a1b844e989dd0dcb15ac4e6933b28ad1b86010853d2f3a27844ee84390876145c26d869528ae23dc9bb889b086e59f4b4995cd0e5a052ca33894a8a7b50ac29e45b188c239ba29ec53d0bbe175c2f289d713a6008421d84390b62145426d86c1139e1404833878d0f2254d492445b1939214f42eb85e513ae008421d84390d1216c426d84e302525dec52b45b18d2a275c4e989cf0b62224446385070cf21b8229ec0210876179421c85df0a7a14ac26d95930d811b8637089dc8a7b007c00c853d01e6564c840453d9226274c29e97df139d14f64ee857713a615ac447937711361b941f8843707ea4f9c4e2853d129521be2b5843707e24f9c1fa81bf129627142ab853c8dcb274c4eb89130a1a271c49989dd301e225c44887e3118e1ebc2cd95af057e1b944b689c928e615546e046e593ae274c489850d13ba603c44888c71266008421d84390c6a1b9434a886f09b537064e989cf0a1a008421b843b087219e43bc96910d2a18b42718dc1092d21be27289d3138e2774ad7876922322714437981112d956be4e9859b138e603c446931313c21d7c3174933926628244e382ff123924cead789d705f624caad7c2fd0626244aacbc7012a394fc6054812309a64fc246bc3e111ad563e2b19838aaef0b6cc184fa1859e3e82aadc0a92fa1539ea73885ea7ff15c49ff545585fe5152963c037258d55562b9951892bb16744ae47bb8ae21eea35ec0370d793eae2ba8faa8ca717ec329554588361702aa1c11f2ee954ce2529850845f08bcb2654ed8e425092840d081004142868508020a76300f49d8549b854259aa338c2af2b8d02ce0598670a91b59b40105475ace20082178c2fb05e201baa35d2a30bb64b22a32c57b2f35515606f96e08eb315bc3ac52338ada48ca41ec163107950862b693cca82f140cc0a53d18fb61f7c07d88912dc54e7e189946508221614426935929d9022e0b3808b01d11cae3b5872aa58f17fcaaa81daa4b713fc285868291ab0114abb88d4a17317f490a507d818654ccafa40c3805e12bc08280c28fb31f6492d90b88fb31f6483e525b841208348ac4afd89d22bf25cbd5b114de2e5c2828b86a27f02bc0e0506ba0c212c482a4ded900630be2fe95fc92bb13b44ae4a57a0d628be51786d10daa41a2517d0110d9a403a50bc82d062d284e7ee9007059241124f5d07720ce1b3c83a497b8baa505a4acc5f704da086490c92c72bf925569cd856326c1254e1f880ed038124961ef946a8bd30f3ca5b455181020afc48e41c587d24f42010c5e9185650ac1e7855100422494a9e95c9029606ac2bb80b7142615ac202859b0b66223c9bb97a912a2)))) (q (q (ReplayFast.packedGroup 6 0x22f600780ed0a361e1c45e8135027606f42ab85612c12069418e48bd8f0e254c076851b117a04e419786f9037a05cc0b3839b20711abeb3591290d5e09bc85d48bd8f0e254c07697210aae05cc0b3812b039a073c45e9531073640743ec8993131a5f4c4c5501d839a074c3789783203922f62ec8c9f034a14e23c3c0ed0f0e22f2828c0ed2afe06f2826c0210b52534a7c7c579031a406a7c4d1131f1e09b47c44f8f9f1e430a3a8c7210ea1407680e9198a05741e41b08f7ca03b42fc1ab91c686370b1c18d94669feb014430b954c9c83393c1368e409fbf44dc1678f329d8f3b1c8b697871dad3dfe21d8f7e9f334454769827322cd3e46134827f22653b1e763913904fe3b227c7d11304ce427a7c4d13104ca45927c0cf811f1209b413c8fec9f133ef41338fba9f033f0c7f98265200d330eb988cc32f1e45b2661d37d04ce429a26dc4390876136c0104caf995e42cc890826522a932be657910d04f2421a657c26d04ce426209fc13f198632e427d8cae814f197c0534f7f887213740104ec784d2099c77c4ec3a2b63b0c763826922d13b1e761913504fe3b1a761c281050609ac7614c7b98f63e027b7c2c721c937e6b6b901689bb146c26e4a199bf2286278ac0352065286650c90989d4f00d47588ea720213ac601a8ffc9d4f09947e64c899d4e32222d9c56b0b653aa61348f969d2f3e44895835922393a16742826904ee3e62742ce8104d63a1270ed08f1d613806132827b1d9131ce63990a69913428c70082891911380675482711d7937e6b39908704d642ea63dc93304d63e22639d11b04de3b5a624ceb3214e09a484a4c458c2252fa5d3c2711f312866b34910c92673e4c7c7827d1efd2106134826b1d0e54847da481d903a09f41418df8903b38e413d8e00901b0bac856827d04f63c0a2f4d06920b2117483044e387e620341f9881d209e28641f984e31f8a524c2f444e387e6138c406c3cf2075138e1f984e310811a660f7842689c70fcc271902b069e0d6c1c9901d2a163dba271c3f3103a413c34c89331f8a2e9c8048c4503760f34271903b084e1e843cf880d209a1b6c6398c790ede24a42b5888f11364ddc3ab8741098e2a3c1ca8bb316620d6cbd4480d8d320fcc4998fc5174e402462281bb09c61e7c1e6903b101a180c4204c458412085c10a8c44974f0fcc5d34c45a09a3f7cb178e1c974f138c212902a92670fcc81583f312661084829493387e62074827903b126628663b7905092674b54a4993b8903b0fcc40e83cd12663f1415781aa901b0fcc327880d0e965292499c3f3103a0f3481d8933069e5624392901c92670fcc40e83cd207621061ae9050903b0fcc829879f0d1d1a661f9876904c61a64827881d039a183442095df0cce1e7c3cb801f04c1210640e83f30d32413c1318ff52a423a5c1348273215e2864ada9724903b0fcc7e2881d1fea099413690af09c520761f98fc50d32413ca7d8e9704f60a14804884120751a6613183f3006a207434c8fc5050e0a248578e9725d65c9234cc3f3103a402401a8263126640ec145869892670fcc420c42320a5207601a826304fa0a0c7e286999d2e02ac13085d3297d138e1f9905289a33f6c818820d1f81113e28694d124490d466228c7b06a20f942634351988a31ec1f4835087d71d94390879a86a32a3c5d942d78d3a560a0f7c1ef089e0fbc20a831f04a606ac66c82a12a164d32129d029203213441a883531ed64b5481b41f787724b0c1de41ef9266108c22781ef2aa22a3c0fb828f07724b14a8b41f783de2a3c4998423089e56945548c9083e331ac33c8c7a83df24cc2118aa9174e0c7c22789330846545caae95a52a160dac29a902b064a0c9c13181f71f760b5c7dc82d11522311461f85051f9207bc785939d1e723f3c62492190d3207c20f7c2d104a64a340f742d7889e24cc5d3955d04c60c7c211902b2a2e569429a950b06d607dc7dd84e31e160b5c1f544e39266108c192918b26050fae2278933174e5574131831f084640aca8b95a50a6a542c1b581f7064e31141928a91187e14147e48ba50a7a3eec6e3814527de1014785825301ba2074620884107d61dec78a83bd0b2a138c0d5918b01aa5da278ac627099e28ecb7641f79fe240b40ed87ff253a205c90c81f7206a3f6cb028f1505ae094aad2d0291f820d6c7b5555d8846545c147986eaa2f4d3415081aaa69b40a481b835d1f814c1e6218bb107d231da5d3c93308460ee4554c29103552a765548a9d0a022a62554c50d0a06319a499c44f07a610aa227c4250b82545c20c8425083e0c94193831f089e0e548249695174e1da450c93070e723fac55482d105ba4004792828f12663f4cc3695a49553310c9a69817188d113e18f95172d3655741938325084a5ad45d38ddf2db231ec5db8b3518ee2a8406d815d0a1a3c949ff8aa918c24a8c1c18577089d5b661f48bb314ee2ed45d8869d0a1a25b2aaed69b084a107c18f8b27174a310c0ae96b51892311c824873d2aba166461f56b5a7420e82554cfeb20ce0b7c554569b863e0fd41d055a5869e409aa8bc4252b492e9e5d3951718715a4e06f87f0ad231e9c2e153e391165f7a911d22302ba4f8ab44c7690781428e75390a3222e09bc76a5677881e21144269675a6724d64952567185f64ed61eb93b4acdf0bec1ef966da70a) (q (ReplayFast.packedGroup 6 0x15ccbb78b7e82c349544c28f572142023c045832b02c2112c0ec9269098d0766b9c83e7117a30020b0d255130a4bc428c808f0116027424f859d0656081c39e87330ebe168c272840501fe11ac35086a50d465ce4a5e83d511a2234c41c931305da1dc43ba867f0786109c1cc8393098e14bc5ab815f1eba567c29688a110620c546e6409d9aea36442b787330ebe4db43528d0081171cf40479255130a4bc428c84e50116319c6ba8d91237215bc225875911b2495c9ec846700f210f4aed8b88811749542ba92f1130a1464047899b0e7a1ccc3af898d0b3a05840458d7d0ade18ec7d483cb2e463312045c16124aa15d42e092f1130a3d5c850819d011e266c4d0898d0b5e07640509723180232cc0459251281e02741e5868103ae5d0421090c683b305842ce92550aea4bc44c285191eae023c4cd873d0e661d7c4d084e50b4e15bc22587590c765ce49b688d91f520f54352925707860f2c9ec846700d610f4b3e8aa703b20c9464541d9884e22acac78459070a1d420b0d255130a3d5c0478c5d0ade0d44b9c408fa4aa15d40ec899b02c2023c2c38733130a26844c692f10a3213942e081f123724f4c8dd869b084210946318a5b025a06aa0f8c7330ebe15d42ce88670ee223a444d89d1104e31620ecc161011e161c39e87330ebe49544c289a1131a4bc428c84e51eae15d419586bf073207642ce88670ee223a444d89d129722dea0ecc7330ebe07642b9936d0d3a1a6c67e4161a4aa15d49788519130a2684047875f0b0e1ccc33c898d03e213c4195819d1eae42840b086350d9a1b6cac1857316f20e64362915c82c319e4399875f02c21d54ad188d12672518ca1a8d2d07aa0f9c0748c0689e30cacb57839303b215cc9b686d10d9a45620ecc73d170a2de42b7863503b107c633c899b237205820ecc1d909e1058633c867b0e661d7c3aa88d12672518cb918cb8811f3d5c4bb808f0c721ccc92a89851342263497885191eae17042ba816103e20e4c35f41f1a4aa15d42e092f11eae26144c689a10c72023c0b087330a32169c4cd81f11f5604b41fa85a10d7f46f48e090f7154e1afa2d0c14b00d60e5421095d3057646ac9458b4917961ce4a9c41f1a4aa15d44cd85c125e23d5c4c2898d134218e40b08a5b1ea631820b0c32b084a04bc2118325133642ec8dd91a91dce0a14930408f8c721ccc92a89851342263497885191eae15d42d3808f133605843ec8131064a220cba08a4482c33d5c31c808f24aa15d44cd8985134206744c690a125e214642e085a7084a0e840458f8f02c25c9c0f8416194b63184638974318962edc2b78635089616840b1816094b718dc8c18e73042a435a522c73318d63184ba181bb0b3a2912441c67b0cf233023ecd1bd21ee2a9cba986bf25661f640f891c0811f18e492a8985134226347ab92f10a3215d4195888318de337452d808f02d2092c12493272bdd33765c68b830cf218d48dd4c6f8e6615cc8de90f7154e1afc8e086791b2a34d46bc85a10e82057c31a844b1bd5220e7ab888312ef19ec33c96e91981220e31c9255130a26844c68f5711063d4c6954883873218e492a92f10a323d5c4418b8d17062e54b53869f16b5220e31c87331eae16bc4a9922911a64c4c99496e91106330231ccebf24aa3d5c97884e5130a26344d085191b4e368433c89771a8e18e41958d8d18de092c0358fab011e052c5d0857102be06048e087e70d2a3372637c32b1eae49544c2898d0b82169c21097233026334c0cf920e8c73368424f86791b1a112c31c49779eae4bc428c8da71b42127c92a8d8d089613944bb863998fa18e494f869f1a2d269e1c2838308b125de92a8985134226347ab92f10a323afc1c9897707ea308a4d0c5752442578cb2d49778656369c12586c51a2e049c4bb4587a4aa06744c2898d1eae428497885190b8215d42c3808b134235fc6c98c150b3a19e441d8d3b072a269cb57976518de18e48dd483b8ebe1d140b183e7265e23d447b931310761dc4aac8776934315d42e092f1130a3d5c8509255033a161c045875f09ca219c6bb8c0d089641422c3c9a124aa4bc427288671aee112c2c3875f151e3034828cd030fe30fa407087f09343161c4c29255131a4bc428c8f571b2619e44d083ef151e30543628d0907d247c24d0d2f10a3241422c3d25525e2146427285871342414634e8d0893434bc428c925509ca161c69d8d930b3a1d143af877f11ea4c4cbdf96e9198d161e3af869b10ce34cc6bb8b8b0e8a112c2b8846b0b0e2682433c69b0ebe167433c849f308a219c471924ca03b02cc2cb4ebfa4aa4a14b7490a89337568c8c9973b2e0506762ec97832cb5022e045841b033926362ba974f0eb6596a4a9c793004222f6b4e83cf07e24fba3c3c69f2d4d135e03a93bb023902c6031859709ae02c235bc5ad30c60d3226ec04303cd023673590cd04324792007c8bd01da146c3c386b709ba00240079059011a0ca437786f924d608044a990591d7e010c09a495392a606bc01c93ed1335254e020803b0269137645e80ed1efe146c82897210ac213742ca965c917b03b40de816701da254c28d8f7f131a22f48288787011a0e9406881a70076407282cc13b007204e2046cf7f065e023409d501d82761be481c4f9784ee39724c9cf9722be0d648a7498d8d721e1a4c5c56d27d5) (ReplayFast.packedGroup 6 0x1b7c18d54cb897e4ee29fac217057a48562fb861727ea228c452929d100207cc0009214a983532c0019214a57f5764ad446ed8dda4ac23f2c02d0bea4afcaa49618870b0e142b2448b900e2224a3941958fca026c23c848b0329141e28389dd8a062772a40c5d104012bf657e8af4a8ff0af430b863f111260ba97cd2f92d8e46e2a3ac0d304c1195e0838656a8e71b34b0b41e58c1a0a8c0f244ad821e12b493c467784c619daa33c1270135141e28385012e014d5e2f884b126ad518e131868e8a0f2bd42838ae6a8bf182c64f545b840e3722a1dc20d23c95016051962aa7d70c2418384c707b22a229d3c769274d13362668beca7d34df458b53dd91ee4f6644d94b8a77716743af873d2f4e52e29dcc45b0a49024e049952f0c9655a297ac31525ea4c94bfa53b399fe0284687524789a6491a948d29d2521035e13180d6a73f00e4ba4433d84c60cf29ced82723c948868eb92211df14e2e27e8af2a6fb59645c0407794ce2dac03b8b28a6e72aec03c8a90a6c74d8cb1b80db01c22b729b1ca7f17e2037c5e75355ad8631d29a3cd9b014236b29a1cb0301422bca185c30b1ab14d065b680a116e94cbe53980a114d54c9e5a880a116b14c8e0508af8a63700e4a2e53158b3a5f1a987c67917dd4a1e94394caa60b2e1c58e80a117313a8e33d86811b3d31ee7ff901504d23a8a5d3c03520e124ce63d893304ca2e9a97ec0351eed4b1601a904284f709ec7e14cc5a08633147e152c384c60ce26bec75b1af94ace1418e92a54b4c3ca44529f87ca522294cc3e901fa1a94a66528d8cf61a045c44e919d123a8ca0d8357075a3a42934d613085542ee2bc90bb0a754986b778cec9a17036c6854c4d989a2a5403c8ad8989b01d40398c4ca4af2cf42a69792a49b109482452258d4a13b406f96b29eff037c79d4c5d91e65c3a0fcc1f9048d227610490cc907f077c62e40ed804203b47bf90808ee7393c0808f368ec7197c028861905aa1d860f996c70d511cfe131826504d23f0ca608e9487db1d8c3b083ed0e7e1d543b9883f0be222724e8c50b13a111de23b864ca44312c48f5521986f615923e0c7c127f947c63a08f519ea21d5a8e3c2fd29be0f7c9c251c180ea01dc59a51bd87be5ada629cc5330ad46e630c9848a34350acb4e519b89b655f28ccc5f12c6921f6016887ca0fb028c83e40c38512030a8cbc2132fd1296e3b48a5aa32700acb035169896259328afc6eb2635194e0168652a2bb0184a02515b808a23c28acc5132a65455635a86b10d7200842f640b9804e02e289ac59d30b1233e10988cea2570f44c274f5d8ae63d72061c0a301850ebe2fb83aea23b1824b6851158c2a516a889c2bf14b94436a7897ed020e4e2a865c40526e542fe8d08498a1771c94adc50af89820b848cb50ad97a6037c60350a9a48242a2851d35109b23ce2850c7550db61dca84fd7cf17b6037c60a46b39b5e142c6c64325958a0c9454544a585f6345a12fc6b304be129284cc6a50b6d423e1d4941a9e77127c79d5087982a112c6015059af2e5b22828c47501353eae1ef8a7a9f530f649cf4f8f8a06489a3c2c0210a36136a2a3c7850a8d3d4e0ae92fc9e77139ca1d4ebfafa6131a41bc8371091322e1ef8c8a9bd74d0cbef45b789d216dcaa3400facc6003a2a1c75f186e10342a68543276537363528f3b2bd936963ad92988b6f51fc2db4d9580961252441c679110535f694b868a9ac30f7c562409d89ee0272696c3dd05de60fa66ec3df07b62ada662c2891d2932e61ef8d3099670bbc5604ac7958e0bec6b04ac7956a0bbc5634c8b85f659da3c2c2cf0f0931c62b2862928bd31be1eb8ac698cf1ae49ae4c53ad7a314a62ec5d10c925c1a62ccc5905f60c346234c59958a0bd454f4c4b98960bec1838c8c98972b141778ab28feb0c8c3fa4b7f8e9a1da41fe8794871f1d34200838e8ac7158c9b04b7b9e6e4d8c8874b79ab5e3cda2b1c3ff0ac6070a52dc3ff078129167eb900f042638524cdc2b309ba0ada4c2c2fb082525de21d947492a74c544e648c987b2432a450c3d71a19220e28086e290cf4fa4a8c483185fa19e4adf47f58d0e192438c47f18e7a0f7c46447d985f615cc1eb815f0e821044b3887f510924ddc1ac95188f2f1a942768767ad62515a339d3bb022902c60588564894b129433947598a9252023a1d07505523a9239ac2ff0d3a0f943c086e28e631b6c82f46bf8ece1e5a351c41d200d13162b584c48d4314349a3467f878e59da31cc56b0e7a0fa43f945a38a920b2c26545a1abae161ea7d8cc28a5f027c72f44f187b615b420693230b064d52262d78126825502235d39b0ac651ca22cc3ff0ed216b44aa84d903810d469a09224864b1a7417e919a862b05741f0875f2fea1cc439a8845108e212461b92fd01f61e1498993770a861d0c0d081a32f6e5f1c0c193cd0cb6013c014943283e35bbc44592a5139a23ec2a29305298d07669ac97b282c325749ee923c813b037c262408f81660ed2045c08f1eae26140458daf1b3e16bc4a980a11841022e4c292f10a32023c0458da524aa3624225875f09ca02743a28a47183e1fc4689409d811e261492a808b1b124bc428c8da50896367424f875f09ca11ac3528d128117023c92a89851eae428497885190b5e027404580a1117a304a045d255130a023c04581610ade))) (q (ReplayFast.packedGroup 6 0x3d4a1c0cb3b02390dfe1c0837e8dcf231437347f1963e02845c444eb8166506a236c63500ea142c23644a58f4e05260a487a3094a507c2758ca316e913ae0a484a50f465acc6ad941f1aa24bc4291870315c601d47a883d100de42a4340881d1cad12960a4879d0f4612946ae941d25e22b9427285171aca1ccc24f913510b912963d18161283a0f443d18149094a5acc3f8941f0b4e01bc27587031ea22f9a3f8c3c314ce2db43f8885d87a201ba3f8c681262a238c476933910da50d44ae83d516de145cb5044ebad4212a61ea92fa894b0f4439e81490f4616bc1e1806f268212945f78681262a4f6447444a58b5e4d042d385750e665d340a595870ed642da0a4c7a3029205862758ca282931e7425481492d66507c6c68161283a2c2a0b0cba100ea129470a4149a83e328cb5987f10292507c3af84a92d66217497885170e0638c41e88b95017635dc0b08d7e9c633d441e885a715662f9e854912b19112e5603a8c4b1c2921763af8a7325e2145c5ca47f1a83e1d7c25496b325e2139429185170e063d4471887f1151630346019087182a44342b88075093e03647118df717ce12c442e47f19ea20f84a14910d01b21fc2a14caf702ba54fc1e88ab29c6329cc5cacb8b172605841e88b468fe35edc07d88452fe912a6a0f8ca309521fc4a0f96b30f3a1e8c97884e50a46145c38187091b820f44547839f172a42a4a148f5104962bbc55a8aa100f238c25cacb49172a29d4399849f2269548e83290150226389a254d41d0fe25acc3d192f10e1212a41e88a8f073e50a6854824b285240127a8c1a5277912a639e83c3151e12a42b98f512a462b32254ca6b2aae29920a4c5230f2649442df813d02765a840108557015203441d383ab029212a4a8753dda62648f23f8c79d0f4616bc3f893dd2846139429185171b8202845468c170e66127c89a83d117954f763f8879d057e4f74a0e8a8ca7bb507c3f8879d057e301459196b300ea4f7470a47f1a83e328c3f855578e66167498e47f1a83a507c1e887f09ea31ccca5c859d11a64c4c99e47f187861fc439e95571ea20c1c2375557857e444c53c8a830e6615cc2ce9556a7bb0bec5ee52fb8e7a4f74a1a4e43aeae33926fece431bf93e5ebd092fb2cc1390e7cb8e429ea31cf41e1966d2cde2f442b78f50ad435a840df4f518e663d42b63cbf9014235729a0d34116295b0e39e8ab914fe4f74bd14cb9adde211465c566d87c259b272ecb6f17e209746aa4e31874a38c472e82891bf95af65718d5109fe356ab5ac0351c454cbe9978a5c98c3470463040a7809e029ab59c70f25e1122e2fb848b2325591623196452325589e05294d0a9c7140456d4a978a062a5a2edd62729c50e162e885da87070e0c1c256b195fa2c022edc5db0d211ece01687b2ad5f034c34756a789da140c6af5681823e5a02b39d5210279538e8ec8e6308c24742243c4872ce6538ab4dc03d254d121e2438e7aa9c73cdc0829164890f3b3c0858ef088e7004ca714187890e19440c38472ace704440818f46a55b02ac95655f1857a2252a98d5311c9e3b3c0879164a983620c74a4f879f0e3f0a93ad5f124ea43aa415c503189d205e1448ef8862f0b0c18b882f1056200c40b94c09fbf1c84b784b7b9fbe2deaab4d5692136393c10c9166abaf05dc03d47618ec2575c727566b8c4e601aadac26304c1491e37992468ee756d43b9566985c2196c0625663985e0144b22565980ea386aaebd5d722c903260649006aabf30bcaaf9196a4c7116c29552478c36491a03dc02b00f630ba39dc05924c50b06160873a83e700040f955f1a4ea57c484d564d80a25762b1bce1b1d2a043c81f550783c649cc2e99506ac6b082c735562ba20244c416a91dc939f142c4e75629866a034c19d50b3a166469aa40d0c904e244da9b9c00929014b6696c937314c530f616d8c3caae30184ab85627ac4e474c2318e60ac4f117422f8e64ac2713fc2818c5aac0f589c8f04e679c66399c1388e44a16742cc87a51dbac0e476a859c20d2165553eb09954eac4f43141389132ac27584c10682131c65585e79482711e65584e8628e650416440a3ccc5ab2bba1e642aa9750ac235afc2899680ac1333f455e84f719fd581e898827121854d5e051810126ad57c61058e4e8ee71dcc76755d782123cda974c61b25d154c6a9895d69a8716b46a1557da7ee06f27b7d3f703850b061608f33057a3cba160c2c11edd54c6089810d1de11d86a988e630216381a064d57d1e2d031630c87608007031400180c8abb3009c03e52ab815e4aaaaebcdff2b7f044470f55b5ab6a37fc0818e06ab6b041c0868e7aab5f196c85755a38f6e5542acfc2111c79563e089903eaaff205c12b557d820e386a7efcfdf05860b047a6419580b600e40968194aad355a4719821b218955a610b82151cc949d693a8215041238f2aaec4bf2ab3116c293555185925842aa6c6150c32440aaa4c4bf0d4d49be2fe926f185d551e22d84468fcb11843f25533aabe5862a98c113020e3d1aa8bc0ff01e51aae30c86ab2c4d53c63368856a9bf118c46748578522536221fd833006e215c21f54d39146229494e885503e6000421f5467820657c2949c29725d5171e02b946685571b7408582c725260c6415585c68183009c05180c12fd55346015962923255336030961a8637) (q (ReplayFast.packedGroup 6 0x2ddc39e8ca9283a2dca0bcc131035a0f3c0a485af02f21e740b28b732682299c5b684732d4a2dbca2a8b4c82f305e409881ad079e05242d79341191e32b2098c30b0f3a0c1492a81492f224bc47a8898d02620e02185c3cf06161e9a1c0c1ad079e0f44425806e86175074182c1ad079e05242d783c308da0c140d885811d220c2c3ef86790aea06b41e781490b4e0f443b48da500de02f41c047df82ba06c40bb806b1ab627f44fd85730e66511c92b81831a3635242ba92cd0fd21fb43e1946526261f7c46e8e5d2142444a182c46d035a0f3c0a4806b07861604182845917ee2fbc98796cb0e6615cc2ce88ed226a554a2c0c3cf0f4e11b60bb81ad079e052403585af07861e746478e9120b211b42c081ad079e356c1e183d100de1a0498a926111c516060ae85730e7a5cb2236cbf717de15cc399971c87034c6c74f41ad88da0e0492a81ad079e05242d783c30b0261ec97a88e51a3a0afc9be84fd2f22263497889a113822e4c09888730896127c51784c28b0361ec3d38be707fe049a252c15f0ae6060497293fc88db11b41c09255035a0f3c0a485a707861e9c2529791131a4bc47a889a109ca04c452b8a2f0f12165c0598a3907a232d46638df3197d12961e781ad0f4e4bd4236838124aa052403585a7078602042ba9791131a4bc480d89a109ca04c40a58a57145e05ec3c487e70fd2165c43889c1093a2fecb468c0688db0e0492a81ad029211b41e88ccf2f2226349788f510262212a236c3c3029206b41c083cf0f4e11b492a806b0102300439994470aea5e44978901b098e304c60584e50296112c0bd87e710e24e3c9df446da4aa049c3c9846d0fde0f540108a551b12131ca0985712786219a236c06b024e0f54206884926ee05ec976814b02b6069c08f81bc870342a40b2838125ea11b42d7932e87030e048548165035a11b42528b8b0a0a0f443478581168d12962d790a902ca4bd423683810e6630dc1e884a488db4bd41c090a902ca06b423652538aea4b349294381a5ea06b42d78381172b2e5457a43818b5e42a40b281ad25ea13ac0a4806b0aea0f442df83810979494e9298098a5eb1164854c3cf035a1e9a1c0c4e5070106b60bc81ac9f3f02840cc4c8fa83e11ca0d6d41d100a3e7c1e8879d035a0524a0f944325e21c3c381884b19a62f2cbc68c8e9f3f0524a0f941d08e532b61e787a69097169c8548cad191106b63bd81ad079e5e2a0d6c1790ef60f3c0d687a688df4f744234381860e5b54424884b26ee1f7c1c0817a835b0f440d681490b4e507c9eb805b00ae4bc4854870f0a2e1bdc3819443195a506c7cf8c8c835b06b40bcd4230afa0524b7e95db259a12040bc41ad879e06b43bd978a835b06b43bd83cf0292169c2d783d10f4e507c97890a90e1e145c3819443195a322446082e508dd494e02c805d249506b63bd83cf24a606b43d352538ef60f3c3d3877b283a0f3c0a48473283e1e9a239c47300324f5a239d3d708e6002400b80572af948aeb4b82ef270944d62a694b4a22713e498441278382049cb50501da9de3a7a6becb2301422e32252d6d3161d0ce633c9170860b11645fa414986720f3c182814924aa3d44bc885a7131a0f4480e806e86730ce422c84a486730f3c18281490b5e0c3c18283cf0b5e3a4418283cf07a201bc0a4867b0b4e15d46be83392ad542d61d590b6a03b42a480e5087a7ee06fa51dca3b14ad4166b638d709f7f60dc81283611f7d4076656941a9d47385480782191f793a862ce883a9d235fdc57144a5879e12923dfc50b0c6a01d43df93989c63512c0e04df3a46e270443941b58cf60c24b7381b50b0a4dd24e0c679262641644e04d1d97160afc58c4d07834a28e2462c6790cf62f0415f8cbe860b10140a488c50609270643493131a0d0c16202814930f60c122a5cc052d4a305a182c305080a05244e0854b0f4d239658c8b2124a623922a5d25507a21a3c68e854b17822f2475088e49a3b101404092f107a21a3c92a80ff0b4e139428c8581197e19e485489a11ea2388c6568fcd20d23a7cb138ffc995b0ec480e4c379a3a4c949944aaba22629ca4e0d2f102920c1420287a708da0f44474868f09ca1602474c9c1168d11b62d783c307a21a3c23688c10a97152c2c0c4050cf63474819884b073e231c6f98f3888db0c4c209846d0a971394978446d90924ddc4308847262621a42a58581017611b45e445819bae4ca43998c0c8a9721249bb8847262621a415f815d274602ec6eb854b1aee5a946c9454b81ba13e442288470b0203ec91593130a9623a4a57458181ba2114423887124564c4c2c090b4860b10140a4987b060927ce03a8733288d0c1618284050292231622c87a6860b05242d7830507a212f2275c7f1173912f65558bc6860b0c1420281490f4e1da4131868f24aa169c2cb979121523d442754305918a05241828263080a1a3c22c8ea3097a2c22182c149060a131c1e18cad04c61a3c4f9872d0e6656448548d9d160e069405e8e9093e7211c9898c3713e62e22656c41327d6103261bc84710924c4c44d89f324523672182ca8f06092f9e58f82bf17392e5658380a115110c160a482630d1e10145ca8681060a12f618384bc972b302c15f8d9c903b0f8440e45818b025efa474c5852f7d231620281490ef61e9a42ecc370a9a32b240ed2f50b0a) (ReplayFast.packedGroup 6 0x29ec4858a830ebe1cf4399936d302e38fc34a86a509ca13ec1fc8a8515020c9c2d4844d246a527c22285772ab641ec4799218889f18e41c9877f05ce0f34b41971927423ce41bb84250d2a16dc2278bb514ee2e94c0d8bb3153a0bfcace444f8d762f6c60f8a8b05fe138c22782dd1fad1aee2cd86bb00e656644c546bb95122a0c31b85010e6619e49e94639a47e0e4e3bf839507262c84399863916461cf4c0b8b190a065ba452e4639872a2c842b582e7161a5c6458f882711b6563458c4393879a1dfc1ca82e7072618e4b7486ba8c73297c4a18b330c722cd252fcb5b16b22d4439e898692870bdc06d8943282e02dc0d54943971a18e45c546bb94ea29cc31c8a6287270f343bf83ef27de0e5417384052d065c649d08f39069610941c985b781a606aa1c9c69507262ccc4a18a5f165616dc59887330d7619e451790150c1240421c9cb971b965f9444888c707264fe44094dcb94e6298c5358a710ad63d44ad54d35ade650825f3c2e7074128060a58a00959b5bbc9f14ab78b3615ac3999716907b2adc1f48a7c90270fe45c4477f85ce087661583a0830715b44e6888f26ee204c44593390ebe0bdc03994e51c62060c1ad854d043a1dfc16f87f287333d545894393973a2e2c5ac82f911050dbe1088e1086733a8c10b82151c410b9e1b78575073257241e6954527de022c18f83930b825a747ab953d03561e8c0a58c91053a0a5c12682e7159a0ce45f48d3319be131c33c976c867334d441e8c1f17b630341f282ff067120f61f3883d17ce0d3c7e24977973a25dc5c54d3595162c1c4bb8af6959b308c6d08d471b5e345c33c83e3209d0b9e04585af17c61cf417384c70fe22c4c5e6873324611fc6050935316c1112653e80a115990b9e0458be30e7a15d42d78d3505ce15cc22487330ebe52e4b9c88d307ca4c4c5e98bd90cf216743b842e78fe21ccc3af82e722262c6447a86790b3a59fa173c0a1271a0b9c5a84d35a65e15cc4498a7b07ca5ce25f1c5af105235f42a5874110732fac0508d348a974d4c6078bdd184251543df854a90534c8c54642e790520b9a1b7c36f0d7f4e1c9bd88bc86df0e641c9836f0d7e20e460d8be91642308c2b68b879d5a2f6a41cd6e907320e4c41c8b031b5a2e6469f875f0e8a5d5c6874839add20e641c9859b0ef2558c44588391697351c56a96ef19bd20e62b68c311b422c2c6e58d168ef32e845b38b8b1f1e29ca35fc39307320dbc35f883907260e641b786bf0ad61de235fcb4b2a26028435f8b8696975ba4a9e814b2f7a54547558b6114ca261e281981692ef19e47504839963a3074b9b8be48ef31ccc75589cd26022faa35fc5732972234499c8d9b11265e8c66d436f87260f341f993ef06de1e7c4bb86bf2d0651c42ea8371a42e40ea1b7c7690b560e641c9898706de306c5f48c1f1642166c0af856d0b2e127460686790a0256a4446888f10d24ddc25c80b726b652421b7c98707320e4c5a58b1d18322f94b4185732e12057c3a08bd7067e234446c8c091072231c1b7837105be0b143bc96e9150d2d2e1c985ab0ed2165c24e83cd0ad63aac2638be30b3619e428095a9111a21a49ef81aa930f0e4c4c38b4b1a7e48546874b4b87260e645a5923fab325ef290ac3e309c52d2e5ce8b670b362d6435096e914e5261e1cc8393169648540ae857301425a0c19f8cff1a5e1d04b8483e3130d48561cc80a1170d2d2e5a583cd210306a40a597bc96970f34b7481ab016e2e5cc0c84c7169629942cd80db05fe27b23b3c6a50ecd115e22b84550d8530e64eb9080965b0d34489469f9c36389c3b78e228b6f2cb4a8f8b3116562c9c34f85b68e3f1c7c61c417d8ada05740be9562a2ff18d49e4888ea227444c5915173802a573289ac69d1799444e58f8b1326e22c42351c6a3235942a61fd93ee937b037c4de50a18a1a538a84cc6cd22fd40ee2aa87472b0d406e920824a889f01cc188844e9feb5c2c53949bd89ee1a944de400f8a365c842b0816d001d3d4644882f9118e220a72ed63b2c9e1c4a718d24d200d28be17f8a2e9c032554718986a9be71b4ca6f4dd7825a5842060c1010181065611681949a3b083490a4093865e024a256c45f095932fe13293f4996b049c82140a78212029a4e7c0ff139d32b601394048fcb086c3f24ca98be251ca12fc76d04bd1a8e20b86a2990b049c3d745918b223212647c12722e531ce08f939e9893049c0d448318b3a20c218ac3c7062930de2cc90989827084c7fa4be7824e40ea2dbc5990b6d1e5e06f87969013084c40448b7841622da517c311164d2706a22888e90a30f84428484b87c2212a4a9c4f71aa9239643997c691af31cc7008c4890e7238cb3a88ec90a3103c425c84511ae03ec99c85850b0659e23fdc0f91e351fb62cd89528fbf5f7c91f97df0a0622344348dd68f0f098c62547598a12140c6a445a5806a41d22c4c269229916060508b928237046c93397b688db1feca64438187b6131a185c56f2d450c162ce96a2829359f49d6843d029605243a941ad889615bc2d281630e821624a24413180ea15c40984127824e17020bcc73d29710526428817a8263142c9b58b3d0c6a1d64424412782f205241e781ad0262049ca11852330f1049e92a8b6b16da16bc9a08b75024e1e4c1ea8b6f08960c143ce8b730f0e2d32182c79316de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4e0c10e42d7a8564bc40ce815105ae149a0d9c1f703660f4c0d481ab00d213541f8842e85ef5a9401094f500d23cfc1e9854b2d390b9e1f29224836707dc173837905ee1e840d982f907421d140348f3f07a606aca9e80b7029613246068c03183e2f6c28586790e6913263af874502be4e34bab88f71a2233e21d0c0691e7e36346d78c230d6601d468b839993c2532217cc1b303ee0b9c1bc83d305f255941e9814b0ae61d04a5c973911b60f5497184d9074106ce0fb82e706f20bdc3d080691e7e5a940d983990ebe427ca1c8c0d183e3054a2a8bda873336846d38daf28aa345a0d9c1f706f25a9417c80691e7e1d7c2b987412972224cb9c88d107ca4ce45ea81b317b10be61bc81f705ce0bdc3d0817700d23cfca9e814b17c50bde0bb83d300d253d417c82f686f307dc7ab80691e7e16bc1bc8191073225dc590439983ee16bc0348f3f06f213ac1738f5709924fa42b7850b0b5e06443a280691e7e0f4c0d580b711260e62264c1f706f20b9c7ab857b2d4a16fc27285af03221d140348f3f09d60f4c0d580b7073202844498b51170a150406d84c88a9717640e681d10bce4fbc344841d05650de60fb806927050b9e03481f71e7e16bc1e98c8f035602dc2a582e718564cbc5ca948911ea4c4c434875f06f2167433c87710e5a15d4978853709ca27da1bcc5af15ee2a0c2b983788a9720a4585452f87aa326226cc15f1a2910be1488c9087332c7c58c8b1107320bfc33c87811cdd0e86034869885f3081c039852e85ef01a40f7842e83ef1afc17b81f705f2152c17c81f705ee166c1d0856d139a222c07d84d90ada27344458b4b0ada273444580fb0b36535c2a68b0a8a972c0c69f95011b5a1d7c3a2863889b32a2c2db8be887431de459042f985ee0be45818c1b1a7e0f4c03483a107e607b46d48d0f1b320bfc33c83e323620a4c8ab42f983ee0bdc1d0859b09b215b4a8292f285ef1afc34e82f72a2607dc31b82f70d3a152c35d8c1d05f24bea35dc54b05ee1a7405085731126366a2a5c69d05ee544c0fb8a6f163a2e6c0b1875f2e650bde75586bb0ad61a741e9854b00d20bda35dc69d03ee0f4c0348b69287a0f5417b469d87a601a41d083f303da2aa486e463998365144687463795a235045f28b630ebe0574b9445b78a9a30c45c3454daf6a308a2a5c3d5139a222c07d93392d3e50f45f58ce12f6d13665b38a73173a2c843508b5889ab049c1f88426885b1b648b342e785ce29ec1f2883c879b10e421d802113ae5dda1d0c3cd074110a61c783e79e7258149a843a180d210a21cac069079a3a621c9c69d29ba4edca344339824e5fba17cc2f907ca0f9c5eb42f9ae6a307217bd269084d0b9e1f3883c85af569cabe421f87f2302a10ecb1301422d820fbc3d32661062675183391c1e086c7e541839ec608447ba4117a9f2131a034c069079a045c1f893ef2341045e03482e7079a5ba40c181170352052c7ab85af03ee062410e8bb514ee2e945d6873d0f2e2ebc2ba96a524762eac3df8bb2843b16bc0ae821d153e311ca6387f70ffa4ddc47e817b2696317ca0f8c78843b1d7c39e80a115325d5c61f41f783ee30ac58641f78b5e30ac59980a1165506265db8c7d014231aa0c1c4250b81045e03483cd035602dc7ab918b03525ba42d382e7043a05dc0c483ef27de10b43d1821f022e060c5458bdb183e303403982f70cf251542ba8da51cae3054b52809e8307169c0c18ac51a06344c18886790aea3694808418382ee0fa40fb85a7160e2bdc17c86790741045e0a585af0ae61cf41c982d7022e2f645e983110305045e03982f725e213942b9873302f25ce4ac188d905c6045a16bca8914f61ccc16b43938e7a15cc1bc80730e6654e21bcc0a12e7e2af210fcc3902ee052c2d396cd0aea369410f8b0b06f2308a10fc5a70b5e20a4039821f181e2f74610854b05ee19e439c928b1cad087e414807302ee028410f8d04843b01a47ab96e90b4e16bc17383cd03120fbc1ca842d0f464cbc2758191043a0e4c5908b8b16b219e41f483a18aea36948b843938c6e1ccc3aa88d12672515c34e8b1101422d421bccd1703ef01cc10f41919afa2e820c4cf57079a462c0d581a92dd2169c17383a12846232caff857d029e06240c68c39083607dc9f7829702a606441dd876b2ea222acad9865485bf1d7c39e9756843f0bdc06d8e1509b23c4210eca2f05ee2d5a0d6c0dd035901a61c996e900d1060e31b86790a0a4f52034c2e700d20fbc10e406983060b9c2a681770efe01a410f8c77260e4bec63a421f8a9a05dc3bf806903060b9c1e6837917ae306c5438c1d0ae601cc17b87332e7205e4ac188d90d2a1a7435282df102a3064608821f064e18b431d8bff26ba566caad8de886f315340bb877f00d2060c1bc84d489b3573c6f444d5a7664d1c1f4905286f3060c21293b3268e0fa480482f7268501a61e693ef05ce16ac3b496830e9a3ce41a3904d06f20ddca9e8cd70b2e1364b6693a7013e135403441ff83fe07f42ee92ba8a9b060c3bf83952609113e9aa8bb0832306440c4921730ca1c9cbae80b28307060c1c9c3f52d2a2f9a0c1c3930efe18e422796e90ada0b9c0c18bb5176e273497f817883070f342a68c2317b6060c545454d8ada16dc4e6888f11364ddcb4c854d297116de2b683cd07de4fbc1738405151a) (ReplayFast.packedGroup 6 0x503c05d8155128e251407483d5287a2d1a239d331035606a44a3894502a2571200fc4c308e601bc00f80bb25be298459b83df05e219fa261c01f0b5a130c2dd8b390af2055485a93308b7711cc35d44c388e601bc00f93e72fa62ce2239c01f2d2a251c45e401f88e60fd41e7953d07e222f4648801f0cde6042239c06f08e602ec2b6859b2d4511ce03780bb15660f1c6458c8c87271ccc4704181951e2594a3e8a7882db02ec2cd875f2d2e23d4989816d0c5e2d1a0b6c0bb0b361dd4b7e413189962f0a072c88b2dde1aca05dc0e502620394239806f137602ec8d08bc881770604072847300de02ec1c98b4700ea255c66792f109ca05b43b68cd283030604072847300de022c559447381ca06042398779283a2aca239c0e50176116c2398181080a0394c3d8b47199e05b43d38755024e4c5cb4884e5098606ac6638519288616ea261c3e10ebe130a3bcc75508e64c3442f44c38d36112c3c1980d11f2163443b84c28ee30f1c8d64473878e11ca2ddc0bb0b762d1cbb58ab288e71dc40c08bc901ca02ec3aa875f02da049c42f83df08e603b43c9957b135637344d7447381ca02ec22d818108e62d1c05d81272cb22aca3b8c39301c91d560c0816d19a5060609880e482db03940b6806f0e6a0604093841587fa5e920c0c13102ca02ec4748571024e2f2464d83d90352052c1e3886682db3d5c072cccb0ee21dfc3bc8b430f020394035814b0ae6056c0b98181192e1f0c46e970881cb1dfc3aa8aaf136626d4abd83c302e6325c4d989b50eaa2abc0b695c50ef22d0c3c092510ae6503cb6680e901ca0f5409982eb082a01bc3d0c7330f811e063aa8aaf136626d43bf816d2b8a069a3bfc1bf07aa1de45a192fb273633323bcc755155e26cc4da95e48ee31dfc5e247558eaa2d0c3b896950f022f123bac72d26791dc60378771178a1d545a1877910be0bc41e39333081e16142c7884726265bfc3ba47798ee22f1403783dd10bd1dc63aa8b4310be0bc4a018ccd27ce0f5496f8c9700de0f1c432475581fe1de403787550ee2332a3bcc3cf0ef233341f987811c022f123c0cccb0eff028465d477981fe332c3bc806f0eaa1dc63b88bc48ef3332c39e8ccb0e6654f435f814b2eaa2f123b8ca8f155e325c2b9874102be05dc35f839f2e121ccc03788dd288e4b9c1e3884f00d601cc03a814b23e24dac0dd8cb125de0bac664864b20351d563aa8cca8edb34f442f46e7ae5e1ea21b6d7bb245e0db225ec4f70ada203ca03419d80ea5f5c28489c0826312f40988793004202ec22d8127033a55ea098c5c10262049c2d3890d121e4cc40d481ab14c20564a2e946107aa1e2c97d8ab48c6b23acbb388f70e5a4ddc4d893ac897b02ec22d92f10262049c2d788c10a46022c34784bd134201bc31a88c5078e47821c9c12702aa02ec0d7845b277904c624980bb07263d5c1c9876d02621cd4587413180de15d43b886350a1604c4189925713a21dbc373477180de01d41c9856f08b61db407f8771178e5e745e08bc302921cb4a2397b917751dc6093877e8727116c3b680ff024e0e4c3b880750ef233445e5895700de1dfe23983c71c351de63b683930b5e1dfc5e387790eda15d42d787a30b8a2f0428b8bc30f2e217a3bfc3930aea1dfc4db89b92d3a51ba3bfc5af12ae1de603782e510bd1dc65878b450ee2255c037477181fe15d4093931708e64bc40d481ab0e1e0564a4383c701910e4e2d786350a161dc41c98b488ee301d431a86cb08b61db407f868f13421dc46608bcb0cf211cc73947718a1618d42d783938e7a0e4c42f476d8b5e1db403780a11eae02ec4ab845b177a32f46608b3f0e7a2cf23b6c5af0eab5e3442f4735824e1c9e1ff8e008d775f4c03743f787ee0f3c0f692eb1e7118de17586370c711acea738c8c890b50dc1338281229911d623a84850ac91a7696b869d21be09d484a469d84da0a1c8a6438380ce0e0a14dc29b29b11a6634c917b23061b3c8c246998d321b6436991888d3342648be4639a3fe1b5c36e92088c6f1b5436f92028b6f3abc86384af218515366f1964b1b7d152e13a8f268a5f14bc14382851d3d14be744828b1f99141ea1f900089b328341338eb089ab0d5c7e044d19fa660b413290008993132413c8287202113267de82811f9910be145918c884f3a3c74a82791d110f4e9b788f48743401410d8e18872b1f440614379815e067a1b3c7032ce50ce613b911a864f620cae094c0863f3f4c83a82891d490bde6308aa083f7204c5ce4069add201a20fbc5152cf506ce0d9850715d24e2c58041efaaaa2f320d9c9dd064d01a603481f71e7e06cc1fa833918720bdc1e981ef063e462c0348f3f0b4e0fbc1ca81ab0a96035414882a105f20ef4356876d03f615d4af184d1071231c219cc3f706710c9e4e78d8309fe365a17cc0d52f550b5e2228c5c83ef0b5c0fb832705ef06cc034939685af06cc1fb83d300d2109c55481ec843b4ddc44d986083ef1e941ca81b380d207dc79f83d3231606cc0d581a901aa0b5c0fb82f70367087403481f71e7e06cc26383d305f22b545f48f571a8e0d9c69480750a1634f466f4367ad4a34cc69d98470a5e0d9a17cc1f700d23cfc0d9821d1eae16bca9e814b10721cf43af857302ee131c39987f1226a4db210ec1f7036608742498b66843b07dc0d980690b5e)) (q (ReplayFast.packedGroup 6 0x11ce239942b0d7e0eaa239c4451252223498984372bb611cc034801f0e660bb44a84473888a10dc239888f090b5dfc2dd853e88e724a4222c4372efe14fc0a5942b1496166cae485771446155caed895f00425ef44c5898100ea5c8449d4417946a0afc4ba441587be50d21f6d2bf11050eaea478a4a85e324cc84b835921250ae6a548896856f166c1e393aa843b0a1c853417f89b24b1209fc1270355039e76182b7003d03962429437223609d48c640bb806a410c7f9873f200d01be15c8a41003f039400f83cf00dd007e07396fd0e5a055410e813f01ca0f0c00f80bb139a1fb444b875d109e42ec0bf82bf081a0f549f383c1179616ac895421d827e02ec2b5817f81ca039c0aa801f2176334c64d85ab07fa44acb44413f827e159c2a280e72dfa1cb40aa80e50786007c05d859b037605fc2d693e707fe0eac4df947d216d06ee1ec94e082ff039caed843701ca0f0c05d89652bca29e45e08bb907ae37aa09fc0bb01ca0f0ca7580e7139a225c427840d07aa0f5c9f38bb881cf039c05d80e5079e04fc03783c311d215b44e68897109e104c625806f01ca0f0c00f80bb057e29e44b3896305e204c209fc0e7027e05fc07283c3079e01bc05d856d139a225c4278413081a223c44d888b10e21da42d681b10b2e127462581bb29720bc416682cb05fa152455884cb155a3aac2538aa4837703941e180bb0ada273444b884f0826007c6258999132a04c20bfc0e701ca0f3c03783c301762d1c5308929112e213c10e8412827f039c05d80e5079e01bc1e1801f169215b44e68897109e2b1c20941318ada273444b884f081a223c44d888d2626166ca5c87330c5e3aac1f640e7803e02ec073817f02622f2c6698a8f027d04c607280bb0ada273444b884f07860f3c037840d07aa104c447889b111621c42d785ab0ed2616c2cb904d093a48e45e494b90e721524a3894a517721a5437382cb026105fe073801f1692251c4a28b0f07fe48e2073c0e5079e02ec040859b00de0f0c0739563112e213c9e7840c81cf03941e7841681cb4cc40dd817f01ce29842398b0f168e039404041818afe0244431417f81ce007c0c0933102fd0fde2b5971f125108761788b3682ff039c5a380e7017605fc7558b3882ff039c4a2926d037605fc10e83f7035508760dd817f07fa07b479c944b274202ec2d7806f22321ebc9758b7f078e121a0bfc17f01ce4cc45a3417f82fe06ec15f806f09c608741f186b2843b039c9988b3882ff2f240bf8bba8377007c0738181a6622d22073c4c3111e4ddc261841501ce007c05d8bcb266a5082073c18126a20364073841501fe007c05d888f112e1f8c0dd814b035e02dc10e8cb700ea142408a421d888a521a0ddc415003e087466940e781ce007c20a8cd281cf060400f80e7037602045478bcb082b10540c041bb81ce01bc0c0801f121a2ad493682bf14f1039e0c0801f07de039c0dd96f72f4a2ad2073c405017616bc07397190cfe3d2a073c3f5017615b400f8bcb1982039cb7c467f817615b44e6888f11361ccca4e45bb82960872261d7b301750e261cf8248836f213c0db41818712060405d872721022eea1c4c15f017615b450081a88303007c64e8cd302ff3aac05d413f9d563272073c88f26ee5c4ca9e40e587e65e9200fc01f01ce02ec09f815502fe2acc5a3856d01ca27320bfcab7017504fe09f801e82db212cbf9415ba1623f4a00fc01f179202ec39e9817003e039c53c80bb0a062f02073c0bb02da15b4073806f02b6007c2cd96a3179105b6073806f003e056c07f8b0f030205b45dd40e781ce54f20adc0e7027f54f403780bb10965fd2073c1550296007c05d80e702b60e2409f856d098605fc9bb888f280216645e044c382aa039c1c4813f017630c42b6815b098626749f783d507de237cbfa806e89870e240d5815501ce04fc05d8c310986166464a89ad2985130e1c4815501ce04fc0a58d35017504fe00f80bb161e251c4a2940d02ea04fa1c4c3cf02aa0e2400f8b0f082f02045a34389817615b4073815b140103a6425840c81cf039c0aa80e9168e50f405d413f967253e45a340e981d2039c0a59233017503a60738155003e02ec587856d01d2500444593390ebe007ca208bc881d3166c05d40e7803e04fc073937f00dd039e05d801f02aa04fc587856d12d20f5407480e702960f3ca068bc10b3250044479377071254645dd43898176007c5e08599079e604cb7b81bb131601ac03c8bbf0aee5b04a84838918e20ddc6e940e9803e074c0e8896501d20f841ea84c281cf007c07383d5082e074c0e8896507c2130e356806e882f03640a88159003e02ec20b813f87d21aca073c0d902a205640aa80bb01d204fc4a38b3701ce2d0461b8b3e827f04fc0ac815101b2007c05d841792d22ee40738bc3186e2f0209fc0bb0ada0364bdb80fb0247222c4e640e982aa007c05d894512ca22144dd401f8176007c928875f01d215b44e6888b2672048c09f9721268a06fc01096cd07aa265caf689ae827f048c0a580bb01d215b44e6888f26ee056c0bf4123817603a42b6801f0ef61d7c2d781a9034e0f0c3f6872d0a7649ec2ab9721037a06fc09f812320ce105c3d440e9803e503c07484c3275e3282261c01f01d2069c065940f0176251c4a28b3f27ee55f459b972101b230dc5a040e9803e) (q (ReplayFast.packedGroup 6 0x1a3e1e8868f02ba02846cf875f0e7a5144680468f8362022c034801f024e54f40d5804109262e744508d8900ea3674a21868f0d02388a450c5111b3a1a3ca4392650d023c7a1e8c3d1080a365c1fc8da890cb3d3c3c88f4287a322f426388a11ace0f1c45f8dab10ca007c6d487af2d0e30641e883ff239d23163d793a0917b359c68688bd117e1fbc6d548a19142359a460c15f2ce122fe3bd87ab1ace21e4432801888130f1420448659a1a359c43288bd98325e346d44865951e359c1e48d0d098e0f5c131977310ca1ebc235446d87ae11b2432cdab10ca359a3c0c21f0f02224ec3d87ae8f03059c9b480e90f021e9210fc21f0926306210fc5af043e224c20281650f5d22ae074815291271014c3d87aa90e713b491285492d2521be16282d890cf3a3c1408e9e8d6300d47e644c9a53a55fa010d5070041098626490431f8609f480341818f3e01a4b9286b104c10046008818090c70044ae242d780220b5a42fc0112af50be600882f8907b0044ad348398022350a414c0112af9209e0088f6e902f0044437481580224f1a409c0112d39203e00893f68fef0044b7a436580220d923f8c01128c11fb600896cc8f87004447947bf802255ba3c2c0112819054e00881528f0300449a4477f80224c623bcc01126c9126e008849a8eeb004492245ed802217b2011c01100450e4e39e875f07960e4a129c253269a542cad2476d875228623aad657252d1d3e3a790d704da45123a7c28704ea423239fc2671c591aee03493ed003d194622d86508abb00442ae805f24ba008a359cf6b206e0d847e046ad9e6a3daa351d74b1f4a2b7a33fc7af0d8d136663d8e9709b219fa283c507202d1a5e008908689b30d6426c467f9d523a0a266c7c709991936015820b2cc513461ea806909a2007a2f5c5eb219a3acc14590de8bd717ac40b91ea8bd70a1c2f544d189a218be7e9826d200117ae1428f028a5f14bc66245e5a56640122efc359206d175e23088088aa33e9c8ca8359238515168a88edb04d2447a29ece851f2514ae1aa9022843f087c60f44d9a14a453a242c4d9090a14ac27684f71b2d14aeb5884d995f6136427a84f915e5136657d8af10a1a363a242cda315fa140c6c84439a52e4b6a1e6d12d238a09dc77542e7806a4182074c2e701d20f345054417a54a5d1a1e6c2e701d25fe44a683cd039a074cbc1859b0e661214b5d40e9882e13640d280e90bd617641e8801f0e6e10e226dc59b0ad65a8a26cc5eb0bb213640d387371e1113662f585d92b0910e60e881cd283619a4382843884df40047e9826f1d49105e1e684d927de0f540e881cd078e105a26cc43727de0f541e3840d109a4cc49ac97b312c1130e1328f8c890b60dc812444585de0384076840e882f21cc2cd97c72cee19d417582b281d30b9c1e683c70b5e105c07484850f5611141ee83e113bd11161e384450e9e007a222c59b088912162cd81d103a610dcb4483d107aa007c222c1b506121514c1f40e9879a105c1e3859b03a2074c4ea83dd01d210dcb4483d107fa007c2638163006a5352074c9d507ba0f341e380e914b1105e17383cd078e16bc2f381d1039e17840e9844512fa275452d84170f561b041ef986707a22a3c00f922b098d111617383cd03a2074c222896b14b6277cbe98a8f138511161e385af0bce07440e785e10bb20bf422287ab0d82619c1e8801f0d1619ec8a6910905aa4842222c3c70b3607440e98a5b086e5a241e883d5003e60fc33d856d088a5b92239c3df270a2492222d6ff127d10ee0b58390887307340e9841b9fa6409c1ab9078882f07440e98a5b14b10f3620b81d303a20f3420d843914b625e221cc1d103a61da41e083d505d2292221bc7692cb9106e1738a03082f049c2f581cd0bb2074c39b94fc879b0f3420b85c125e21c3c17387a6883304fc090812f1345105e1738416879b0b9c1e684179406293c20c82e7082e280a20cc3e107b625e454789e8882f28b4b5b8a48879b07440e68127056615d42f385d90b7e5a1498b43ab83a20734a539529003d0ace159920f003d0b9e1e793ef00d2007c2f581d1039a074c1d5920f05ce106cac4891285cf01a4173801e875701a400f841d05cf0f2c034801f03a2073486691391986099420c86a283ef462c00f40d381a6007a0dcc74505cd06de4249377108a4ce407d93f325c24f320d9c1b7112d03b6422884d01f64d64c3b81b8804356dc939804301cd00661e8801e80230084239844528560044c08853d0032281449682e50ed2294a00cc01130221d74222859b00321a5c4944019ab9215dc21b95db004211cc48e89f9129e5f5c4478445086e1212008c021086e576c00880192b9215dc04c81b308e607dc48e89f901da253a0fbc4372bb600842228011003257242bb809903660afc4a08973121603b61e6976a804342f40fb81b30f0a1a5421c80210876533c0768473088a50ac1d5808112e6260c4b684fb082d07de0d98439004210eca6780ed01fe11cc222855112dd06ce0d981f708e6111401084372bb65724a1585572e420eac040894112e622fc4bf41f783ee00820d9c4372bb650ac23987af0986572421b80110bbe175c00c85670aee02640d9864d0a5648048fa8e7109b638ac23086951242283c50d831307d9130e23987af0bae17943448a0513fa2824a0890bd0a55) (ReplayFast.packedGroup 6 0x40dc26a9018807700ec87795d29067126c1e047d786fa0e6a2b4d02b1fa5040e8068e9b02063c6a280c50115be14141e845018a06140457044f5824e1f5c0b685690a1a13d454247d78fae357c27c8ade8faf143427a8adc8ad315a427c846c8ad3049c608816d1abd11b60938a8702da2b7a180d5b92bb61c8c4b142a5854a0c0401a438d9b8e370c1aa8dd086c7253c2e9829a860302ac1528857128a19bc2e985e32a1e1cdc29d41d7a24e46ec13b8ee482db05b42b496ff0fae0064236812707860afc63a81d7060236b41fe838d1a1e0cfc1ee89ef106e0d8a180c0190ad2049c3eb82bf18ea0c040b696ff07860f843af844508150e3679c874d071a5a223ebc16d08da0e5c3eb456988da05b400c856905de0c043eb8397057e311a3ebc16d185211b23c3c6690dcf06943594569878621442b4801908da05b420281270dce1e1c3d483fd1e721d345bf86eb141a0eb41c6478782da11b41e18851274220cc1e182bf161603b468b46e7880a224c9d082bf1b5d15a600c846d02da10143658309112620cc2b48397207115a6202833d202d11b6236883302d911b623681270ad234fcbc68cda8ad311b41e182bf15aa03b466f4445908a211c07d933926264caca17416d824e05b422283dd057e343a222c16d088a049c0b682e91731111609383c31ea610342c7884726260ba400c923d1b3105b63738445057e0f0c2b483dd02da345a373c4452f66222c43897bd02960afc2b483dd07aa16ac3b486e72fb63ce425386951a1200642cb892f093a0f04b47834b2b8e33e2373c44507865ecc44b884f082611b437384c706120062373c405024e2312222c3c3057e00642228ba10f0e1a045c54445880a0afc00c846d16ce049c1e18f3927421b9c5ac8b9307ba11123c3c59b07c223922dad2970c161a422b4c3c30ada0574a74446d803215a423683c312b616d407497c502da51f45d0456992b60f641e1840d108a03ecb3080d902c653ac2b487870b6a2324a9f8d930fae340a464cc672a7e35da3c3c3c312b616d40b183d90f0e54fc6ce47878786058c1ec81b488db11b41e18787119216140b196ff037511b64ad83d90f0e10244269359078616d44d0846d2f662d624d0c95b078616d4be28a728f0f0f0c4ad85b50f0d256eb43816307b2049ca9f8d9883b30764426483b82b21fb4414806310711dde2cd80190b5a0f0cbd9888d26261ddc8958034871b05ac1c68391072e266a34cc0d3152118e62f88617042618fa2a2d10b0a8a09dc76546378d3218dc36d86388f7f181c38a47218bea118460944eb9dba3a1c1ac8f0687df3e6c8a98359232107ee0fd8b1f07de11645cf41fb89d610140fd83ef1eae2e7a275cb5716e65e345ce40ed87ba036c0768d3087df0fbc5b980b11d7d0fc605884c687df0fc45238b1f098e0f3c5ab83e900d2518c94683ef0796472a1f8c3f10ef613ac034928d079e256c390885f163d1c862cd883a87e31dec275859b2b621c845c4806914e202f4a31928d12b60fc45ab83e51df61fc43df4721a44e2c7a058c77b01621e021fccc49027e05cc0de815102b202a49258063004502c61fc816b01d251f4b7e95db0c1e15e40aa95b9194a1c844d085ad016252124d0d30b13425bf439685af04c6136c9908c1e934316bc1e3826287f30fe45b984db17390fe62d7840503f5098e6ac83f91ad9008613180208e4f098c393443984c64ac21bcc26308710be61318378803f0be400f473584c61cd241fc83f003d0d1e1a3801e80d301a400f438584c60e124cec263290d266e131966a9333098ca83499784c652b24cac2632559260e13196468127098c04946ed84c61bb212fc25f003d1d0e3a1801e830b098c0c249819336007a3fac7f5003d25fe13197c892f3098c622497784c64b724bac26322bd25ce131946a8607098c1814815902a007a4b7c2632d5525b6131928292d7098c99b496984c65fc24b3c2632239259613192da818f098c063496384c632aa0f0c26303c1257e5c7801e92a3098cc2948b584c622d24a7c263297d253666c801e928f098c551494584c653124a1c263304925061319524927f524400f493ba57a007a499ca07003d24be131925e925b098cadd492584c65d6a490c26314992476b74801e921f098c6fa490d84c65922485c2632ca923ce131944a91d3098c93548e184c656da46fc2632a4d237613190b691b7098c90d48d984c64b22469c26325d5232e131927083d3098c0f4466f84c619ba45fc26324390abe157801e85470a8c00f41dd83ba007a45ec26325110a7e14f801e852f0a5c00f42a18542007a152c2a5003d0aa6154801e853b0a7400f40d581aa007a14cc299003d0a5614a801e851f0a3c00f42938526007a148c291003d033e067801e83c7098c0f1433384c60cca19ac26306691a16342801e86530ca400f43238646007a348c2630d210aee15d801e856b0ad400f41df83be007a343c687003d0ac6158801e8d17098c345419f84c6067a190c321003d0336066801e914329b4569478189d60f44347c7a70b8113ae1e8808b09d62c1c4978af50142204c54444eb87a213ac3478781163e256c40947818f0257fa347c68f14aa204c60f468f81161a3c6108c0b00d2007c97884e502f21cccab388d28d1f01a409f9825102513ae1e892f103621a3c1e8849309d5)))) (q (q (ReplayFast.packedGroup 6 0x10bc76b44bd8d4a12f22c1c3e90b05161607295211d8d160eb77888b2b5a16142c188a081c715b407197b28e43412483a82871fa51b2605595b48d2702ccabc82b28d0b054441e43718e8e0dc231ac69507d916f60d481ab008224822bec1b3125115161ff81c08a2f1664c21446f864620fa0d6c4f303590c6e108831a88335bac1584403805a1c821bcc37900310e460e7854484bf1a1412f42b599120ad21b9c96700310db64b28018862f56d403442b1aa520ac218ac37b2a1905262b8814886170844a3f408b811653da0dac3c903690c16132831685f30384352836c850b0f847d541e1838a1a4c0f095ff0b5e0a14997830505f22a2a182c63514f646f45414285838a1a4c0f095ff0b5e0c2c14280a105ca22d2142c305050a46f458c430585ca0c12185c75f038a16f434981e12bfe1e5c1858bdb16420f7c17d83c710b90c2e0e286930b7a1e5caff81e112660c54a7f830a862b4c345ac430ba1f228fc51e892485f324cc2ce83e1127224d418a932e838b0714402941d080a1dec17c8373024e169c2d783c706160f8405080f90676023c7a1430ba83e0f1c1b9859d038a201405981d1283a10143bd82f9024e169c2ba8bbd0b2e023c3b583b72bde561c0ac830b12425c54457839f134e007c1c8873908061cb498883df08322f6a201c12729f90c2e2d381c5100a02cc2cb876b2bde0edc5de8575078e0dcc2ce875f080a049c185965b12261d6c1d282bb05d60c8c237841286170f1c3969589267a23bc427841305d60aee8d582ba838b5074202877b05f20dcc09381c5077a0efc1ea840306ea0c2c364857d15161d7c44383c71b9a13fc60a8517234915f6364830b080a1dec17c8127038a0ef420183bf06ea50742d783c7197224e449a881d265e15f4a1194a10dee145c38781ab2d022dea364c30b080a1dec17c8127038a0ef41ea83730b5e2f6c4ed89d90b3a0c5424982848617049c0e283bd07aa26c20e2c5af06e6071405084050ef60be4364859d283e0c2c5e846c9a37a0dca20cc5af060a0a120e2c1272662071219dd09f15fe5f7454541c5ad661d74a0e84050ef60be42d7833b0a2e147407c81c5213e3c4417d828517b634243198cf8867710143bd82f9283a16bc1b984192d661d74093833b038a427c36482fb050a2f6c684815d2f6e3de448246c981f2427c1e38f36867710143bd82f9283a16bc1b984192d661dac2ca875d024e114c36484df0d2a1bac3c182b311ea073498987f7247a0cea364c4532fc65b6c3fb833b133a039c30695288677205415981df0676316434a89c488330f841ef828527762f6a0e2d32f15fe2a2c0e28ac485f3049c2d38c49027e19cc3c98a8f01a6148c473841913460be41cf89ad195e17442e986c9067526c6b5b8372935b049c2d388db241e4a5c34849a18bb207342f38691241d0dcea0f8941177a0dca4a0d41d0ce50dce45a83df12660dcc97d8b1886e724cc2d783e1164a0dcc9f44933946628c45c58c0d124b0f1c40e48b58b5e0a14681863517a5221ea0f879690f35bbc67c47979aee16743398c0307c2288450e85af062a124c9f4467383c2312409f8041283e049c2d3857525e2145c381870f01d21fc433980d71076023c49982b31fbe59f2339c127019e02ac49282b28adf01d433941e183c215bc093887883c3049c03487a326f207822b7c56f0f2e20d46b84797827e31242b78a0b0fe20f54a0f8d511ab61d7c97885171ac63734676456f8ade31240a5941f024e1e5c2e093310f3a2ddc6a9873300ea12945478d248f2f312409f8041283e049c97893310a2e03a43f883d5286a23d447c886910ee221c3cb92fb16d9221e97d8b6e8f2f1e5c4ae80cf1052036479d8ce28adf04fc62489190fe20f54571941f15b215bc2e0879d2e722b92437ce411c5d1efea94870500dd07160ae81c48f730f247a7466b8cd6329c5884077989a01da081c1030f7239e40888f108f73042cc1a4725928a23a4c044445a46a45cc8cd43158ebe0f1c18a84452fe91c6e06a81dd05750c162b98b25060a2f4a213ca8d04ba2c2a142d327162109ee142842704fe09ea142c427200e0a147de45899c2238541048e0e867718343df42418482049419d454581520184011453d9282002c4d840b99282002c87b95b5136e5bc43928723136626b409380b907820e7c1fe87a886730b6475d4141850636e46da8dbb10de36f205cc96712f2162438d85450672259c95789790e36444421881cb116a26cc11c8223040e250401e802511be14f488b8e5721e2460c0a080a508c2014430b85f513421ee405c8343112a0944443458993720a0c2c449b99d9209ac78149b7936625e42108967136b3a9483a8283202d26ce4a0800b12f2259c70e89b1a1ee56d24d7c7190b221c4a4d6d2af2bb5268645a8207128200f495789790e36395c8bc90f123060144a1385f508c202e238dc941007a37ec46f8e81004a002c45a92af1da210c476a85fb2de2178c38d87251d96072c0a08ecd0472088c7698eb51342014430b95b51d7a19741279432935708dca5549a1a7624abc6fd82d91da1061e302818692b7200c85c43579bde0d5c6f048e58762165a464d03f1d360a147e448518efe0962423c10d017d019e0339580908b049c2d587a91b89051e0a383a7037d07fe1bb81fe906f3efcb328f7a89ab) (q (ReplayFast.packedGroup 6 0xb421885f1038e185c02882d903d207d414f8ec104ea1974168824f1dbe3b841d383411db10a7e0e4825100a2084c230802d1c3a09dc8b483f510b6465c3e6912500fa0f3407f82558116251a128ce1d0d5e094413b828b22460a7c89042519c3a1abc7718ec1053e09d446f41e990222224405885508c2216433e86388393387435791291dce09cc05291a9309a0a7c6fe91b3004e10c42fa825523864f9411090fb0392202c42a87b28393014430b81c903ea22541b5825103d246541a0c341068650ca12ac27323520a7c8d985f50e5a105c4b781e31faa3e9c2a885d10012110412a885306d64a740fa820121f5105e23084310392081c11090fb0c2e0fd4320872f0f66214c94e85cf04a222521fac461114a22a442a87cb10b202f4b2643f38bea17cc2f891f887db1754ac343e584e640021f1c87709950f4e40e813e87870f0c53383c705e629d41e18a67050a29bc0f081fb158611cc53143c392020f0c409932e878701a41e58a7305e629d453183c311c64ce494f97a314ca0fd452e43c38e665d1a179c2f307861afc53343c385e6298c1ff8a73080a0f1c3998a8f14ca0e7c1eb91a3024e006453782ef0ad61f02179ca6314ba0bcc0348a672f1a29ca179ca6307860bbc1798a6703f61e7c4ab8a6f27423fd21e1ca5d14c61da45558a6707e629cc27183e314ca50b4a18971914de1a540fd856b07da29aa1c9c05700450a161e183932dfe0a146b943c387860f4cbe98a6487a705b499843c3a5be0e4e539943d07be298a0b6c16d151e00641e9843282db0f3c20b83e502da0e4c532875f0eed0e4e1f283c300320e4c57143c387ca105c1e184f1086905b60b6841707ca0f0c53f8a7d09e229720b6c41707ca05b45338c311591105e20b83e507865bfc23392df050a4c7a233c3e507865bfc20b859b263a136c56a441787a60f3c1f283c314fe4b7c9f396ff15920f5420b43d382da0f3c41283cf02da1d7c1f283c315c61ccc1e99440886b0f9453984db14cd10ce1f2839315150f9600c8127079e2b7c2368a8f15a20f6cb4b88fd109e32ccbec412387ca048c48d82bf1271048e6158123122e18bc481856d0b3e14b421989cd11163d7449c412387ca048c48d816d0c5e240c0d4814b24660f744884123824624f431789030ada01a44e6888d26265c6449889390e664ca2091c903122219bc49383e50c5e15b42cf852d08660fa4be188852f824e0447d87830d2a10d439f8122886b24c4317856d0b9a10c42e48433086a03649ae891f124613ec2cc96f9111a223c4348861096a12cc233846900f218f445287d10d0232b2337c3e50cde18bc1f2856d0b3e14b421984350eaa21c439f84ca8eab18bc44596f912451cfe0ae80fb11021df4bdb43e5921224e41f2893d0e7e500c481473f8c5e167c29684332f66222c7ae87ef122d0f9648889390c5e15ac48483e509b6246a1f2c62f0a5a10cc1fa89172d2a240c0af859f0e8a0f94a3694888c5f18bc49c466f81c22442317c62f127a24ac47f866f12121b9e09f8c4907fe1fc2317c62f123624ac3bd86bb83c21a3a317c9390c5e245c1fa89090cdf0284491462f925624e447f852d08663d5c249893d120615cca4c8813121116f611a83348b0f2384151429fa55e0a7a268c0cf0045121608685d705e6100a193c3cf064e06aa215c23f2155109676287971de50cc6466814512250cae2318c12864f01a4193832b0662518a210c49511aa11443c2432baa7a0cac193841f084a412402097152a4218bc0344327884253ec193442188420694a90858700d10dce437827906e51086a7d842088470ddcb1e442180d21084a908f810eaa0db2210c32b2ebe5484210856886e71cfc717432ba9f60cac193d521064d0caea7d952106560dca20ec39104910dce268842a86570dcca9086e6864f022c193806901771d7405d4327864e1084045806906e61e1a193c08b1d4e01a2045c327090a1074212842301150c9e242875b084a108c193832b066201a42de94630a5d16f6a788f3904a50c9e3ad842300d20c9c211875b090a0cc403496af27d912163ad842300d223d4242866f0f3e54749f644858d7e01a447a80ab090a2514a7885bd0e4a1c3caf589972ec51216034866f0f3e16f447a875b08461aeca7d84848d77107421181ed0cdf23d43ad84230f4601a435d80ab0cde2514b2f8596890b14a424288ae8f4716f438287a48b7b1e8c47a875b084601a4a8e85bd0d7523d6490806911ea518a490c0690eb6108c29748f58eb6108c03487050a5d237e8d482771dbd1d6ea9e892104421074212806911be1d6c93f92af0a6d1d6e47a841d084601a43ad83b89243108c03488db1fa923d621188f5065651640d548f588464b2c0d548ef837e44fc40748e79ff240fc1368fc891b7011c02181ae916b434c14391fc915f3f248308287207d152e7969617050e152a450d1db114209d4143908a9143450c13690d4910f38b413a8e388a97152c796485d806a41a241fd14923ce09b486d481d8fe2312240acd0b182e037c5ee474f8e9e581a3fbc68115cd1e5e1338ed28f27199c18b401b8036003406b476baa4224b40d7475d82fe1d7413f827904ce3eeca908e8c8ebb3fb4139826d1d1e54847de42559faa078c00682548b0b1614661475b91b6175490b4185830a002cbfd442fa2da) (ReplayFast.packedGroup 6 0x9cc7f641a7aaea401a0a0d4791d1d049e008806901160c9c05cc0b92086404413f8e9e817302e414588668173401c1418e948053174c45e4011879e069c14481410022006405c8339075a00a4a908f14805328e40148035807a19da014c0291471004614481e3046e069c0088019030a00a6a31836727c100460088365024e16e488c839e80230d941cf828903c608dc1118141034e03a400881270f5e1ea436587150b561e4435a87890d720af439591550bde077c309892f092a4bf401a82e7141a2174b5a8fe50bd207d40148c12857b03a405c861129260a54419414185120ab40f181a70282088c802903306020af414a43018512069c156835482830a2415681e3034e0044180823702820d56683801882830ab414a894507524abc0d288e51b9e05046ed430185120ab40d390052066006415ec1a514720a0c1d88db3125d0a9e2f29032828305046d842a5857a3c32144c019034e0d9409382a5054e0a246e38301034e0a9415382891b8e0eb42ae866906f23dc2144c2a506ca049c144838d06031ea41cf876907fa24bc1e0428986aa099415281a7074e0eb42ae830105110d5615281a71f7a3d9c1aa8361200640541d3855d060325d426c42a5824e1ea40d381a50cd20ec429641e38032078c0d38301054a0d5c4cc88e11c390d5e33483ad06ae12f2152c1a703c60c0415280b90cd10c060d28fef054f1acc356958b0ab90a267ff83611ec9071e106881a834f00640088c850e0a069c1808359051206940e34289854e321437c84d8838f3f0481981c7051236dc89544d9824e1ea481d94a4897b0ec449743599fde26640e341e386ca0e920d3cc850e0a0d940d381e3073e32140938b7f0f510c066428365024e1ea45bf839e83c7078ca0d82a5876225146e9859683c706941529032834f321419787050462069c0d296432256078a0d3d033054a069a153c3a70602069415383a906b20a94358852b25f90d667f7897904620a942a842a786021c14b5782a68603049c18087050f5d0c0609387af211e502c25e83a9074e0d9400881e3065e4f944b783590fae078c07f80351d622e9c18082d51fc912f6093879116c912162b697d487d719741854397ad4e355a1b8c0df0979065e78e8f210d9a3c7a0abc56b1252309c445888f112e162c438889b109e1d5c20985a3081901760b581552bb630a42bc947d1456055c1cb819700ba41421b2c1270f5216ac07480190ed205542bc947d11b90d661ac8e9704ee154219ec23112dd0ce680c85df1ed50c0601a941b2d6a41a474f8fe5255e61d440442f180d230ec1918cea84831bd412040118022006215ac83d10510a6e2fd84b10d0649f40014011879e0dc407482b5034a1ec41808a4306ca180414d82f1067a0ce4008848485370c041b285d305360ad2180c2b50f6206941e7837101d2049ca1285cd108a1ea43d789670de23ce41f5876d073e51f41804365856a1ec41b881a514860f3c07481270f521ebc99f83652dfa0e7a15ac371056a13ec4a880b912fe0d6426c89930506154437e95de856b0f3c15a86fd19090ad62e482b50b9b0f3c09395108b930f3c09387a90ed214b21b8c3cf0b72321437883a71e720dc4a52433d8e1608fc19e45b9824e1ea20fac30703e9019e03385648b3f009c423435986b23a0a1abc3571bcd121604597ae86731c2c8a541cb85d620340eb89b91e06072c1408f051df223cc1d480b91cfe3bf495785b90b3e0b2c77f88bd0c0e3c0477589ab04460ce470141d785d60a0c13f826923d6453405c9213090a011c1d681d6890b0a0c95791fb117a3f54303920b238a26ac1118e77090a44220e5c80d05d626e4781865b05023be405c92af1e0e3bfc2fc84310b72167c45e8607075a3c0476e861503961c7477585cf046e214c3d98e028b3f011c2cf45b992de167e1d684ea8abb0eb475343599dd20d6476c452d8b5624ba27dc23912d9030623180c089c702bc05482b4899740f48228e1b2082401c3f28f1688e70694152446d839a0744159446982da246423486e70b5e3a42234cadf15923aac571416d82da4cc423443e982b206a217cc3e905f111a61e18ae315ca05b448c8469035206ac25487f088d32b941e196c315c5050e2348143273511a63b483ff273615740e0446788ce1cb45708adf0ad611a4aed843d15b64284ad4888d10d24c4ca3d446988ce1cb43d78ae115be11a42368ac9274205b40d4446d8e8242844e5446987861cb456f859b2df5119eb7e873315be166c1e185732df62b8456f927b0a7e1a8c56c843d22fe16e217bd613086613ec54d4079807a365203bc07703c20bdc03c8aef00e62e0a220c043133910ee41f829f04ea0a1c84844358afe125424c855912c510ce62d8a9718ad109e33985af084d09b67338887050e09b4726407985ee470403c83c2884f0f0c74881e1084e272220bcf25020a3a92198c33116590f361e48ae286870114b8a4341a1861c3c866429fa90220fa128ceb91dee56bc77a424f8ed20edc3d4869c83eb3e2c284976083d320ac62841e3806a40720ebd19f06b23ed20b6c16d15c907261ce843b0749071e35781d71c3a07240e38dfd309a078c76082751dbd078e13b828b2241071e0e482511c3a1abc0e381e904ee438c11081e30ba24a8c9ab8f3083d33adc11081e326e63f520e3c1c904a2))) (q (ReplayFast.packedGroup 6 0xacc0a7c0b30b56522a042c011010a0aca033c3b1064602140088323004a0cb400d83b1106a1dec365869d0df20cdc385829f11421d3c008861506da196c103896b0a96130485786a71176229c654845b08c61174c11826d045243fa00dc011076220d435c83cf18ce019c1968323004a250c00d9823010a1a742a583370e16466c01c801111420db413685db02121fda042c5ab06f1019e00883cf18ce1ae41d88085094e1da403394a50d8e15542af874709c25ddc384907b048e485cad080090639019e008883507620f3c04282b308da319c35c80670abe1d2c3a3878f304217b432493da80cf02ac0c084a70d72319c2d5825900ce1384bbb8709128a091c125814f00ca1594996894c829f004410285d1193e132a033c6b90156096425385630b56154c2b0845500ce091c384872501330044180408580220acc0558039132a004403482b308da129c12f814f013217540429217129902162538c67010902663b484a70d72319c3bf879b0766021604c8023010a0e7a04cc0150132054e0a996c4829f004412f8769094e1ae4633846f0efe21443cd83b309aa3e7439b85dd2e0e1c24270919b08aa053c04c43cf80221ae41d880a9079e0c8c23682b307de25546f443ef894e0fcc19183ef048d0fce3b495e707fe5f821f7c25f0ed21ae42d586450c921dfc2f693610f365d8c1d992ab08aa4cfc2b2853312990f3e1d880a907825b6c06b43c180221c9a1d8c01105760ab419143af859203121d6c01107463b7c87a8e5b234e4694109810f095e2a621d4c5af01425e6467843a796163e7c546439380521e9a1c6c16103f5093e2fa824e820b4b4c40f87d50146130408280bf000255da18cc90b052d0c5e94283172569001616492a106320014ad1882e86db00448214367802210141cf877086c7057c17e93b4818f004406980c70256048409780d101d25abcacb86910e0a10843338665088e137c1e591391e9e47b42ed91df05b6130467943598022032c069808d129e1a741b1819e811b004406980e90ba60d6442b832f1fde4fb4008812b024204bc19785d310ae034c37787010c1610841e591391e9e47b42ed808d18790d661ac85d3019651d21acc0110b0a034a17bc2f708662a642848c648673004434e88d30bd50b4600884630da6139414882931d5e16dc863810f2332143c43f88b284c30044820424f8c2e534c31f42278022010c45e85d30d9202ea0bfc01102fd03ce0088f80814f00443c28151002653ca012c011055a09dc012971527d90096008833904ee0ccc1568041119a089c7c18039008a0094005899705a21c3c38586f904c21b2c12787a90b560d641ff80f306ce004424a843b0e9e2284136846307e6152c08480a718261fdc873435980360d621b3c769125d0d8e0088df084c31704339833902c216bc156879d084e0d8c9a0905906da0d9c008838d0e1e09821c6c0110b4e22841bcc0ab033d0db619c8d5b17de1cf43af8e4286cf0ce43ce85af0ce60d8c0b09341084e13b427f836704ba358cb5296bc86cf507c5f643638f3a07144e483c90d0232d21acd6a90f290ce601482d180221c82156c0110a5d0a9600893ec84ef00441304265802250520ebc3d70811072678882a51e1d0696282850307a1051e052859e8033116c9c440118392004400c814704ca0694137414783ae0b4400c8147039200449578951055a3e547068faf1f6617d413b8e872a4211cc7da427784ee02947da84ad1f621c1ca3142ad8032072400882ad0b49075e00c833906b2069415681d686b30ce41688019039200447ca88411f350ce61688019039200441b181a51f2a130c7cd42d18296099600c801104ca14fc957856884cb00640e4801112ce16920a3c01120720ce48d7814700d2107c13241478672051c09591af01a609960e48011200209947e94147828e0db41d2426584ca405a0adc03901520e4a0a3c33906ce46bc1ac801105a2051c0ad42d186da0e740c58193067246bc01c8359039200448008fd302b6377c1bb837506f61cec7f590530aca026c168845b08f6113423c906f2c1a419c79284f5075d0db619c91af0392004411e9001202e3f4c132801886cf00441ac8339235e15a21b2c12b06650ce619c80111d490d8e0e4801111ae00621acc3390022069475243398032004405b8339039209ba19ec2db25a613049e285ca8673613405b803d003219dc0eb42a7846e5a6a0e4c1c900310a561ac920d24161b448c341c9879e0a54333836d03910a5614a853d128a0ec42cb83ad054e06941c642a78022153214ac3cf03930eb40e4833903920d9414a818512fe22fc0d282a7052a4abc008984d11b246fc8da91c51e823bac9ab8e5e83930d9414a81850392069419e81d7802226d20e4c365052a06141d6801103920d8c27541c986ca0a544d583ad075200440eb83ef250208c41d2949703910d9600883ad08350d66c0e918d0d9a1b6c8c74047808e52321abc02b2c890d562de82a2864f17642f3868908d90c5e2aa94a2860307dc3f681a8857b199c34542898e0e1c142e141cb839610ba139d0cf1c3d07d690292010db646020f1c1d11341069e11b8982824f049c36e842c824f476436d9164811710947c88f988053049c0d380ab011601a4008879304c2010c0148316834f022c0348011017505060a081a704fe) (q (ReplayFast.packedGroup 6 0x440c378870902ce44147d09100809b004488386cb2a221be419b83332206441488086150cb60cf426090e50d4e0a4445c83951d7100ee0088001007e006c41a877b0d960db4033803b0df21e7c19b804d029a3cbc882910106f20cf414890e4829b16acb1896330e9a18ac0a68a2b184905362bc944c807700442d591072c4a58c402d963324921e64388874d0c560e2c1be83870aca3e740c7803a80cf004441a82bb010a01a401c8001007e006c0f5814d1e5e019c875414d9e7258c2033c01100d6014c16782cb220a47341fe963080a7310c5488c3b188e042c15f97e5174a223ca428c3526ee1c7c5934001802200fc3bd86cb06da019c0a682bb010a00e40f582570002014c822400180223d3479b865b0c32097c164800083d7004415d808500d20acc055846d007e006c35c82051e2e4d8c19d82bf174a29dc06f8bae829b00440f5803f0ef61b2c1b6824d029a43347a7825923ca1bec19c861723be41f477c94f130ba44e20a6c011049a07ac01f801b106a1dec365836d0df21e7c19b804d0602185c12b814d1e9a477483e82510522617489b414d8022196c0298f47029a39ec1488f3305aa310c54885091a39095e0088f2900a64322033c067049a095c37c8011106a093412b803f00361dec365836d009a01a419b8301041a0d0479490c9067a0d1484482911d5d0c060088f4923c647641a2833d1de60a44899425780220eba126c011007e006c3bd86cb06da1c2c38686f523da3d3c8ef804d068a0cf41d8406780ce0934378801100ce093438482bb010a07ac01f877b0d960db40b3825721362de48b591650bfa0c7425595e122c5095e00882091e5243247d090c2849b004444e916c82cf004415d803908da00fc00d83010889019e00895cb22ce0824862403f8022006c01f825703d60eb40b382bb09c6019c1964167802200fc12b83ad03d6006c0268069079e015c1f3924f0e16059c859806f0ed209344e343e7802243348d6820d309647947d6836123de4ae47d143cf802207acaa7870b2c6a43321d6c01103d61ae41d686f90dea0ebea1d90cc875b00441d64257802200fc00d82570d72581488386f9075b0aecb40832c84af004401f801b04ae0aec2718067065a3724ab44257802200fc00d804d04ae01a4927870b02ce01bc0578769075a0044034954f216637a4126d4770739059e008870b02ce0f3caa7403f8022006c365836d006609340268069007e095c927870b075e059c1e7907f220a44048818e3d08c6122a1e7c0a92c724a8c981957108a61654a3b43af80220db4037876906f20eb6b1c94772fc10de6008907f220a44041e78eb884af0044883963900c243a4bb189c700dd0136199879f2e4900fe008824d006620d43bd86cb06da00fc02684e50e1e1c341a091ed1cd6479461787ff100e226444483af299618e2026c011007e0934019801b0ef61b2c1b683f30e160fbc12b865b009a031416a83ad068238cc862908908c60a441bc43ad8022196c06282d5075a391414883e6875b00442fe865b018a0b5403481eb185e22dc93787ff06d622641d7840522620a441d696372bad101627684e70c990fce00890cd23da477c735865b0ec605341d8d13905223be212bc011007e0934019877b0d960db41d8956d052212fc1f783af117622e43db881904ae44c484491332abe39121f7c011219247748f1955f1cd10ec6008803f049a00cc3bd86cb06da01bcb0d84bf05a20ec43ff889907ce0ebc8ee955f23c50ebe32d83ae87cf00447348e631bfe0f3e32d814c876300442fe95f52bfa37fa168c011068238cc86482d1218900fe008824d0066006c41a836d007e0d0486690c909ca0bdc385845b02ce43141bcc5b7222900fe0088057049a00cc00d86cb06da0de43878dd723da01bc77c865b2c3657dc2899221007e171a1bcc01100ae07ac126803300361dec365836d06f247748ef865b0c321c2c0b3806f1de2586cafa84bf0ffe226435343798022015c126803300360de4385816700de25544e341678b565a04aa196bf18e615fc226849102ce11d43c793e686f30044365836d23da1c4432d814d1df25a0414895432d7e31ccc33857f22b2191c0b389890efe5022126c0110066006c1b686b90df21bd437d9605219a0ce48f291df220e557c735968100ae586c03740338066093435c940301f10936008824d09c60aec042801b0ef61b2c1b6806706f2255407c9763097e013482280110cb6186412f86a71c9e37b445d43af8c321a9a126c0110566006c1264067802211b46eb96811bd25afc38a91590c8e019a019c0110566006c019824d80aa58e41f397e080ab00447ee403380220aec00d8c73106a021403482b3049a1dec1b683790bfa0ebc019916b1c9e22dc1b583a3127500ce00885fd0d960ec473482c904be0c746218a91164e00cc02a8503029612121d8c0110d96014412f9044875f004415d82b308da1ae407c956d07fe0024477437980221dec36590cd213638cc028825f21921bdc3c890c32182044c162869884bf196c1d74033802239a4705865b0c3200cc12f86a8865b004493a431d8cb61864341889f0d510c0600896ce80031aa4000825f92b622ea12cc01123da3d3c883805380a659a2114c011209108161ff88268303004484d91670916393a033c77f26c1006e008801b00ce) (ReplayFast.packedGroup 6 0x236a2cfc0110ed5165600887be8b0b00449ce43bd80220ef20fbc01103ed00860088020886f004421b4579802242a21d5c011075515a6008885e8ac700447c3455f80221a7a2aec0112c550d1e00883468aab0044a984553802255a22a8c0110ee51536008963681930044064454b802231fa29ec0112b1d14be008954c8a5b0044962452b8022432a287c011130113ee008934c8833004420c40e78022039a27ac0112ca513ae0088a1289cf00447c444e38022257a270c01119050aee00882ba89bf0044b8644d980224fba26ac0112e09132e008971089870044baf44bd8022597a256c0112ca1122e00895d4856300441584487802252da242c011266111ee008877488f3004475c447580223bca239c011220511be00890c488cb0044776445380223bba223c0111e89111600891c8887700448eb443380223982217c011225d10b60089162884f004481e44258022474a210c01121fd107e00891d0881300448ea4405802247721f9c0111cd10f9e00891e2879f004477b43bf802247b21ddc0111e990ee600890448763004486643af80224222037c01100dd0eb60088fc28567004415943a780223db21d1c0111ba906ae00881aa835300440d4439d80220eea1cac01123b10e3e0088e64871700448b343878022411a1bcc01122c90d5e0089100868b00446ff433d80223a5219dc0111cc50ce60088f2e866f004471e432b8022401a18ec0111c350c6e00890288603004476742f58022393a171c0111e910b460088e7a859f00441df42cb80220ee2163c011226d0b06008913085570044799428380223fca13ec0112265097e008913884b30044887425780223912129c0111c0d09460088f16849b004477c42258022477a10ec01123c90816008910683e700448d641ed802239aa0f5c01123dd072e0088f4e835f00448b6418f8022473a0c0c27d06d901a60088584805300a40088069079641220b3c28104390536008903e8213004447340e5802253f205dc0110175030e37c8e08818300441ce8252810b00440d7407b8c2e200c3db81f30f6901e600885a080cf042c18d404d92ae20d42d7867302da07841d3816c80771de43d4401b8002073435c801b009a00ec07c88f3015e0774407939a80770044365883500021ad435c801b040e08a437886f70f220134949803b06da019c7a391d91de20a0ca3391a504464402033c01100024a4c1b6806700f63ae473d8ef300f2540c11b88111bfe22248cb407b8022081c35c883506da0a0c257960900f62e8c432407b80220aac16590fc80cf0004949822300ce01e60088ede80cf00441b6800104461ae441a84af2c123cf400882cb234500ee008836d22ce45948b08ecf095e00ec79b806721d608940608e4e80cf0b74b04403b80220db42f88ecf22ca533401d90eb1c9e54c4013832a80a700440f6404d802208a43c88789077900fe008986a80370044000801b00d21e7c0e5945901c9006e35c801b007e581401d804d0022014c10d959e80a70044029820f220e1bc48814053802239ac3788e64809b00448b690eb1c9e1bc4ac9403f8022006c35c86b5000200fc37886f70f22401c130821b0422014c02682f508d2019c61a936280cf004479782251c0d014e00882110ec2014c1128f2e80a70044085903e809b07345628ab90c760afc55d8a7b00f2070ca4288270aae1584ae78498807f004400d86b90d6a000441a916d1e9e00fc02691e50de6477c0858ac1157e13a455e404d8022086c1088e6b044a441a00dc01b045100fe00882c7220e4e8472e401b80221ae435a8001106a0db437886f70f22006cb0280f9007e5164c35403f802200ec07c9531152a2a449f383a523460e3c1eb8a928077004402b96812c36039a00dc0110036121c3b09459044a0b0461d8c41188613dc8b28f4722024764898830730bd006e0088a95153e2a4415f8a77290a30d41d18a9307ae468a000c011106a1dec1b6801b007e0004114879f00760aec042804d0de255a406a81ea809b004441a836d0ef6006c01f800104521e7c01d804d00a63cdc70382150022158c0648a95153e0afc53b4053802220d400d803f000208a43cf836d0ef600ec02682bb010a014c734916b009e0854083869900f62a5454d82cb3075014e008836d106a006c01f800104521e7c3bd803b009a17f415d80850d96196c03387152ad2014cafe87ff1002226441686570302459c22d86152a921492029c0111c9e0b3c029406780221e7c3bd803b009a1b2c384876100ce393c73182cf1f422a44270832d08aa58b2033c65b009e019c937869900f62a5454f8a9b0b3a0b3c1718573307d019e1968f392c9d0136008909b1e5238cc8648107059e2a445628ab92ad20cb415f964f186a29ea01dc0110d96544437c8337066600ec1a08f2921920cf426082d1211100ee0088333009a00ec7348e071cc6196c30a833d09823914353829111720e546ff403b80220ccc10c9193100e222401d8f4d1e8e118c654403b80220864199804f00ce00ec8ee40678666464c40388890f7a1ffc44c821905d6196c30a919919521aa4353859d08ca0b8c06f8a95307e2a6a026c0110bfa3d248f191d90cb60cf489982911de6030c2579418807704241ab400180360534008803b000200fc00d88350ef60db4883907f1e5e1e7c02690eb042e))))) (q (q (q (ReplayFast.packedGroup 6 0x2bac15bc2fb057106ce0a184d907a6066c07685bb15da1fbc17d97b3036634a2076c05d099a050c67d8cf70b7633e202ec0290d9613d422a84a9098a0adc0cd856d01da017467886350cfd01760a184c5056e066c2b6805d08aa27c49a7884d26b25e0457340ed8286131415b819b09ea115425480ed07aa0ffc208835115010ade02e8143098a13d407682b707aa0ffc5e88c03146e4d3a15bc4f500ba050c26282b701da121c19f83d317a2300c3a08362898b0adc27a861107fe0f4c22a861109ea0ffc9f38a6900ba050c5a783d7033613145c0461181da328c58b457981b2209a15bc43709e906d6074856880bb01740768be1036a27942b441b5836a066c0a1805d056e2b2a0dac05d01da2f844f286e709e903b602e814301da0afc69440ed828603b40da968715d906d60a183d902c606d448e40ed89ea050c2bc80ed0c22066c0b28acf169d18460768fa9028503b627a857900ba2d7c0b2819b028603b466a4579828601742bc8c930c22550451b8cd48c23050c649805d07b233522bcc94b028513d6266845509ea2bba22ac455123913d60148143099a13d40cd8161170615e46498cfa8af313340a184f5033611545138c05027e02dc40e80d3019e03546bc83d515de20a4282831301b21f8408c44f580521b2c2d787ab09e911563658143079219eca31836c80bb2a3c0a1805d099a301415f8d8c80bb050c22a82bf0286115402e87ef0af2066c30886cb131a2fec30cc67906d918461e381428af316bc1ed44558af2287c3a685ab0d961da479c83fd073a0d2c2ba95bd099605643f687c30aca115431240ed878e03b2254c4a9028515e601486cb1189133601484cd0ef6050c3d385de89eb177c0a144cd8ef6050c0f0857909e912a618982fd15750ae615c97b2871b00a40f0838c83e3324c67b41438052050c0cd84a91aa607c44fa81ab03521fc41ea943d1aa112a601481f10286066c3f78d191d56354204ec09d0a9252e20f8c0290286066c0f884cd09522b643ac97e5111603ec5f68611094e18c468c46118052050c0cd84a915b21d645f685f30a4a03743fd44cd8052050c0cd84a92e965f9444888c70b36353c0f88ad917da352467182ff0d42220c9c78d1883e300a46a984a915b22fb40a1819b19c613340f844a980522fb40408d50828700a46a4814317da05845b5825d1aa1050e0148d510286354c014816116d627d409f84a91039050e0148c49027e01044fa81428af3136c0cd41579a5a33ea077c5bb0a8e055c15f819b0ad601740778aef15761cf41ef87f281df03bc494888b267215e42be969719f515e6695841519a903be4948897109e15e40b9935101de03c43f680852dbe5b5420945e587be34822ddc5bb057e066c2b5805d0d724d8449487392a3516ee15f819b00ba0f6c7558be08afb0bec2be45478a8e055c27a819b0b762a043e38d2117a116ee15f84f48a8f13d415f8c0482af00a427a8547001e16ec0cd84f50a8e003c0ab454789ea151c0d8805c8b77020460245478052020409844f58336363450f84f51806151c2dd947d15d916ee2dd8879111516eebef8d768a8f300c5c0819b0bca35dcb7c888b0a8e33e227acd8d03360f1c2428b8109e22a3c694419b805235340cd85bb17fd066e014819b09ea0cfc0d88d851a9a12145be805d19ea0f6c693874111820d8c574800f07a10f6e01493a1094e1eba0cdc19b151e349a0cdc0291b0e35341ed80291b0e36140cd8d4c8b770afc6c244d1829606a2209c0d509a10fde01492c28263300c02ec52702622ffc02e8b172f66223c2dd81a880bb055c60289712dfa1cb41fb805d17c1055ea1e80290ef61332098c52702ae04c46c3819b07be33d20cdca15286a23f442785690822066c574413182ae121426d8a25144e28a45c185692f662bbc44b884f078e26140984157890a149c2f986110fde055a166c0290f5e08a200dc6f90035055e3bd8d2716be279c4f1859b2f66225c42783c70e665d142098131059a055a308c02906d60e7c2fac3c7063507160e287a68a4f00a4293868f1282078460245278bea0f1c0d585c10f3a4bc42938bfb131a034c2fcc68106d917d609f8c491282054497880e910c6149a2f9ca110bea35ec2fc8d810be61b9c5fe45f980521dec6a585f50d7635ea2facd7f0e6615ac4e6888f113617cc5fe94bd09c236022f9c0291a960afc6bf45ed80520202273c5ad214510a601483a50851122e37e86ff0bd90ec621984b106890dce273848b08c60dcc008418587620612101c3772576080a2f6c43b03da117c11241e78b42079a2f5d0731ffe40547f483eb20d90ec61ae835b1f6d061687083b106be3e32034c069030a01e21cbc029072e140c4a9433580520cd22f2c3e1109610422efc3c7045117761e3983a873700a41cd45dbaa9632a2053c577014d17661ee83e1057e345a0c0c07902cf17640b381810761059e0b394ba8bb306bc0b3918c8b9f19c40bf407f815e01fa008c0110bb5049e008812683c700440f141418022050205cc01101710c9e008832687d300441f4429f80220a7a045c011011511b6008846c86630044198437380220dca2e6c0112b850d0600883408b97004445745c98022232213dc01104f5171e008871a84db004413645bd80221ee22dcc0110d2516de00887608b4700449d445a18022) (q (ReplayFast.packedGroup 6 0x16bc05082bf0c210ba697885a701d229f40c78f3909961da49c941d987a6063e0c7801b036e0ff40ec83d50b5e112424983c30ae60ba417e83c70f410ba61748a7a83b30f5402682e9151106ee2bd800e836f312409f85a70aea17043c5878f243e20ea0c7c18f080211a20c7c5af0d3105661b58468824760a4007401b82462c2c0c7874d0036013449b8f3907fa014c243866d06920d2cade84cb02b21f0c01184572495063e0918b0b003624dc373862b078e2b54315801b09260f0c562804d160e19cc0af8a8b07ae30cc2c7883115ed048e00d804d160e18ac091818f15aa1d1456283cd238d063e547801b009a2c1c31a81b715fe1a6c0c78a8a836f07649a8862b003601345838123061206ec1e284930786102c0a581b715150766091801b009a2c1c49b862b037605440ac883d078a0c920ddcc490035048e00d893702462a2c0dd87390e8a0fe456a41bb82462a2c00d813f01aa24dc067882901b22bdc62483d307aa0134583919d0d0a2bfa0c7c0e11589048e00d862b009a2c1c3708ac480372c0c315812300360a14585401b82460f0c0c78a8b0d462c1c581862b0b360f1cb7f801b15aa058c0dd41238c56048c0bb82b70be9048e3518b070c56048c58583c70035048e0c78a8b0c5624d40918924831f18ac1e386a3160e18ac0ec8ad500360fec0eb8b0b1ac2063a0ecc62b160613c45859403158a0bcc0ec96ac8d4f12141e144f189e20a1200dd3a100363ce2351c6cb0ad2177c31546359ac218aa280c5010c62184428686348d43507c00742df8d0618fc16f84bc80ef124c03b42418e2a23cc0734029805209021b2c02906c900ee014803a86ab00a41aa43cd80520f320f4c02903d105b6014816c88d300a4234430f80520c3a233c02908cd1a7e01488928a0300a428042638052098a181c02906051a7601490588d3300a4748469380524d02347c0292c511a2e014930e8d1300a4b4846838052370233fc029278119f6014988a8cef00a4c4246738052314a337c029223112b601484ac8cd300a44ff465780523142326c02914050cce01483328c8f00a46ae46458052313a320c0291aa918fe0148bee8c7b00a46ad463b8052346a31ac0291ab118c60148d568c5f00a44fd462b80522b8a312c029159118460148ada8bf300a453f45f38052358a2dec0291ac916ee0148ce68b3f00a45f8459380522b722c5c0291abd15a601487ae8a9300a45d44547805231522a0c02916d9149e0148b7489eb00a45b844df80522d7226cc02916ed13360148b28874b00a41d244c580521eb225ec02919c912a60148c3a88ab00a46744435805233aa208c02915710f960148b4c87c700a45fb43c980522fca1d4c02917e90e9e0148bde873f00a45e7438980522fe21c3c02916290dce0148d7086c300a46914351805235b217cc0291ad10bbe0148cee857300a46b74169805235aa032c0291a3d0166014805900ca05a41c442b780520e7a147c4df240d09761f28ea4844f4abc15840798dfa01e20ebc0290f5102560f892af0182039411380948183371c1d1835d1bb902560d580c112c6148404a40c1a55e03940d5945f054a12f41db892e812b4abc0eb84fb01ca025490b83750182164c113c3b70b6a0a92060c1ab077a24bca7d84bc812b4abc072872909f61cac01481ab01d203041cf864b012a51f421a41f18a6a06a20ebc1d7070e0eb41b083a683af075c7e8835f1ec1075e1ae835b1ef5009687b80248337066ca318705038b0f2c114419b833606ce13b82270171066e05d859f02cb53ec13d41618a7607dc41d4077805201da0abc55f0e06387a048c091001d050e0148333051d04c61b98119892a003a07ed06f20ce117482e40e185f2163c07082f901fa4a642c587f90a920f8a07cc029038903bea4f800e81db1614381801080bb00a4676401b8dd6006a007c0f90286003c02e819b01da13344e68897109e03bc6028cfb05de075c15c8d2b25be2e0a077c143001e01740cd859b01da0f24266815680bb003c0cd805d0286166c07683c901de0f0460180f91a5a33e207cc00f00ba050c077819b0ada0d42040d463079217e202ec05d1b1201742668d8b01da10441e08c00801f03b402e84cd0286003c6c581650e6a07ec60081f10052003c02e80ed099a362c39a8c0101023622007c029099a03e46bc81611706363412e84cd02863014339800f0a4d03e607681432f3a1e74bc487350be6013407c8131028603742de40ed828603b408c83a901de300c08c8143075203bc15b8cf902860f740d943a982860adc08c819b01da01746008cf71aea0f742cc83c72e89046615b80ed00ba050c48e8119180207c60f88aea8233046448e804d01da0adc2d784cd075230140508d788753050cbce813119260ea208cc91d009a03b415b84cd028636346018d772f3a5ee40ae85f3213e33e4bed890509da0bec4cf85410fb61f9c9e68b3b02310ade01480ed056e16bc0b093e8856f03b402e82b718023624208c2bf02850ade15b81430b760d466518b80856f050c076805d099a151c6c540ed80ba133407683d507fe362c15b81b3090a2e0a15bc91d0ce506ce0a185dd033503b626c83d327ce0174266814301da2e0c0fd85bb170103b626c856909b20f4c0768143033613340d982b715dd06ce0a184d907a6066c076805d0366) (ReplayFast.packedGroup 6 0x1437d870f06da02a418e806f067e10ec10e824d040a0efc1fa8ca8813f0014142809f000902a600292810a5a00141108033066a243c3838010813f08d419a4001840e08841188235000207ca019c033000a02541fb4033812a0014019812f035500ce97882cc80630fdc002c1b3006200cca2f9463013e001446a86fd0c96242c0c04005806206cc019945f0a42001204fc5590b69022e24b800e806706cc018808b2d5e022c0d9803101da003c2908643006654bc008963f0301022e04581b300620014a3181b2800b1c0c002408b8036053418e8113065500ce008952f121500c605c8033056200c49428031001e00cc062808b0152038c23081428063027c018852128c5027e04f80c580660314a314143868a09a412b40e388a609a421740c58dfa141a04fc011044e00cea31809f006200cc0628521001e060494280ec818b04dc47987168067027c01887030065027e333803112d204dc37f89768063006c05c855112d20502015c49303f5001600d81af03da0604083844103950006000800500561c3c290819f013e091a015c0010e061bdc387803104ee0eb402a831d09d60984015818e80630004018851d013f003c942807f863a098423084268063000438780050e060db437b86cb259601fc22d809f00aa13ac01883b881530bd410b838a80ef09ac03b409f85ea0cdc1c782570be209ac1f5407f801e4a1429280e302b212fc32d852f00fe0bd412b82c92372210c135982e80ff1aac97c82d504b10016000870306da1bdc38782bb00fe001400d831d013e0caa018c65b00a200c4062409f821a0cf2018c77b03ad001636580ff0a424a1400780e302b2027c17a834508660ec40188004813f014404f838b080610b204fc2c925225542049c453080611d203fc0010e061c3c05c4033826e25a41204001800200cc09e8011033e091c942809301a501de2f8830a80670004008801b0b6e155402280a900660734942959b0aee607c85f40338002006c2db855525e2091c04f803303ad000637c870506060da4199836d0002116c1b183690666006c1b6807700aa043c03f83cf05420fba03fc10f00fe01342378475005642e414887ff099209f203fd55f069101de19986cb06ae10141ca85f11952233c45282c11002050c617834080df08740f68213040900061b480010b860eba000c3c306d2328419986f900020a4497882f70676157496c40018df200449428369051200041b686cb00de075c402894100ee02cc03f825287870044022854d00350a263828289075f0bdc1124369802202541914363866e0e3c1f9833b1952445445184af09920d141488256869315342f882a105220fbc6f983ae867f02542c24303865e0ca400888cb033e0ba638282ac84a70cdc1f9833b2b5e094a142c70b0451076618e8e1706a6389a09cc2bb0c120a12081c1390206006a099c133221a006a0c7c0510c2e0834a9d409f833e0764338801b06560eb404f80c905d20c7429e802b0e060c0c14e8283031e09842fb87b50ffe201c94e8899111257c402a936707721b5416196192aba48b20c7c19f03b20cac00d809f063a14f43818303053a0a0c06a82e90ce20eb4478842703b61ffc37496410772132402a409f833e0764195801b013e1bf40c7825102165d940a6418f8dfa00e434f9748813f063c0cf833f001e027c0b6849324b1063e0cf833f084e19c41d681d90656063c22d86bd03b22654196433f80720764195801b28be12040a6810b04a21214ba4419f833e034c196833f29f609da19fc0d301a23f52196c5cf01e50bf62fd84ab1162194a179c42f10fa0aaa174c671065a59042a9419f8196034c34783a30e0a067c296421788c210b20ecc3330551063e1d6821704c105b60a6842708ba0982076c48b01d905661f9840908c20f9a071c337084211842394011892a0044007404d809a0ccc4658e9d025e04ac24a800f01c6056422f905682b301341998e9d025e417a071c04d06663a740958e20809b0a8474e403f88c2003a00dc1d902da056400d82f314f9006e0b682f305d21a9c0b68159120e00fc544804d031e006c2438741067e0d8c53d404d8d4e056454381a90296038a01fc159009a00fc54342e982da5f4c0b68159151a5a1c00d4285857647a415840898112003a0ecc16d00360ba401fc16d003600fc0b682bf02b2136c546416d82b217e40ec862b0c2205b405085af09d214042c984a708d1076630881590bf2006c050801b02b217e40b685af0ad6119cad58469111621c479c84a708221a541b4859282b30a140ac81d8850b0d2435381d9078e5f4c1428b052fa60f1c2cd8c6f2e890a162d6804d0aea0bf458441d9951e18941e381d915a2166c1e18ad7050a3374ba243c3951e0d24312434b878e0d2a0ecca8f0c4a0f1c48a849307a631240ec83c307aa052c2a18ad6869713141144349807e006a192c44d001d0ba6174804d007e0e4c2e042e9857e2a3c543403f886e1214174803f0ad240e4184d3a1056d00fe3b481a902a200fc1ce854b2d521ae4a52403f886e0ba4184803f07fa3aacbd8403f88d64e6c4aa83ff007e15a40b886b92c360702184c43705d2121415f83c7150e2a3c29542e983b20ba217ecda50c322be2179c2bf00350ba600d873309260bcc07482e9031e0dac24382b70352542c81b42f38036))) (q (ReplayFast.packedGroup 6 0x2064d288aa805700ac1028081049a312409f93170b86052c05b8557037613940de80d90add093607483930dce020210fc1bb262d08160da808083e702c41c985c104c502c622c8081816202041e8821f06a224a4102888b01f607cc0408252843f087c040c081049903fe07f96b8813703fc04d42ad81fe5562155c0ff27710a9607f9262812f03fc04b40d781fe035a14fc0ff0a5103d607f80f481ef03fc07b428d81fe4cea09ec0ff0665006e09e801a826b04d400d413b8276006a041c08300350246048801a81a7034c00d42898a36006a143c51900350486090801a850b148c00d412b8256006a096c12d00350976190801a823f047c00d40cd819a006a065c0cb00350496092801a836b06d400d402d805a006a0a1c14304c104a6094814c80ef1b6c03b417584ba08a202cc17500b1086610c955e84fb53c40d54269865a050207cc0f903ad01ee106807a828f09a40a34279844607fa097c12f068506660cc86468137116c04d427588b61952007c499001d09ce248800e84e3144c007426f88fe003a136c481001d09ae241800e84cb11c4007425f8c96003a12cc443001d095e247800e84ab11f400740838106003a043c087001d091e2bb800e8483114400741fb84865d92040c0b10102124c0fd8c93057e344a040c0b1003608140408d9c843f15a42ef40b1875202c4123801a81630ea410f83d1183e124c0fd80b10482131a058c0b100360ea4123cc0b0103020448e421f8b5e15a412340b1816207ec12b821f045102c6058874d12fa0ea412a800f181602043b483fd068e0b5c2a5425584ae02c43a6825504a5095e1e383a884ab116c07f817724a601d418e4253816215a49d0424d8b5e0c3a058c0b10b5e1e02058c3d1016215b44e6888b267209341298c21183e10545ec4253849a0f4405885d90bb909361e880b10ada2734447889b057205e41a84117a8fa006a058c3d1022e09346108c1f01620e04a1e411787a20ea415c83510162045a126c3d1057e36bc1f097d30bba0fc2123c5df075109063ec8bd8846b16542e6422b80a60b3c1fe92168203040473842279a6e1c240c4416f82de5b7a110c6cb0ad1085e007851f0035084e28e800e81c31a9407042058bda006a0f9c4c7299210d2093c12706d904de09b801a83db0d4c80a41d586f6536a0e5ce152c16043c7474131a9f604c20cfce4908ba118c723418fa28244f422f8e4a804b1254007818f033e0094729419f88ba118c728418f892a003c8bd8e5508be45da0acc2791f8d050e7e58279201d04a67e4827920190406900846123e903b61e28000807f125401f40e38a22003a068d37727f65112063c8050f3a369a062c569207102a69af80c8814f3ef470781071e15027e71395372029024e4bc89b4811b53ec196407f8afe003a03ec22d2581013e80b90670dbe41ba026d06120c61b4480640338ad2059a016c329005a1c14019826506520cbc4cc832900660ba40164033805a1c3c38586f90e0a0ca41978121033e013402781d110ae174c019404f805a1c14194832f0df21c2c3878121033e013446582a4809b0d9405b8495001e01fc03e9459009e013203fc365092a003c05b808d28b20134724827500fd023624a800f116a01fc143827280ff16c48f9407d80fa118c22e8e35050e39b203ec06f050e434486c8e3710fa3caa037ce7308be47da027c46308ba39b413a8e468067034464f80a7035100b601680330b4a0ca2019c02d06520cbc1ac8999063d00b601694fb035500c6ae88228805b0cbc2c3832904de02340634025a2ea11848bd400586560c7410d8260800300cc002802d004a526c008812f07ee0014012802d0066526c008812f00020cca012c005005a0094a7880310dea14b430084388063001401680250066004409786fb07ed0096002802d0066013c008812f006253ec1fb802510ad013e002804f050a0fda027c005005a0484097803100de081c11594fb06da013c12983f30d9e0cea027c031000a00b4097806f10ae1964a7d836d0456081c09080330772013c20f844708421b3c857406f833e08a2027c36d024204bc0a6887d04a100c60278031000a0fdc01896af0059013e1d6802d000a0db414f827104be013c0978254809f0db41388005006600b4136825f00220b0438582f302420fda016c02d009e518a016c02d0559013e01680050062013c387831e809f00b4018800500660044385831e806300cc0188004805b00cc002804f005a00c63838701002100b60198005006200b44a88010805b139400282eb03aa013c33a806f051a208c461831d015211e4028803308a600b407f812905a2027c23a809308c2084c03e87c5253a5854371406f800a0c74054804f00de0d540198005002218341fb80ff0252111c17183392cce1bb42eb82ab05aa0eea037c31d009e1834054803300de0314008807f0dda015407182e105a60b1a071c1011012168a03fc03300fd0316027809f86aa0012037d5df009f0c740548033013e00141b6801100de08a403f804f08a6108421283f704260144013800f01fe04a428a88090bb6111c16e840901861112027c00f07ee03fc0948515009e45a442d87cd018a0b8c19c82132c9903168b4885b0f9a5fac1038334809f00b4168847508f2013c10982d90bb60b741e780c308c901be019809f0022) (q (ReplayFast.packedGroup 6 0x3fe4446886909c612dc25084a32c06076a02ac00503560084067800900220154123894d090a03a43f685350182039412084fb03aa0e6a02ac0551f92419c82a86fd0dd6076c2ff905f2a66418a02ac03d03d20bec9218503187d00860048011000a00f4094830703d100460d5802101a500260d58671001240cc00480050356004402a80d31216232c140816c80ab01548174067890a1334146939480ab1b7427f850909e600ac632880518c50046004801103ce40c201ec1bb0b7d00460d586710c5a0ae4008803d01a6032c4748268807b06ac338862d0572002401e826913360a044798307029a01540338250807b0a5c7f84011835619c431682b9001201dc7ed96050c4e029a004c1ab0ce21684b9d800903fe079c94d8fd5254e0a5c2f78011007a01e4130805502da0a0c03bc65d00ed01e63b78010807b41b482d90650db611742f5401186da41cc2f4835f023200f47bb40098b425cec0d5867100120db48398353204500262d0973b03560044004906506a6407a004c281019e034c0e68113021607640048f1306a63c8a008c1e7000a06ac33885a1039a0e8c1308127029a4a6c7ea816d0022109c06980cf052e060c255810b00123c340e4824e8013056c639805702a50016002820700f209a42878009023e081c163404d809a30b480986dd20e10026002807901060acc11d800881070434002820704ea04cc0868083001200140158311012204b410386e9074a039a041c2070266002401c80050c02043403c82691b9e40140fd900d02ca095c327861d0c3e020c39d818b012d020e048808304ae178430f80cd07350596099810d0056081c03c82690a16034a099c005001201e411d82b081cf558481a4009840e00240b282c71c2a0434015831101cd04361038009000a0434099816509ba05aa099c20700f209a400281330dfa143a073c07901ce081c13480d2826700246fc823b00090436103807904d2001437f850e80f30024002820700f2059418c8133021a0c7470a8df704fe0a64711816b248e3894368802b0e1238a20b5cdf71c2a56fc00d410d80f2081c002800902ca0c64099816b1fae0154745827f021a0a6400d8fe5248e3f9c368802b0e123faa0b5c207000a002403c81650632181c107816b031202e437f82bc831301e410380050012059418c816b06560a6480890170e1225ec3b796f1202905ae0e5801a82cb162408fc11f0416083c7de411f801213bc7eb407980120014103816500f2047c12b81891fb6064c13a828d1bf205ac0024189800a047c12b816500f2081c0d3819304ea0a340c4816b8dfa034c15d411f82ca00242b1820702d6069c08f8fbd06b60e940c68f66823f081c002819502ca05ac246807904123f240f6802b0dfa1bc415d8fcd1f9e196c2df95e11f8e17ec2559833115a22648dc84bf09823c2c08f830d072d07b636b86dd1f9e1ba47e641a7a7963f020cac165031300246fc416b82ca00247ed8fb90ac6081c1d2818d06b63d8a0b2c005040e0c640d5413ba0ea02363b790788013001409d8207000a002404684dd026504ee31082072c650026004813b2009033601c816b0f86025c066413b8012373c0028621040e3724b279633040201f41c182270911029eb19807c811b516c002407d9c0a04ea03cc00504ee199c03c89768013081c0d580090043023413b40098012081c0d580051b9218840699633014e085470c4009840e00143108f690012001411782070356372431081cf073a126c301860104ee034c05382150abd0026103962f000b081c14d8009000a06240b2868d004209e402d84ad2c460652010c02100f9060e01c805b039e034c2098097031a5b140c9818b06ee5df203ec005031200240b2868d053601f4002800902ca1a3413c82ca82cb08441048fca80430b240b280058536081c0c18203000a19c4306802104d225cc0d381328043081c14c82cb22ba0b02002c0210406060c14d800503560a5c03e82ca800b080c0c18009040e001410680e7026602bcb1c8a8f03d9083610380432e76076410d82d120d90086103802084070a6c004818305124ec4101820d059a0b461a99020859b08441a98fd88307002414d820703fe0a249d8818304073fa4108906c830706ac103829b0012010c95385d10306080c144c28904360dba101c5d50ba2080a144cfe3041e38820c1c0090536081c01e842303060d7c106c0550422098201ec18d0749002614d900f001229147eb820d1f7a00f410392a9041a3ef49d8901526be0caa004cdcf0536081c13c800906fa0b2c144818900b6588c0ca816505930a740d541958576065415c4289a8b206aa0f6c0612c0a5804a8b8a5705720a24015400984f2400c19582072c6207f40c480092e7607b213cc29b040e0ddc13c963103110a6e8029801040e0a6c163c67103550a6ec008207063640cc818828104221b6c1d08fdb00b60b1cb1182b9206a04b432d8e932be60a6c81642c7b002081c81883a1007a08447ed805b1ba6025c04d807f058e081c81882111fb658cc1d042c78c5205acb1842c1855e04cc01e8418857318dc38a802a8293511c396814884c706d405b80d5019e15e44f641238f3a084c0914253842e4bc2126c2870b7d08161e5800083e70c8c0154007897212d42fd8431000d02c6192800e805702c4015834b03e5) (ReplayFast.packedGroup 6 0x171460b80a1018d004e01c80ff0026035a01bc50b020100be015808b0a160a940804027852a1c4c01540098036000c018850909fe33fc17d83c70655000e06a803d004e00240178017000500be0748098800b155c2b082728007000c00d80150482022403e802f04be08e433e802b0a1a13e40d280d9000a18c46c78313107a3ef46048cff258e0f747cb900b201234bc135837e805f091c0074009807a03540678005003607a401f800918ca13dc6318099002a00bc03e883d175a0afc634402f807a00fc0f48057010e20a4595804d1759002600d8005007a00fc04c803d000a006c28184ed18da069401f81e9001203540678003006e00bc02b808710522cbc5d8804d9926020a01bc0150de2113c078919a804f009c01e801b006e097c01581a50a1a4e94318403f9322140c4c74027804e00de0049004805f090400a900f1b9e006c03e81191c2a0e4402f88d51fae0c5c80882191f79009e06a8027002a022420e807c804f091404c40038036000c80b804d001200bc08981111c523a9401c802720de013c02a802b053a0abc3fa90011fa600fc65f8feb045a40e2013d0170226009c714403189fe1424318402f80060134014c0d30355009e1219038800700a4016802f1c52000c0188ea5026a009cafc900102ea029412e82a3017e3f4c3e987cf29a21f24837860125a23facb4584c900a2576483b861b0ca100c6016951c800700a4016802b0006016c0694003803600a4016802b20ea1b64837802f1c5208a47528085051612bc12e80030fa649dc329905d009214d43029079254e0d747e9402f805200b40158ddf0452006c09581251d4a021479280a3005e27ac83a86d9051612bc837825d0c36061c82e85fb24f200dc328402f82563a940928f25014607947e98031005e0a4c05f90010fa6041483b96251fd60b4c03d906f0c3610ac81c40298036071401486750552014c3a14029803600a47528053810a105c0878e29309640e2014d075038a00a4114801b05420a447e990010cba014c71482fd06ba417483c853500f1014e0e282a11fa6033c014802b064608a40298f252a8631ccb40808100f30d6c7be4053a0ea071414890010cba0a847e985fd005200ac00d807920ee1c4496995e1104241743de925b00a501e637a962520de071c7f5402980361b2c03c89eb20ea1b6483780290d1e08fc81c40299d4a105c08780291c5101e60e282a90355016e4f594f10b49014e2fe84ab087d01360089016807f551c07e403784521804301813a8037006c833402387aa014a00dc09100363f2402190550bfe008c0848ff90d9600dc002900d0566076c3ff8899007e417c83386eb20c60b0c32f8615060a1aa43bd80f8807f006c011803705661bf48334037809a419c021803f0046006c0848323005a1b2c6ec8705012a1be401c9063006e073c02d87eb03fa080404d807f019a18a201bd05f00363f240219055006e008c0848ff91fc2520c26487ff0f69010e00d8fc9029a0d741ad90650a6a3dca00dc0230036010c17380eb2e79013638590668087006c021823305464184150814d010a4b540264043a05e006c1508043007e011c0424043803608c494d403fa0be387c01f90548037008c7fc900d001200440ef81dd0086006c70f82af20c21974817948d0446417c03c8fe10be20c2c230954720a9010e80680430011008e01181aa812b418401585c906463a6c7e4814d0e161be4831865b06ba419404a95f729060d3c02d81fd205e0ddc80f4095a0d614d4042404d8ede4192021c237205d008e021900d0012004414e85c700864034008829d20c20a5c7e485fd000a008c05581d1029a013404b904b080e025204bc043201a004414b8fc9029a0d741a7835b20ca407c7b9902f06ea542a04ac0d307aa1a5caa195171c3e0184afe8fe110020b1450b404d80864034008829d20c20534365804d00f24ba4a4a84070cf212f417f80d28087008c05582912bf204842e5804301ad008e78d8023012e0252011c0ab03a205346ec900d00fa004401c82971f920d741a7835b20ca407c7b9902f028a0c5401185330e7502561488095250253ec2e54095a9e2418c1488fe129f641842e5949b2ee2417c70f86cd05b200ac04a9054812f53ec14894f10b96418c94082e11fc1024697885688037582c00d40798dba1cc2033c76903ad015602787190055004600880bb29f625a408140118022002405c817f015623a402682b90043097c01540118012008400880f304ee199ca3186910c920152008c1b3004257ec30681410086551c03382670021019e7fb845d08be3fec4868e1280430534094828104ce4184afd8ff8802305b448680008013002401080f304ee199c3488009004204a413b80110c020156305814302da11740ac4021802200140d580d30042142402a82fb00cd0156242828d272a2c9a010c02125e2490a010d2f10cad00460048005007a004402a82b300f20082041cc3f0a06310a03cc2fb187e310c281814d1f92101c82583b3069e407a010c00900aa11b400281ab004203540678011007a02dc32b864503d25f7c7e488970fc612a403c811501b2036c414854880f3001401e81e9029a01ac1ae835b2a463dcc35e853520a9015600281ab00420024008803d016e19d414e805500560c4c17f86570c8a07a428b85991f92)))) (q (q (ReplayFast.packedGroup 6 0x10341ea8bdd01025772034c05b000201d401d802d014e124c051806901020d9a034cc2302922faa016c05b089600ec05385af000203740168b91014218cc43d87fd2cc2124c5d0809116cd00b601d80a700b6124c0008683010201a401693a116c101a602d8633000100ee02d849301460134000803b0c7e190431985408077013401d85af014601a201dc05b0146000401d8a511efe0e7a01dc05b0926028c2d7887b0fc600ec05d86928077039c43a886100b6124c051804d00020e1c1c4857100ea02043a9843d0aea14e401d853681cf21d4430889b00b6124c051800101ce0e1c2b880750ea610f42ba85370e5a52f41f140e790f61d7c43b88f909265eec1f287e30177000403a87bb167652c205cc43b00ce10b202bc9a900010126000895500ee00761e083ff0ed20d1c00e403b829e1da49d0950b059d00b622581ad07b2058c4828b8a802312c41804001805200b4008803b000203aa01dc02d0176060400880e703ae16ac075838500fe015c024860b0d2200ec94a4011805a004409680b8802300b41e58010817302e40a095fb04f503ae01681b2819b03341e440e783c6034c1d540bb81764bc2034c59f014217ca024c13100910006afd8069255e01fc02b800081bf153c58883df1645033631880a105f1032e8c881af0ede4632063c6cb0549014636582ac805701440154039807200aa062c1230055030e11a802a81831b2c14f40bf8d9638ea017c6cb005d02ee142802a816b1b2c09c40af818e00aa019c6cb006502a63658326814f078401540a3928200aa04fc6cb08ed026e3658da4812f1b2c34440958d9661a2048d7b90055023e365916e811b1b2ca9a40878d964bda041c6cb2e9d02063ce802a80ff1c0c01540778d7200aa030c6cb0d85017e36586c080af1bf401540558d960e4a00ed39b0a8a017c07b4017802e0072005c05701fe002c07a404f81be036c2cf4049826e25a4000c001004a099c02a402380be4b3c30f877f102e1d4200cc0dd073d005600c8255003e4c5c10980150726006400f80e304aa4c5c6248053009204fc0fb85a704ca016200ac04f002a006412a801f042e038c109826f00ee00ac03f802301b603742dd404f8032095400f82130b4e3692011c39f0c7e51542cf40158032095400f82130b4e369400c8255003e4c5c0fb82130056038c2d3826f000600542dc8a572f2a1b1200ac019003e084c10b8255262e07dc027802b01c609bc132826d09ca000c21e8061004601dc03f866b002a020433c90691c4641c47e681ab12b20a447fe40818b5e020404180a12f9d020e5ea849f062619e42ce9847096620544a6886b1e72052c9bb81ef213d02062d3867920e2413c04782db1ff901feb0e819680ef4c5c0fb85a70d8a1644bca4023ac3a00ac03b81970d8a030c13e80231e3101de85680db01ba33f2030d3170b4e312409f804900a60e4c02cc78b0f1e420c2f38838802b098400a836c809f124c00fc485003e0e9400181f109f5007e00c8259005209bc132826d04aa000c24281ab009e03a415b801f00b20c8c0fc809880b30a7c2d481d50aca19fc3a487370835013e00c826d000609bc12583230189012e643821c804f0ecc15940198052009c001804b0556016400c80cf210a1754343860f2dfa0acc8ad85a900c20ed4a29804f083501864d781d70cde0adc198401980060aec49f860b003101660258323000606ac842860f2dfa0e9427d404b854a009e013860b07d2551a013c0270a6a183c8428084804f15d429d80492a8e1754013804b035604bc2e083930ed208aa025c70f0b81009e2d3800305760acc02295470ba6183c013880521060edc072402780060aec2e0915b005601fc00182bb008a551c8ad8a3b0055005636683b880074a6c103804b0c260734aa381ab055e0a5c15080cf00061b2c12f8059135e1c64af98271004e034c123809921da4fc400a900120ea41bc03b8fea802b00540138de5231a461c72c90f3259e18e430b862311464a74b10836b2c3a1adc23d40598c26012caa3800303560a8406982af00b21a8403084e52be60324040809f0152055c3b781071e3d020629a894c80c30a8400480d280b3000c0d580d300b22504402961c80b34a6c309804b2a8e000c12f81ab019e0a840698247090a073402c95f304ca09c404c8061049202040eb874d056d020641c961c80b3097c12381cd01320904044800e800701642b4800280ff54ac52b400380b2000c01581ab0542034c157829500fa020403f407d824e01f40fa408189a60a7a03fc059000600ac0d580d3055e0204041836d00fe01f4af9920481071b6c36e92011eb657cc0838e748103016401581ab0542034c0d7807d230257cc84e8e5880ff3d7c0838e7680b3184c0259547007a184c94d804b2a8e06ac15782a10056000c0e682650b820e4c04c805924961e3452b40038356184c025954704de0a8400180d280fb141428683c70c6101ee138802a805b00b40154079811a08a2033c70f0055015602a811880b7084c0154055833e063a029c05303a21fc40d5405380a606fc0b880e90fe202d43f640538356014c3f881d30595007600e80f680a706fc0b881b5038202bc07b405185561c24045404f80ce0e7201bc03702310136402802a807f16fc00d850b03750046008832a807306ec4a0812303c2) (q (ReplayFast.packedGroup 6 0x4c2b68001001e1cb40048c81111e226c00c863d297a39f4b8d864727fe007431d40198022004c007872d0b32006426896ba8033004c2cc8009003e138400c401f951e000400880131902223c9bb800906c2057c12d8f8527fe151c0358021048e01ec058401980720dca009c00900160be400981ab01aa033c00c801f00d60024005864d001e1cb400880cd004e511c032935102de056a013c1510569006600c84e10012002c0b4800b003200242c5863100022a3c22a81b900c9004e004800b0c621a0400f800f0e5a00440bb800107960bb41b688ed0c1200d4348886d0cca199c330895d0186162c0098042803f002400580cd003e0194024800f0e5a002c00482f9002248a4468933902d24a7c22a401f840a007c004800b019a19341fd93510fde014c0d5816902de03543af883d0075007e004800b019a05cc17c864d0c6200041ea80530356070c06a80d90fde05bc0b4883d072e162c3b38454803b091c03340198012002c066400f8012002c00c864d0022000400e806b00ea01cc12386570a6e00841028015001e090404c401d8012002c00c8011003a052c00f85370ace0be4066873300a612941ea80652e7210040b4401f803a052c004800b003218c42ce8011000210f40bd87e910d24c4c00f8681079602f49c884ba803f00240058019019a000c29880090016006432684fb01ca0c540b0401d8012002c00c86310c9a00440009703106e14fc29d843d019a091c01884c3010a02dc02294450fba21ac08a811d1a72036417580cf004e209a00cc0110002006403a859b131606740a5843d0a7d006600080090016007c00c83970a0601dc00e8f390c75007600480010032140c755863c8033006400f8001003601ec00e40198002006c03d961d00323c94791825100fe1dbc78f40198012000402780190b75010e03d80ee803f00442b6859b2802223c44d801f02f2010c00f849d002215b400080090b36500444688690016075c31e80390a0601ec1238537240e089421e944e803f010c24e80110ada0004004859b2802223443486470a0654b40058247003e14da021c04d00f6166c008856d2802223c44d804302f200e2021c0090b36010c008856d00025004447889b111621c417785bd06e6127c04e404d8012166c0268647008603bc34a86e50c79013602680008087000400486470c8226f425e403b8012002c00084550c6205a4439858a80730024008800100ba0dc42f9400980120f1c0088177074a0c6a004c01101d2010c0f98001001607dc0d5894d016e03540a581510fda002427280150072015c035808902f6135c9bb82fb111e5f5c01d8bd680af000402180e9035602dc4a6814b03e6002c0fb87ed001203540a880150072015c1e380c880af1394008800101b258742b7807a8073002c0008829056a056c03182ab048e00e2021c001060e0f14076831b047a0caa008c4850022016c00080430a4e0f1c6458b588087004402d80010e7a136c4c38540805b16b42cb401f803e010a008c485002200b426c4011890a015c0168b3500b600045c687df03e625842cd8b5b05f60042016c0490059015e02b8b8d0002081c02d802d171610a45b0857d16a100461e3801080af016c00097df112e213c02b401180b60004bef8897109e140c016840f035e0de41ea801500fe02e4131801106d9015e1e3805680cf100427380530eca561a02dc00b090a00b403383ff00b62e6a033c02d00a606a202dc00b090a2e6427a800105ca2d52026c503003500b6242802c8077002c9d940398042022a016c00b000200b401c84f5070e13642a08acd07c900e60059305000200b401c8503007500e6000802d003600e403d80df00760134bef82fb11162c444cf8b5280730004016803916462c442f28b20807300e4af4888b26722d6c4758b5880772e3458c8b510b062e2a016c001001600b401d83870a820f9428197df0036222c07d94c90cde137a01dc02d0002002c01d8b191622140cbef82fb0036225c427804d07b6156c589404d800258743358f1100ce3c9201dc03b057e2d6201dc02d000200e428182bf171500e61ee800101b64f444a480b7035500b6982800b80720004249802d014616bc0058693071a064406284f301020134b0e866b1eb1002e03480a70002016c2d7803b0142002c4e940698b5e00ec01c805b0142002c1b980e100b9016e005800101461a0c05382df0c79002e01c800100760374016849301460134062808109e601d4738800b1eb100ee01680a300b618fc60680a70076066202dc02d00720004276801a807300b4051804d0072167c0538c17007702042e14039807600b402685af0002016c2f98d93014e00e40578da709fe01d405d405b807601342d78001014201a4320403b8926028c02685af163616045c2402d8926028c02685af005a024401d8581163500ee016803b014e028c026805b182e02049d0803b009a00b402d80a3014e305c040849306cd016e01d80a7005a16bc04880a1015e016c000807509ca01346d380bb80024e84bed97cf02363422048c02d0076124c051804d00022e146038069992633f2016c0a3092600b4034803b014e02446074069805a00ec0538493014601a4591809181024e841b3406980d2016c0008075007600b4272857501a2212443a8f7f246e1a541e380a70146) (ReplayFast.packedGroup 5 0x4003921303d6015c026805b0c02199c331800c800f00040038057009a016c30086670cc608a4006c0e908f60ef41ba9217069a06140068239254d001e1b6835d06be437c0238fb4800300043018007047e2a9c008400780d200043018049154e53b4008806d0472091c03582b32ae602ac00385a709260adc3e1806325e1001e00780010c062a9c0368247002208e40359573000e012415980ab01ae090c87b806921da0264b0f8022800f00043018049154e0044036823904a601ac01980d2800300040378007047a081412e4007800e4bc400380490002003c01593b10126000c0124007800203a408b90f7154e0074009800f0612001a009c00121ee2a9c009401d8092010a009c287002500060d5806f003a14d429980e900920114007802f000219dc01b402f80e201cc192802f276208f404481670131011600e8155056e1704978800b2a563ce200ec045009200744bc807b006500760248045001e01bc00e8001047a00dc307928f194a01da00ec073002a007203bc00105220b3a022c5a72b7a15d429c8723243e01142df406f890a0e92015c06b0302034a012c02500ee0464010802b00dd01ee09e823d0409011600a804501ad01de0808118800301f40004073818e0002028c051000101c60608000807f00fc0004037806e0002036c0bf000100be017800080d702d4000403380660002034c0a90001019e1cc800080cb1a2c0004063813e0002030c09b0001017e04b800080b702540004057811e000202ad2570001013e0468000809b021c000404981060002021ca57000100eeb078000807352cc0004035a6960002018c67b000100ae36e8000804f13f400040218dbe000200fc505000100662868000802701840004011a56e0002007c2210001002e02a800080130f2c1b6400780be000600980110ada00044e688970fc6223c9bb859b001e1cb400481ab035203a405b814b0a6614d4b5d94e50016001c27b8d45022a01ac10280990482022c0108546800f002c0088001035602dc009856d139a225c3f1888d10d2166c004801f0a06006c08a801900ea01c4036922300f616340d081a30cd2001a00fc0130b3600440d4814b001e1cb4b5d80090c79002e009859b002206a40a5800f0e5a5aec004863d01b2004c008856d000227344479377001606a40a594e5001e14d429980e9111a166c39680090a06559c00d8099003205740be80db227601ac03d824105e200ac87640198022006400781a90026166c0a5872d2d7600241f1401d848e14e200cc0090026000400c85030c7a002c01882470022003c396859b2d763aac0a5863b07da0fec26a40198022))) (q (ReplayFast.packedGroup 4 0x18400b83a713e6093200bc06500163ce42678001236d0056624805301d206da005c015000616bc009800b0a961a7200ac0030aea06ac0d480030b4e16bc009800b0d3a4c5c3c585972106178c05980030b5e004c005869d0f1608aa005c0030b4e312409f804100a6002c2ba93170f1600540de802d0ac202b402c40158006002c0da80170dcd002e0da805f0016014410f40058b5646dc02785650c16180400240138ef6002c2e0800280230a1c00d400f81c600f2003c007001b0f1c000831a8013002c2e040078012001c0144009801e18fc547863b0012003c31f8c49029618bc1e983d5001a191c249854102be522447b93772b2a18f2007c00d0c8e0024249854102ba12f4a63922f00690036004863d09261504399800100aa1da481b90f70b4e04fc97880e32105002631880190b3618f4007856b0b66222c446888f26724c4c44d87332e3600e431d93a10d05000e000800f20710006001800f0002001e0cd8031001100062ba80012cfa00542df4003801a000c0cd8008800700040018fd320f20d741144003801a001c00080130006012c8c3860d055e57ec01d82a71e02451c9068e75014a4a1c0a340038002003400980030356034ca9080cb004200441474013854641d2008c5372cfa01cc1234007800e00360008078800f) (q (ReplayFast.packedGroup 2 0x9c00185af09261a4c00280108013000c007800a800b01d4033805c8003000c004800700160054032801704a606ec0718325003e00641d3874d07fa000400240198016005c0dd85a900c2001c249801506d6002c00b8253003e038c03282b7236d005e003801500160f8c3b48493070e16a401385750b2e) (ReplayFast.packedGroup 1 0x680010b5e000a000c007000a0284000400580060014009837300124e8479c952b0355002601f800b050e4bc2002c00706c200040d8800b0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37934 : (runProg 6 (evenMask 217) (s37934,get4 s37934 0) p37934).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4639 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [40] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 51] [40] 0 0 (by decide))
  have Z6561 := (m.poolC false [27, 57] [40] 0 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6673 := (m.poolC false [51, 53] [40] 0 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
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
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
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
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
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
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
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
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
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
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h28 h62 h64 h78 h80 h87 h90 h93 h102 h106 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u29 := (R u93 Z1466 93)
  have u42 := (R u106 Z2155 106)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u106 (R u78 Z2362 78) 106) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have u105 := (R u109 (R u107 (R u106 Z2129 106) 107) 109)
  have good : Claims4 f s37934 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3489,(R (R (R Z7331 u16 16) u64 64) u80 80),(R u1 Z3 1)⟩,⟨(R Z985 u87 87),Z4564,(R Z7836 u64 64),(R Z985 u87 87)⟩,⟨Z1617,Z5281,Z1617,Z1617⟩,⟨(R u113 Z2549 113),Z6727,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z173,Z3716,Z7406,Z173⟩,⟨Z1110,Z4775,Z1110,Z1110⟩,⟨Z1876,(R Z5421 u87 87),Z1876,Z1876⟩,⟨(R u62 Z2754 62),Z6905,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z354,Z3974,Z7533,Z354⟩,⟨Z1212,Z4894,Z1212,Z1212⟩,⟨Z2063,(R (R Z5562 u87 87) u102 102),Z2063,Z2063⟩,⟨Z2879,(R Z7030 u64 64),Z2879,Z2879⟩⟩,⟨⟨(R Z589 u28 28),(R Z4244 u124 124),(R Z7677 u64 64),(R Z589 u28 28)⟩,⟨Z1393,(R Z5026 u124 124),Z1393,Z1393⟩,⟨(R u45 Z2299 45),Z5801,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3234 u64 64),Z7190,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3525,(R (R Z7348 u16 16) u80 80),(R u65 Z32 65)⟩,⟨Z1016,(R Z4611 u124 124),Z1016,Z1016⟩,⟨Z1664,Z5309,Z1664,Z1664⟩,⟨(R u113 Z2605 113),(R (R Z6774 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z193,Z3774,Z7429,Z193⟩,⟨Z1133,Z4798,Z1133,Z1133⟩,⟨(R u45 Z1898 45),(R Z5465 u102 102),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2801,(R (R Z6929 u16 16) u80 80),Z2801,Z2801⟩⟩,⟨⟨Z382,Z4016,(R Z7588 u28 28),Z382⟩,⟨Z1239,(R Z4934 u124 124),Z1239,Z1239⟩,⟨Z2094,Z5668,Z2094,Z2094⟩,⟨(R u113 Z2921 113),(R (R Z7065 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u45 Z631 45),Z4330,(R Z7732 u64 64),(R u45 Z631 45)⟩,⟨(R (R Z1463 u90 90) u124 124),(R Z5055 u124 124),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z5836 u102 102) u124 124),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3300,Z7246,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3610,(R (R Z7365 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z1034,(R Z4664 u124 124),Z1034,Z1034⟩,⟨(R Z1755 u42 42),(R Z5333 u87 87),(R Z1755 u42 42),(R Z1755 u42 42)⟩,⟨Z2652,Z6806,Z2652,Z2652⟩⟩,⟨⟨(R Z269 u14 14),Z3826,Z7453,(R Z269 u14 14)⟩,⟨Z1151,(R Z4821 u87 87),Z1151,Z1151⟩,⟨Z2006,(R Z5487 u102 102),Z2006,Z2006⟩,⟨(R Z2835 u87 87),(R Z6961 u28 28),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u1 Z414 1),Z4056,Z7618,(R u1 Z414 1)⟩,⟨(R u26 Z1257 26),Z4959,(R u26 Z1257 26),(R u26 Z1257 26)⟩,⟨(R u43 Z2212 43),Z5701,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u43 Z3009 43),(R (R Z7136 u28 28) u64 64),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z4368,(R Z7763 u28 28),(R (R Z774 u77 77) u80 80)⟩,⟨(R u93 (R Z1518 u77 77) 93),(R Z5214 u102 102),(R u93 (R Z1518 u77 77) 93),(R u93 (R Z1518 u77 77) 93)⟩,⟨(R (R Z2484 u80 80) u110 110),(R Z6165 u64 64),(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,⟨Z3337,(R (R (R Z7297 u16 16) u28 28) u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3654,(R (R Z7384 u16 16) u80 80),(R u65 Z126 65)⟩,⟨(R Z1091 u87 87),Z4736,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1853,Z5389,Z1853,Z1853⟩,⟨(R u113 Z2708 113),Z6849,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z320,Z3868,(R Z7488 u64 64),Z320⟩,⟨Z1167,Z4864,Z1167,Z1167⟩,⟨Z2047,(R Z5531 u87 87),Z2047,Z2047⟩,⟨(R Z2861 u64 64),(R Z6993 u28 28),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u43 Z530 43),Z4118,Z7652,(R u43 Z530 43)⟩,⟨(R u26 Z1327 26),(R Z4994 u102 102),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u107 Z2239 107),Z5770,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u62 (R u45 Z3111 45) 62),(R (R Z7173 u16 16) u80 80),(R u62 (R u45 Z3111 45) 62),(R u62 (R u45 Z3111 45) 62)⟩⟩,⟨⟨(R Z930 u90 90),(R Z4420 u87 87),Z7787,(R Z930 u90 90)⟩,⟨Z1582,Z5249,Z1582,Z1582⟩,⟨(R u113 Z2514 113),(R Z6312 u28 28),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3397,(R (R Z7314 u16 16) u80 80),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3498,(R (R Z7335 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z990,Z4576,Z7843,Z990⟩,⟨(R (R Z1646 u16 16) u28 28),(R Z5287 u102 102),(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨(R u113 Z2553 113),(R (R Z6748 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z177,Z3756,Z7414,Z177⟩,⟨Z1114,Z4780,Z1114,Z1114⟩,⟨Z1880,(R Z5426 u87 87),Z1880,Z1880⟩,⟨(R (R Z2781 u102 102) u126 126),(R (R Z6917 u16 16) u80 80),(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨Z360,Z3983,(R Z7563 u64 64),Z360⟩,⟨Z1216,Z4900,Z1216,Z1216⟩,⟨Z2067,(R (R Z5569 u87 87) u124 124),Z2067,Z2067⟩,⟨Z2883,(R (R Z7037 u16 16) u80 80),Z2883,Z2883⟩⟩,⟨⟨Z594,(R Z4258 u87 87),Z7682,Z594⟩,⟨Z1401,(R Z5032 u102 102),Z1401,Z1401⟩,⟨(R u45 Z2308 45),(R Z5811 u124 124),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3239,Z7198,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3540,(R (R (R Z7353 u16 16) u28 28) u80 80),(R u1 Z37 1)⟩,⟨Z1021,Z4619,Z1021,Z1021⟩,⟨Z1673,Z5317,Z1673,Z1673⟩,⟨(R u113 Z2616 113),(R (R (R Z6778 u16 16) u64 64) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3799,(R Z7434 u28 28),(R u65 Z221 65)⟩,⟨Z1137,Z4804,Z1137,Z1137⟩,⟨(R Z1939 u102 102),(R Z5470 u124 124),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2809,Z6934,Z2809,Z2809⟩⟩,⟨⟨Z389,Z4030,(R Z7593 u28 28),Z389⟩,⟨Z1243,Z4942,Z1243,Z1243⟩,⟨(R Z2099 u102 102),(R Z5677 u124 124),(R Z2099 u102 102),(R Z2099 u102 102)⟩,⟨(R u113 Z2937 113),Z7073,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110),Z4336,(R Z7737 u28 28),(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110)⟩,⟨(R u93 Z1494 93),Z5198,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z5863 u124 124),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R (R Z3313 u124 124) u126 126),(R Z7255 u28 28),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3616,(R (R (R Z7369 u16 16) u64 64) u80 80),(R u65 Z70 65)⟩,⟨Z1040,(R Z4698 u124 124),Z1040,Z1040⟩,⟨Z1784,(R Z5339 u87 87),Z1784,Z1784⟩,⟨Z2667,Z6812,Z2667,Z2667⟩⟩,⟨⟨(R Z273 u14 14),Z3830,Z7458,(R Z273 u14 14)⟩,⟨Z1155,Z4839,Z1155,Z1155⟩,⟨Z2021,Z5499,Z2021,Z2021⟩,⟨(R Z2839 u87 87),(R Z6970 u64 64),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R (R Z455 u77 77) u105 105),(R Z4066 u87 87),Z7627,(R (R Z455 u77 77) u105 105)⟩,⟨(R u93 Z1292 93),Z4965,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u43 Z2222 43),(R Z5753 u102 102),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u107 Z3041 107),Z7140,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4388 u87 87),Z7769,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u62 Z1534 62),(R Z5219 u124 124),(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨(R u49 Z2493 49),(R (R Z6240 u16 16) u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3353,(R (R Z7301 u16 16) u80 80),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z139,Z3672,(R (R Z7388 u16 16) u80 80),Z139⟩,⟨Z1098,Z4742,Z1098,Z1098⟩,⟨Z1859,(R (R Z5394 u102 102) u124 124),Z1859,Z1859⟩,⟨(R u113 Z2718 113),Z6853,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z331,Z3876,(R Z7502 u28 28),Z331⟩,⟨Z1173,Z4871,Z1173,Z1173⟩,⟨Z2051,(R Z5546 u87 87),Z2051,Z2051⟩,⟨Z2867,(R Z6999 u28 28),Z2867,Z2867⟩⟩,⟨⟨(R u107 Z547 107),Z4196,Z7656,(R u107 Z547 107)⟩,⟨(R (R u26 Z1333 26) u28 28),Z5001,(R (R u26 Z1333 26) u28 28),(R (R u26 Z1333 26) u28 28)⟩,⟨(R u43 Z2247 43),(R Z5780 u124 124),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7177 u16 16) u80 80),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z934 u90 90),Z4494,Z7792,(R Z934 u90 90)⟩,⟨Z1592,(R Z5255 u124 124),Z1592,Z1592⟩,⟨(R u113 Z2518 113),(R Z6532 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3433,(R (R Z7318 u16 16) u80 80),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3506,(R (R Z7339 u16 16) u80 80),(R u65 Z23 65)⟩,⟨Z996,Z4594,(R Z7850 u64 64),Z996⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z5293,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2557 113),(R (R Z6765 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z185,Z3761,Z7420,Z185⟩,⟨Z1124,(R Z4785 u87 87),Z1124,Z1124⟩,⟨Z1884,Z5444,Z1884,Z1884⟩,⟨(R (R Z2785 u102 102) u126 126),(R (R Z6921 u16 16) u80 80),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z369,(R Z3995 u87 87),Z7571,Z369⟩,⟨Z1220,(R Z4923 u87 87),Z1220,Z1220⟩,⟨Z2080,(R Z5580 u87 87),Z2080,Z2080⟩,⟨Z2887,(R (R Z7056 u16 16) u80 80),Z2887,Z2887⟩⟩,⟨⟨Z607,Z4294,(R Z7687 u64 64),Z607⟩,⟨Z1412,Z5038,Z1412,Z1412⟩,⟨(R u109 Z2319 109),(R Z5819 u102 102),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3246,(R Z7217 u28 28),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3551,(R (R (R Z7357 u16 16) u28 28) u80 80),(R u1 Z42 1)⟩,⟨Z1026,(R (R Z4637 u102 102) u124 124),Z1026,Z1026⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5322,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2639,(R Z6783 u28 28),Z2639,Z2639⟩⟩,⟨⟨(R u65 Z233 65),Z3813,(R Z7443 u64 64),(R u65 Z233 65)⟩,⟨Z1142,Z4809,Z1142,Z1142⟩,⟨Z1962,Z5476,Z1962,Z1962⟩,⟨Z2815,Z6942,Z2815,Z2815⟩⟩,⟨⟨Z398,Z4035,Z7599,Z398⟩,⟨Z1247,Z4948,Z1247,Z1247⟩,⟨(R u106 Z2196 106),(R Z5683 u102 102),(R u106 Z2196 106),(R u106 Z2196 106)⟩,⟨(R u62 (R u26 Z2953 26) 62),(R Z7097 u28 28),(R u62 (R u26 Z2953 26) 62),(R u62 (R u26 Z2953 26) 62)⟩⟩,⟨⟨Z724,Z4344,(R Z7744 u28 28),Z724⟩,⟨(R u93 Z1501 93),Z5203,(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R Z2456 u64 64),(R (R Z5968 u16 16) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3317,(R Z7282 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3620,(R (R Z7375 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z1046,Z4707,Z1046,Z1046⟩,⟨(R u107 Z1819 107),Z5377,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2677,Z6822,Z2677,Z2677⟩⟩,⟨⟨(R u78 Z284 78),Z3858,Z7469,(R u78 Z284 78)⟩,⟨Z1159,Z4844,Z1159,Z1159⟩,⟨Z2026,Z5505,Z2026,Z2026⟩,⟨Z2844,Z6975,Z2844,Z2844⟩⟩,⟨⟨(R u106 (R u78 Z492 78) 106),(R Z4092 u102 102),Z7639,(R u106 (R u78 Z492 78) 106)⟩,⟨(R u26 Z1313 26),(R (R Z4971 u87 87) u102 102),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u107 Z2227 107),(R Z5758 u124 124),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z3047 u124 124),Z7146,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4402 u87 87),Z7776,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 (R u78 Z1553 78) 93),(R Z5226 u87 87),(R u93 (R u78 Z1553 78) 93),(R u93 (R u78 Z1553 78) 93)⟩,⟨(R u113 Z2506 113),(R (R Z6252 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3373,(R (R Z7305 u16 16) u80 80),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z152,Z3680,(R (R Z7392 u16 16) u80 80),Z152⟩,⟨Z1102,Z4747,Z1102,Z1102⟩,⟨Z1864,Z5402,Z1864,Z1864⟩,⟨(R u113 Z2726 113),(R Z6873 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z344,Z3880,Z7508,Z344⟩,⟨Z1204,(R Z4876 u102 102),Z1204,Z1204⟩,⟨Z2055,(R (R Z5551 u87 87) u102 102),Z2055,Z2055⟩,⟨Z2871,Z7003,Z2871,Z2871⟩⟩,⟨⟨(R u107 Z556 107),Z4218,Z7663,(R u107 Z556 107)⟩,⟨(R Z1384 u28 28),Z5016,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u43 Z2251 43),(R Z5787 u124 124),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R (R u62 Z3179 62) u64 64),(R (R Z7181 u16 16) u80 80),(R (R u62 Z3179 62) u64 64),(R (R u62 Z3179 62) u64 64)⟩⟩,⟨⟨Z958,(R Z4504 u124 124),Z7812,Z958⟩,⟨(R u93 Z1601 93),Z5270,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u49 Z2523 49),(R Z6600 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3439,(R (R (R Z7322 u16 16) u28 28) u80 80),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3519,(R (R (R Z7343 u16 16) u28 28) u80 80),(R u65 Z27 65)⟩,⟨Z1005,Z4606,Z1005,Z1005⟩,⟨Z1656,Z5303,Z1656,Z1656⟩,⟨(R u49 Z2588 49),(R (R (R Z6769 u16 16) u28 28) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z189,Z3765,(R Z7424 u28 28),Z189⟩,⟨Z1128,(R Z4791 u102 102),Z1128,Z1128⟩,⟨Z1888,Z5450,Z1888,Z1888⟩,⟨Z2792,(R (R Z6925 u16 16) u80 80),Z2792,Z2792⟩⟩,⟨⟨(R Z377 u16 16),Z4010,Z7576,(R Z377 u16 16)⟩,⟨Z1224,(R Z4929 u102 102),Z1224,Z1224⟩,⟨Z2084,Z5663,Z2084,Z2084⟩,⟨Z2892,(R (R Z7060 u16 16) u80 80),Z2892,Z2892⟩⟩,⟨⟨(R Z614 u80 80),(R Z4315 u87 87),(R (R Z7696 u28 28) u64 64),(R Z614 u80 80)⟩,⟨Z1456,(R Z5048 u124 124),Z1456,Z1456⟩,⟨(R u45 Z2331 45),(R (R Z5829 u102 102) u124 124),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3262,Z7234,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3572,(R (R (R (R Z7361 u16 16) u28 28) u64 64) u80 80),(R u65 Z62 65)⟩,⟨Z1030,(R Z4648 u102 102),Z1030,Z1030⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5328 u87 87),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2647,Z6789,Z2647,Z2647⟩⟩,⟨⟨Z251,Z3820,(R Z7448 u28 28),Z251⟩,⟨Z1146,(R Z4816 u87 87),Z1146,Z1146⟩,⟨Z1967,(R Z5481 u102 102),Z1967,Z1967⟩,⟨Z2821,Z6950,Z2821,Z2821⟩⟩,⟨⟨(R Z403 u80 80),(R Z4039 u124 124),(R Z7604 u64 64),(R Z403 u80 80)⟩,⟨(R Z1251 u87 87),Z4954,(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨(R (R u106 (R Z2203 u105 105) 106) u110 110),Z5689,(R (R u106 (R Z2203 u105 105) 106) u110 110),(R (R u106 (R Z2203 u105 105) 106) u110 110)⟩,⟨Z2999,Z7110,Z2999,Z2999⟩⟩,⟨⟨(R Z749 u16 16),Z4356,(R Z7757 u28 28),(R Z749 u16 16)⟩,⟨(R u93 (R Z1513 u77 77) 93),(R Z5208 u87 87),(R u93 (R Z1513 u77 77) 93),(R u93 (R Z1513 u77 77) 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6072,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3325,(R (R Z7293 u16 16) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3639,(R (R Z7379 u16 16) u80 80),(R u65 Z116 65)⟩,⟨(R Z1067 u29 29),Z4718,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z1833,Z5383,Z1833,Z1833⟩,⟨Z2681,(R Z6828 u64 64),Z2681,Z2681⟩⟩,⟨⟨Z300,Z3862,Z7480,Z300⟩,⟨Z1163,Z4859,Z1163,Z1163⟩,⟨Z2038,(R Z5525 u87 87),Z2038,Z2038⟩,⟨Z2852,(R Z6982 u28 28),Z2852,Z2852⟩⟩,⟨⟨(R u106 (R u78 Z503 78) 106),Z4104,(R Z7647 u28 28),(R u106 (R u78 Z503 78) 106)⟩,⟨(R u26 Z1317 26),(R (R Z4976 u87 87) u124 124),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u107 Z2235 107),(R Z5764 u102 102),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R Z3077 u28 28) u64 64),(R Z7162 u64 64),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R u26 Z897 26),(R (R Z4409 u87 87) u124 124),Z7782,(R u26 Z897 26)⟩,⟨Z1578,(R Z5231 u87 87),Z1578,Z1578⟩,⟨(R u113 Z2510 113),(R (R Z6272 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3390,(R (R Z7309 u16 16) u80 80),Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z161,Z3686,(R (R (R Z7397 u16 16) u64 64) u80 80),Z161⟩,⟨Z1106,Z4769,Z1106,Z1106⟩,⟨Z1870,(R Z5412 u124 124),Z1870,Z1870⟩,⟨(R u62 Z2748 62),(R (R Z6885 u16 16) u80 80),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R Z350 u87 87),Z3884,(R Z7526 u28 28),(R Z350 u87 87)⟩,⟨Z1208,(R Z4882 u102 102),Z1208,Z1208⟩,⟨Z2059,(R (R Z5556 u87 87) u124 124),Z2059,Z2059⟩,⟨Z2875,(R Z7008 u64 64),Z2875,Z2875⟩⟩,⟨⟨Z567,Z4234,Z7669,Z567⟩,⟨Z1389,(R Z5021 u102 102),Z1389,Z1389⟩,⟨(R u107 (R u106 Z2272 106) 107),(R Z5795 u102 102),(R u107 (R u106 Z2272 106) 107),(R u107 (R u106 Z2272 106) 107)⟩,⟨(R (R u62 Z3184 62) u64 64),(R (R Z7185 u16 16) u80 80),(R (R u62 Z3184 62) u64 64),(R (R u62 Z3184 62) u64 64)⟩⟩,⟨⟨Z970,Z4556,Z7828,Z970⟩,⟨Z1608,Z5276,Z1608,Z1608⟩,⟨(R u49 Z2527 49),Z6716,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3464,(R (R Z7326 u16 16) u80 80),Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3491,(R (R Z7332 u16 16) u80 80),(R u1 Z4 1)⟩,⟨Z986,Z4570,Z7837,Z986⟩,⟨(R Z1623 u87 87),(R Z5282 u124 124),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u113 Z2550 113),(R Z6730 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z174,Z3719,Z7411,Z174⟩,⟨Z1111,(R Z4776 u102 102),Z1111,Z1111⟩,⟨Z1877,(R Z5422 u87 87),Z1877,Z1877⟩,⟨Z2757,(R Z6907 u28 28),Z2757,Z2757⟩⟩,⟨⟨Z356,Z3975,Z7534,Z356⟩,⟨Z1213,(R Z4895 u124 124),Z1213,Z1213⟩,⟨Z2064,(R (R (R Z5563 u87 87) u102 102) u124 124),Z2064,Z2064⟩,⟨Z2880,(R Z7033 u64 64),Z2880,Z2880⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4252,Z7678,(R (R Z590 u16 16) u28 28)⟩,⟨Z1394,Z5028,Z1394,Z1394⟩,⟨(R u45 Z2300 45),Z5807,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3235 u64 64),Z7191,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3528,(R (R Z7349 u16 16) u80 80),(R u65 Z34 65)⟩,⟨Z1017,(R Z4612 u124 124),Z1017,Z1017⟩,⟨Z1666,(R Z5311 u124 124),Z1666,Z1666⟩,⟨(R u113 Z2612 113),(R (R Z6775 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3793,Z7430,(R u1 Z195 1)⟩,⟨Z1134,(R Z4799 u87 87),Z1134,Z1134⟩,⟨(R u45 Z1899 45),Z5466,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2804,(R (R Z6930 u16 16) u80 80),Z2804,Z2804⟩⟩,⟨⟨Z383,(R Z4019 u102 102),(R Z7590 u28 28),Z383⟩,⟨Z1240,Z4936,Z1240,Z1240⟩,⟨Z2095,(R Z5669 u124 124),Z2095,Z2095⟩,⟨(R u113 Z2924 113),(R (R Z7066 u16 16) u80 80),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u45 Z633 45),Z4331,(R Z7733 u28 28),(R u45 Z633 45)⟩,⟨(R Z1464 u124 124),Z5193,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5843,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3310,(R Z7247 u64 64),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3613,(R (R Z7366 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z1035,Z4672,Z1035,Z1035⟩,⟨(R u106 Z1771 106),(R Z5335 u87 87),(R u106 Z1771 106),(R u106 Z1771 106)⟩,⟨Z2660,(R Z6808 u28 28),Z2660,Z2660⟩⟩,⟨⟨Z270,Z3827,Z7455,Z270⟩,⟨Z1152,(R Z4822 u87 87),Z1152,Z1152⟩,⟨Z2017,Z5489,Z2017,Z2017⟩,⟨(R Z2836 u87 87),Z6962,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u65 Z434 65),Z4060,Z7619,(R u65 Z434 65)⟩,⟨(R u26 Z1258 26),Z4961,(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨(R u43 Z2213 43),(R Z5702 u124 124),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u43 Z3016 43),Z7137,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R Z776 u77 77),(R Z4374 u87 87),(R Z7764 u28 28),(R Z776 u77 77)⟩,⟨Z1519,Z5215,Z1519,Z1519⟩,⟨(R (R Z2485 u80 80) u110 110),(R (R Z6172 u16 16) u80 80),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,⟨Z3339,(R (R Z7298 u16 16) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3656,(R (R Z7385 u16 16) u80 80),(R u65 Z127 65)⟩,⟨Z1095,(R Z4737 u87 87),Z1095,Z1095⟩,⟨Z1856,(R Z5390 u102 102),Z1856,Z1856⟩,⟨(R u113 Z2712 113),Z6850,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z323,Z3873,(R Z7491 u28 28),Z323⟩,⟨Z1168,(R Z4865 u124 124),Z1168,Z1168⟩,⟨Z2048,(R Z5542 u87 87),Z2048,Z2048⟩,⟨(R Z2864 u64 64),(R Z6994 u28 28),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u43 Z531 43),Z4193,Z7653,(R u43 Z531 43)⟩,⟨(R (R u26 Z1329 26) u28 28),Z4997,(R (R u26 Z1329 26) u28 28),(R (R u26 Z1329 26) u28 28)⟩,⟨(R u107 Z2240 107),(R Z5771 u124 124),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u62 (R u45 Z3113 45) 62),(R (R Z7174 u16 16) u80 80),(R u62 (R u45 Z3113 45) 62),(R u62 (R u45 Z3113 45) 62)⟩⟩,⟨⟨(R Z931 u90 90),Z4477,Z7788,(R Z931 u90 90)⟩,⟨Z1589,(R Z5250 u102 102),Z1589,Z1589⟩,⟨(R u113 Z2515 113),(R Z6348 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3399,(R (R Z7315 u16 16) u80 80),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3500,(R (R Z7336 u16 16) u80 80),(R u65 Z20 65)⟩,⟨Z992,(R Z4578 u124 124),(R Z7845 u64 64),Z992⟩,⟨(R (R Z1647 u28 28) u64 64),(R Z5288 u102 102),(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨(R u113 Z2554 113),Z6755,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z178,Z3758,Z7417,Z178⟩,⟨Z1115,(R Z4781 u124 124),Z1115,Z1115⟩,⟨Z1881,(R Z5427 u87 87),Z1881,Z1881⟩,⟨(R Z2782 u126 126),(R (R Z6918 u16 16) u80 80),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z363,Z3984,Z7567,Z363⟩,⟨Z1217,(R Z4902 u124 124),Z1217,Z1217⟩,⟨Z2068,(R Z5571 u87 87),Z2068,Z2068⟩,⟨Z2884,(R (R Z7053 u16 16) u80 80),Z2884,Z2884⟩⟩,⟨⟨Z599,Z4266,Z7683,Z599⟩,⟨Z1403,(R (R Z5033 u102 102) u124 124),Z1403,Z1403⟩,⟨(R u45 Z2309 45),Z5813,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3241,Z7200,Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3545,(R (R (R Z7354 u16 16) u28 28) u80 80),(R u1 Z38 1)⟩,⟨Z1022,(R Z4624 u102 102),Z1022,Z1022⟩,⟨(R Z1674 u80 80),Z5318,(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R u113 Z2617 113),Z6779,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3800,Z7435,(R u65 Z226 65)⟩,⟨Z1138,(R Z4805 u102 102),Z1138,Z1138⟩,⟨Z1955,Z5472,Z1955,Z1955⟩,⟨Z2810,Z6935,Z2810,Z2810⟩⟩,⟨⟨Z391,Z4031,(R Z7595 u28 28),Z391⟩,⟨Z1244,(R Z4944 u102 102),Z1244,Z1244⟩,⟨(R Z2101 u102 102),Z5679,(R Z2101 u102 102),(R Z2101 u102 102)⟩,⟨(R Z2942 u105 105),Z7077,(R Z2942 u105 105),(R Z2942 u105 105)⟩⟩,⟨⟨(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110),(R Z4338 u102 102),(R Z7739 u28 28),(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110)⟩,⟨(R u93 Z1496 93),Z5199,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5865,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R Z3314 u126 126),Z7263,(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3617,(R (R Z7371 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z1041,(R Z4700 u124 124),Z1041,Z1041⟩,⟨(R u43 Z1789 43),Z5362,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2673,Z6813,Z2673,Z2673⟩⟩,⟨⟨(R u78 Z275 78),Z3831,Z7459,(R u78 Z275 78)⟩,⟨Z1156,Z4840,Z1156,Z1156⟩,⟨Z2022,(R Z5500 u124 124),Z2022,Z2022⟩,⟨Z2840,Z6971,Z2840,Z2840⟩⟩,⟨⟨Z459,(R Z4068 u87 87),Z7628,Z459⟩,⟨(R u93 Z1293 93),(R Z4967 u87 87),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u43 Z2223 43),Z5754,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u107 Z3042 107),Z7141,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4389 u87 87) u102 102),Z7772,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u62 (R u26 Z1537 26) 62),Z5221,(R u62 (R u26 Z1537 26) 62),(R u62 (R u26 Z1537 26) 62)⟩,⟨(R u49 Z2495 49),(R (R Z6244 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3357,(R (R Z7302 u16 16) u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z141,Z3674,(R (R Z7389 u16 16) u80 80),Z141⟩,⟨Z1099,(R Z4743 u102 102),Z1099,Z1099⟩,⟨Z1861,(R Z5396 u102 102),Z1861,Z1861⟩,⟨(R u113 Z2719 113),(R Z6855 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z333,Z3877,Z7503,Z333⟩,⟨Z1201,Z4872,Z1201,Z1201⟩,⟨Z2052,(R Z5547 u87 87),Z2052,Z2052⟩,⟨Z2868,(R (R Z7000 u28 28) u64 64),Z2868,Z2868⟩⟩,⟨⟨(R u107 Z548 107),(R Z4198 u87 87),Z7657,(R u107 Z548 107)⟩,⟨Z1360,Z5012,Z1360,Z1360⟩,⟨(R u43 Z2248 43),Z5782,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7178 u16 16) u28 28) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z936,Z4496,(R Z7793 u64 64),Z936⟩,⟨(R Z1594 u29 29),Z5257,(R Z1594 u29 29),(R Z1594 u29 29)⟩,⟨(R u113 Z2519 113),(R Z6549 u28 28),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3434,(R (R (R Z7319 u16 16) u64 64) u80 80),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3510,(R (R Z7340 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z999,Z4596,(R Z7851 u64 64),Z999⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),Z5294,(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2558 113),(R (R Z6766 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z186,Z3762,Z7421,Z186⟩,⟨Z1125,Z4787,Z1125,Z1125⟩,⟨Z1885,Z5445,Z1885,Z1885⟩,⟨(R (R Z2786 u102 102) u126 126),(R (R (R Z6922 u16 16) u28 28) u80 80),(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩⟩,⟨⟨Z372,(R Z3996 u87 87),Z7572,Z372⟩,⟨Z1221,Z4925,Z1221,Z1221⟩,⟨Z2081,(R (R Z5581 u87 87) u124 124),Z2081,Z2081⟩,⟨Z2888,(R (R Z7057 u16 16) u80 80),Z2888,Z2888⟩⟩,⟨⟨Z611,Z4310,(R Z7688 u28 28),Z611⟩,⟨Z1444,(R Z5039 u124 124),Z1444,Z1444⟩,⟨(R u109 Z2320 109),(R (R Z5820 u102 102) u124 124),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3258,Z7223,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3561,(R (R (R Z7358 u16 16) u28 28) u80 80),(R u1 Z43 1)⟩,⟨Z1027,(R (R Z4639 u102 102) u124 124),Z1027,Z1027⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5323,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2642,Z6784,Z2642,Z2642⟩⟩,⟨⟨(R u65 Z239 65),Z3816,(R Z7444 u28 28),(R u65 Z239 65)⟩,⟨Z1143,(R Z4810 u124 124),Z1143,Z1143⟩,⟨Z1964,Z5477,Z1964,Z1964⟩,⟨Z2816,(R Z6945 u64 64),Z2816,Z2816⟩⟩,⟨⟨(R Z400 u80 80),Z4036,Z7600,(R Z400 u80 80)⟩,⟨(R Z1248 u87 87),(R Z4949 u124 124),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R u106 Z2197 106),(R (R Z5684 u102 102) u124 124),(R u106 Z2197 106),(R u106 Z2197 106)⟩,⟨(R u62 (R u26 Z2959 26) 62),Z7098,(R u62 (R u26 Z2959 26) 62),(R u62 (R u26 Z2959 26) 62)⟩⟩,⟨⟨(R Z746 u16 16),Z4350,(R Z7750 u28 28),(R Z746 u16 16)⟩,⟨(R u93 Z1503 93),Z5204,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R Z2457 u16 16),(R (R Z6040 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3319,(R Z7286 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3632,(R (R (R Z7376 u16 16) u64 64) u80 80),(R u1 Z100 1)⟩,⟨(R Z1063 u29 29),Z4708,(R Z1063 u29 29),(R Z1063 u29 29)⟩,⟨(R u107 Z1827 107),Z5378,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R Z2678 u124 124),Z6823,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u78 Z287 78),Z3859,Z7474,(R u78 Z287 78)⟩,⟨Z1160,Z4845,Z1160,Z1160⟩,⟨Z2032,(R Z5507 u124 124),Z2032,Z2032⟩,⟨Z2846,Z6977,Z2846,Z2846⟩⟩,⟨⟨(R u78 Z496 78),Z4096,(R Z7642 u64 64),(R u78 Z496 78)⟩,⟨(R u26 Z1314 26),(R Z4972 u87 87),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u107 Z2228 107),Z5760,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z3073 u64 64),Z7148,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4404 u87 87),Z7777,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u78 Z1559 78),(R (R Z5227 u87 87) u102 102),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u113 Z2507 113),(R (R (R Z6256 u16 16) u28 28) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3375,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z158,Z3682,(R (R Z7393 u16 16) u80 80),Z158⟩,⟨Z1103,(R Z4748 u124 124),Z1103,Z1103⟩,⟨Z1866,Z5408,Z1866,Z1866⟩,⟨Z2731,Z6874,Z2731,Z2731⟩⟩,⟨⟨(R Z347 u87 87),Z3881,(R Z7511 u64 64),(R Z347 u87 87)⟩,⟨Z1205,(R Z4878 u102 102),Z1205,Z1205⟩,⟨Z2056,(R Z5552 u87 87),Z2056,Z2056⟩,⟨Z2872,Z7004,Z2872,Z2872⟩⟩,⟨⟨(R u107 Z557 107),Z4220,Z7665,(R u107 Z557 107)⟩,⟨(R Z1385 u28 28),Z5017,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u43 Z2252 43),(R Z5791 u102 102),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R (R u62 Z3180 62) u64 64),(R (R Z7182 u16 16) u80 80),(R (R u62 Z3180 62) u64 64),(R (R u62 Z3180 62) u64 64)⟩⟩,⟨⟨Z959,Z4553,Z7819,Z959⟩,⟨(R u93 Z1602 93),Z5272,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u49 Z2524 49),Z6673,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3460,(R (R Z7323 u16 16) u80 80),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3521,(R (R Z7344 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z1008,Z4608,Z1008,Z1008⟩,⟨Z1658,(R Z5304 u124 124),Z1658,Z1658⟩,⟨(R u113 Z2602 113),(R (R Z6770 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z190,Z3767,Z7425,Z190⟩,⟨Z1129,Z4794,Z1129,Z1129⟩,⟨Z1889,(R Z5451 u124 124),Z1889,Z1889⟩,⟨Z2795,(R (R Z6926 u16 16) u80 80),Z2795,Z2795⟩⟩,⟨⟨(R Z378 u16 16),Z4011,(R Z7577 u64 64),(R Z378 u16 16)⟩,⟨Z1226,Z4930,Z1226,Z1226⟩,⟨Z2085,(R Z5664 u102 102),Z2085,Z2085⟩,⟨Z2893,(R (R Z7062 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨Z615,(R Z4316 u87 87),Z7703,Z615⟩,⟨(R Z1460 u90 90),Z5050,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z5831 u102 102),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3263,(R Z7237 u64 64),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3575,(R (R Z7362 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z1031,Z4656,Z1031,Z1031⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5330 u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2648,Z6794,Z2648,Z2648⟩⟩,⟨⟨Z260,Z3821,(R Z7449 u28 28),Z260⟩,⟨Z1147,(R Z4817 u87 87),Z1147,Z1147⟩,⟨Z1968,(R Z5483 u102 102),Z1968,Z1968⟩,⟨Z2827,(R Z6958 u64 64),Z2827,Z2827⟩⟩,⟨⟨(R Z404 u80 80),(R Z4040 u124 124),Z7612,(R Z404 u80 80)⟩,⟨(R Z1252 u87 87),Z4956,(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨(R (R u106 (R Z2204 u105 105) 106) u110 110),(R Z5690 u124 124),(R (R u106 (R Z2204 u105 105) 106) u110 110),(R (R u106 (R Z2204 u105 105) 106) u110 110)⟩,⟨(R u43 Z3002 43),Z7114,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z767,(R Z4358 u124 124),(R Z7759 u28 28),Z767⟩,⟨(R u93 (R Z1515 u77 77) 93),Z5210,(R u93 (R Z1515 u77 77) 93),(R u93 (R Z1515 u77 77) 93)⟩,⟨Z2478,Z6076,Z2478,Z2478⟩,⟨Z3327,(R (R Z7294 u16 16) u80 80),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3641,(R (R Z7381 u16 16) u80 80),(R u65 Z117 65)⟩,⟨(R Z1068 u29 29),(R Z4728 u124 124),(R Z1068 u29 29),(R Z1068 u29 29)⟩,⟨Z1837,Z5385,Z1837,Z1837⟩,⟨(R u49 Z2682 49),(R Z6839 u28 28),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z308,Z3863,Z7483,Z308⟩,⟨Z1164,(R Z4860 u102 102),Z1164,Z1164⟩,⟨Z2043,(R Z5527 u87 87),Z2043,Z2043⟩,⟨Z2853,Z6988,Z2853,Z2853⟩⟩,⟨⟨Z512,Z4106,(R Z7648 u28 28),Z512⟩,⟨(R u26 Z1324 26),(R Z4978 u87 87),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u107 Z2236 107),(R (R Z5765 u102 102) u124 124),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R Z3078 u28 28) u64 64),(R Z7166 u64 64),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨Z906,(R (R Z4411 u87 87) u124 124),Z7783,Z906⟩,⟨Z1579,(R (R Z5232 u87 87) u124 124),Z1579,Z1579⟩,⟨(R u113 Z2511 113),(R (R Z6280 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3392,(R (R (R Z7310 u16 16) u28 28) u80 80),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z162,Z3688,Z7399,Z162⟩,⟨Z1107,(R Z4770 u87 87),Z1107,Z1107⟩,⟨Z1873,Z5414,Z1873,Z1873⟩,⟨(R u62 Z2749 62),Z6892,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R Z351 u87 87),Z3885,(R Z7527 u28 28),(R Z351 u87 87)⟩,⟨Z1209,Z4884,Z1209,Z1209⟩,⟨Z2060,(R Z5558 u87 87),Z2060,Z2060⟩,⟨Z2876,Z7012,Z2876,Z2876⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4236,Z7673,(R (R Z586 u16 16) u28 28)⟩,⟨Z1390,Z5022,Z1390,Z1390⟩,⟨(R u107 Z2273 107),Z5797,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3211,(R (R Z7186 u16 16) u80 80),Z3211,Z3211⟩⟩,⟨⟨Z982,(R Z4558 u102 102),(R Z7829 u64 64),Z982⟩,⟨(R u93 Z1610 93),(R Z5277 u102 102),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u49 Z2528 49),Z6719,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3465,(R (R Z7327 u16 16) u80 80),Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3495,(R (R (R Z7333 u16 16) u28 28) u80 80),(R u1 Z8 1)⟩,⟨(R Z988 u87 87),Z4572,(R Z7839 u64 64),(R Z988 u87 87)⟩,⟨Z1625,Z5284,Z1625,Z1625⟩,⟨(R u113 Z2551 113),(R (R Z6732 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z175,Z3721,Z7412,Z175⟩,⟨Z1112,Z4777,Z1112,Z1112⟩,⟨Z1878,(R (R Z5423 u87 87) u102 102),Z1878,Z1878⟩,⟨Z2764,Z6913,Z2764,Z2764⟩⟩,⟨⟨Z357,Z3976,Z7536,Z357⟩,⟨Z1214,Z4897,Z1214,Z1214⟩,⟨Z2065,(R (R Z5565 u87 87) u102 102),Z2065,Z2065⟩,⟨Z2881,(R Z7035 u64 64),Z2881,Z2881⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4254,Z7679,(R (R Z591 u16 16) u28 28)⟩,⟨Z1395,(R Z5029 u102 102),Z1395,Z1395⟩,⟨(R u45 Z2301 45),(R Z5808 u124 124),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3236 u64 64),(R Z7192 u28 28),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3531,(R (R Z7351 u16 16) u80 80),Z35⟩,⟨Z1018,Z4617,Z1018,Z1018⟩,⟨Z1669,(R Z5313 u87 87),Z1669,Z1669⟩,⟨(R u113 Z2613 113),(R (R Z6776 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3794,Z7432,(R u1 Z200 1)⟩,⟨Z1135,Z4801,Z1135,Z1135⟩,⟨(R u109 Z1930 109),Z5468,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2807,(R (R (R Z6931 u16 16) u64 64) u80 80),Z2807,Z2807⟩⟩,⟨⟨Z385,(R Z4020 u102 102),(R Z7591 u28 28),Z385⟩,⟨Z1241,Z4937,Z1241,Z1241⟩,⟨(R Z2097 u102 102),Z5671,(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨(R u113 Z2928 113),(R (R (R Z7067 u16 16) u64 64) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u78 Z714 78),Z4332,(R Z7735 u28 28),(R u78 Z714 78)⟩,⟨(R (R Z1465 u90 90) u124 124),(R Z5194 u87 87),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z5847 u124 124),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R (R Z3311 u124 124) u126 126),(R Z7248 u28 28),(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3614,(R (R Z7367 u16 16) u80 80),(R u65 Z68 65)⟩,⟨Z1037,Z4694,Z1037,Z1037⟩,⟨(R u106 Z1772 106),(R Z5336 u87 87),(R u106 Z1772 106),(R u106 Z1772 106)⟩,⟨Z2661,Z6809,Z2661,Z2661⟩⟩,⟨⟨(R Z271 u14 14),Z3828,Z7456,(R Z271 u14 14)⟩,⟨Z1153,(R (R Z4823 u87 87) u124 124),Z1153,Z1153⟩,⟨Z2018,Z5490,Z2018,Z2018⟩,⟨(R Z2837 u87 87),Z6966,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u65 Z440 65),Z4062,Z7623,(R u65 Z440 65)⟩,⟨Z1270,Z4962,Z1270,Z1270⟩,⟨(R u43 Z2214 43),Z5704,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u43 Z3018 43),Z7138,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4376 u87 87),(R (R Z7765 u28 28) u64 64),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u26 Z1530 26),Z5217,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R Z2486 u80 80),(R Z6232 u64 64),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3351,(R (R Z7299 u16 16) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3660,(R (R Z7386 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z1096,Z4739,Z1096,Z1096⟩,⟨Z1857,(R Z5392 u102 102),Z1857,Z1857⟩,⟨(R u113 Z2713 113),Z6851,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z328,Z3874,Z7492,Z328⟩,⟨Z1169,Z4867,Z1169,Z1169⟩,⟨Z2049,(R (R Z5543 u87 87) u102 102),Z2049,Z2049⟩,⟨(R Z2865 u64 64),(R Z6996 u28 28),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u107 Z542 107),Z4194,Z7654,(R u107 Z542 107)⟩,⟨(R (R u26 Z1330 26) u28 28),Z4998,(R (R u26 Z1330 26) u28 28),(R (R u26 Z1330 26) u28 28)⟩,⟨(R u107 (R Z2241 u105 105) 107),Z5773,(R u107 (R Z2241 u105 105) 107),(R u107 (R Z2241 u105 105) 107)⟩,⟨(R u109 Z3143 109),(R (R Z7175 u16 16) u80 80),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z932,Z4478,(R Z7790 u64 64),Z932⟩,⟨Z1590,Z5253,Z1590,Z1590⟩,⟨(R u113 Z2516 113),(R Z6492 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3413,(R (R Z7316 u16 16) u80 80),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3501,(R (R Z7337 u16 16) u80 80),(R u65 Z21 65)⟩,⟨Z993,(R Z4580 u124 124),(R Z7847 u64 64),Z993⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R Z5289 u102 102) u124 124),(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2555 113),(R Z6763 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z179,Z3759,Z7418,Z179⟩,⟨Z1121,Z4783,Z1121,Z1121⟩,⟨Z1882,(R (R Z5428 u87 87) u124 124),Z1882,Z1882⟩,⟨(R Z2783 u102 102),(R (R Z6919 u16 16) u80 80),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z365,Z3990,(R Z7568 u28 28),Z365⟩,⟨Z1218,Z4921,Z1218,Z1218⟩,⟨Z2069,(R Z5577 u87 87),Z2069,Z2069⟩,⟨Z2885,(R (R Z7054 u16 16) u80 80),Z2885,Z2885⟩⟩,⟨⟨Z605,Z4274,(R Z7684 u64 64),Z605⟩,⟨Z1409,(R Z5035 u102 102),Z1409,Z1409⟩,⟨(R u45 Z2310 45),(R Z5815 u124 124),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3242,(R Z7201 u64 64),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3546,(R (R (R Z7355 u16 16) u28 28) u80 80),(R u1 Z39 1)⟩,⟨Z1023,(R Z4630 u102 102),Z1023,Z1023⟩,⟨(R Z1675 u80 80),(R Z5319 u102 102),(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨Z2628,Z6780,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z227 65),Z3810,Z7440,(R u65 Z227 65)⟩,⟨Z1139,Z4806,Z1139,Z1139⟩,⟨Z1956,(R Z5473 u102 102),Z1956,Z1956⟩,⟨Z2811,(R Z6936 u28 28),Z2811,Z2811⟩⟩,⟨⟨Z392,Z4032,(R (R Z7596 u28 28) u64 64),Z392⟩,⟨Z1245,Z4945,Z1245,Z1245⟩,⟨(R u45 (R u43 Z2113 43) 45),(R Z5680 u102 102),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z2946,Z7078,Z2946,Z2946⟩⟩,⟨⟨(R (R u78 (R Z722 u77 77) 78) u110 110),(R Z4340 u102 102),(R (R Z7740 u28 28) u64 64),(R (R u78 (R Z722 u77 77) 78) u110 110)⟩,⟨(R u93 Z1497 93),(R Z5200 u102 102),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z5867 u124 124),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R Z3315 u124 124),(R Z7264 u64 64),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩⟩,⟨⟨⟨Z88,Z3618,(R (R Z7372 u16 16) u80 80),Z88⟩,⟨Z1042,Z4705,Z1042,Z1042⟩,⟨(R u107 Z1815 107),Z5373,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R Z2675 u124 124),Z6814,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z276,Z3833,(R Z7460 u64 64),Z276⟩,⟨Z1157,(R Z4841 u102 102),Z1157,Z1157⟩,⟨Z2023,Z5502,Z2023,Z2023⟩,⟨Z2841,(R Z6972 u28 28),Z2841,Z2841⟩⟩,⟨⟨(R (R Z481 u14 14) u42 42),Z4082,(R Z7629 u64 64),(R (R Z481 u14 14) u42 42)⟩,⟨(R Z1304 u90 90),(R Z4969 u87 87),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u43 Z2224 43),Z5756,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u107 Z3044 107),Z7142,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4391 u87 87) u102 102),Z7773,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1547 93),(R Z5223 u87 87),(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u49 Z2497 49),(R (R Z6245 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3359,(R (R Z7303 u16 16) u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z146,Z3677,(R (R Z7390 u16 16) u80 80),Z146⟩,⟨Z1100,Z4744,Z1100,Z1100⟩,⟨Z1862,Z5398,Z1862,Z1862⟩,⟨(R u113 Z2720 113),Z6865,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z335,Z3878,Z7504,Z335⟩,⟨Z1202,(R Z4873 u124 124),Z1202,Z1202⟩,⟨Z2053,(R (R Z5548 u87 87) u124 124),Z2053,Z2053⟩,⟨Z2869,Z7001,Z2869,Z2869⟩⟩,⟨⟨(R u107 Z551 107),(R Z4200 u87 87),(R Z7659 u64 64),(R u107 Z551 107)⟩,⟨Z1371,(R Z5013 u102 102),Z1371,Z1371⟩,⟨(R u43 Z2249 43),(R Z5783 u124 124),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7179 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z941,Z4498,(R Z7795 u64 64),Z941⟩,⟨(R Z1598 u29 29),Z5268,(R Z1598 u29 29),(R Z1598 u29 29)⟩,⟨(R u113 Z2521 113),(R Z6561 u28 28),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3436,(R (R Z7320 u16 16) u80 80),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3512,(R (R Z7341 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z1001,Z4602,Z1001,Z1001⟩,⟨Z1653,(R Z5295 u124 124),Z1653,Z1653⟩,⟨(R u49 Z2576 49),(R (R Z6767 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z187,Z3763,(R Z7422 u64 64),Z187⟩,⟨Z1126,Z4789,Z1126,Z1126⟩,⟨Z1886,(R Z5446 u102 102),Z1886,Z1886⟩,⟨Z2787,(R (R Z6923 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R Z375 u16 16),Z4002,Z7573,(R Z375 u16 16)⟩,⟨Z1222,Z4927,Z1222,Z1222⟩,⟨Z2082,(R Z5583 u87 87),Z2082,Z2082⟩,⟨Z2889,(R (R (R Z7058 u16 16) u28 28) u80 80),Z2889,Z2889⟩⟩,⟨⟨(R Z612 u80 80),(R Z4313 u87 87),(R Z7693 u28 28),(R Z612 u80 80)⟩,⟨Z1445,Z5041,Z1445,Z1445⟩,⟨(R u109 Z2325 109),(R Z5822 u102 102),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3260,(R Z7226 u64 64),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3564,(R (R (R Z7359 u16 16) u28 28) u80 80),(R u1 Z44 1)⟩,⟨Z1028,(R (R Z4640 u102 102) u124 124),Z1028,Z1028⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5324 u124 124),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2645,Z6786,Z2645,Z2645⟩⟩,⟨⟨(R Z244 u77 77),Z3817,(R Z7445 u28 28),(R Z244 u77 77)⟩,⟨Z1144,Z4812,Z1144,Z1144⟩,⟨Z1965,(R Z5478 u124 124),Z1965,Z1965⟩,⟨Z2818,Z6947,Z2818,Z2818⟩⟩,⟨⟨(R Z401 u80 80),(R Z4037 u124 124),Z7601,(R Z401 u80 80)⟩,⟨(R Z1249 u87 87),Z4951,(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨(R u106 Z2201 106),(R Z5686 u102 102),(R u106 Z2201 106),(R u106 Z2201 106)⟩,⟨(R u62 (R u26 Z2964 26) 62),Z7103,(R u62 (R u26 Z2964 26) 62),(R u62 (R u26 Z2964 26) 62)⟩⟩,⟨⟨(R Z747 u16 16),Z4352,(R (R Z7753 u28 28) u64 64),(R Z747 u16 16)⟩,⟨(R u93 Z1507 93),(R Z5205 u124 124),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6048,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3321,(R Z7289 u64 64),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3633,(R (R Z7377 u16 16) u80 80),(R u1 Z102 1)⟩,⟨(R Z1064 u29 29),(R Z4710 u124 124),(R Z1064 u29 29),(R Z1064 u29 29)⟩,⟨(R u107 Z1828 107),(R Z5379 u124 124),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R Z2679 u124 124),Z6824,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u78 Z290 78),Z3860,Z7475,(R u78 Z290 78)⟩,⟨Z1161,(R Z4846 u124 124),Z1161,Z1161⟩,⟨Z2034,(R Z5523 u87 87),Z2034,Z2034⟩,⟨Z2847,Z6978,Z2847,Z2847⟩⟩,⟨⟨(R u106 (R u78 Z498 78) 106),Z4101,(R Z7643 u28 28),(R u106 (R u78 Z498 78) 106)⟩,⟨(R u26 Z1315 26),(R Z4974 u87 87),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u107 Z2229 107),(R Z5761 u102 102),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R (R Z3074 u28 28) u64 64),(R Z7151 u64 64),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨Z883,(R Z4406 u87 87),Z7779,Z883⟩,⟨Z1572,(R Z5228 u87 87),Z1572,Z1572⟩,⟨(R u113 Z2508 113),(R (R Z6260 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3378,(R (R Z7307 u16 16) u80 80),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z159,Z3683,(R (R (R Z7394 u16 16) u64 64) u80 80),Z159⟩,⟨Z1104,Z4750,Z1104,Z1104⟩,⟨Z1867,(R Z5409 u124 124),Z1867,Z1867⟩,⟨Z2734,(R Z6877 u64 64),Z2734,Z2734⟩⟩,⟨⟨Z348,Z3882,(R Z7522 u28 28),Z348⟩,⟨Z1206,(R Z4879 u102 102),Z1206,Z1206⟩,⟨Z2057,(R Z5554 u87 87),Z2057,Z2057⟩,⟨Z2873,Z7005,Z2873,Z2873⟩⟩,⟨⟨(R u107 Z558 107),(R Z4224 u102 102),Z7667,(R u107 Z558 107)⟩,⟨Z1387,(R Z5018 u124 124),Z1387,Z1387⟩,⟨(R u107 (R u106 Z2269 106) 107),(R Z5792 u102 102),(R u107 (R u106 Z2269 106) 107),(R u107 (R u106 Z2269 106) 107)⟩,⟨(R (R u62 Z3181 62) u64 64),(R (R Z7183 u16 16) u80 80),(R (R u62 Z3181 62) u64 64),(R (R u62 Z3181 62) u64 64)⟩⟩,⟨⟨Z960,Z4554,(R Z7822 u64 64),Z960⟩,⟨Z1604,Z5273,Z1604,Z1604⟩,⟨(R u49 Z2525 49),(R Z6700 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3462,(R (R Z7324 u16 16) u80 80),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3522,(R (R Z7345 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R Z1010 u28 28),(R Z4609 u124 124),(R Z1010 u28 28),(R Z1010 u28 28)⟩,⟨Z1660,Z5306,Z1660,Z1660⟩,⟨(R u113 Z2603 113),(R (R Z6771 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z191,Z3769,Z7426,Z191⟩,⟨Z1131,Z4795,Z1131,Z1131⟩,⟨Z1890,Z5453,Z1890,Z1890⟩,⟨Z2796,(R (R Z6927 u16 16) u80 80),Z2796,Z2796⟩⟩,⟨⟨(R Z379 u16 16),Z4012,(R Z7578 u28 28),(R Z379 u16 16)⟩,⟨Z1227,Z4932,Z1227,Z1227⟩,⟨Z2092,Z5665,Z2092,Z2092⟩,⟨(R u49 Z2902 49),(R (R Z7063 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z616 u80 80),Z4322,(R Z7704 u64 64),(R Z616 u80 80)⟩,⟨(R (R Z1461 u90 90) u124 124),(R Z5051 u124 124),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z5832 u102 102) u124 124),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3298,(R Z7238 u28 28),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3578,(R (R Z7363 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z1032,(R Z4661 u124 124),Z1032,Z1032⟩,⟨Z1731,(R Z5331 u87 87),Z1731,Z1731⟩,⟨Z2650,Z6797,Z2650,Z2650⟩⟩,⟨⟨Z263,Z3823,(R Z7451 u28 28),Z263⟩,⟨Z1149,(R (R Z4818 u87 87) u102 102),Z1149,Z1149⟩,⟨Z1969,(R Z5484 u102 102),Z1969,Z1969⟩,⟨Z2830,Z6959,Z2830,Z2830⟩⟩,⟨⟨(R Z405 u80 80),Z4047,Z7613,(R Z405 u80 80)⟩,⟨Z1253,Z4957,Z1253,Z1253⟩,⟨(R u106 (R Z2205 u105 105) 106),Z5698,(R u106 (R Z2205 u105 105) 106),(R u106 (R Z2205 u105 105) 106)⟩,⟨(R u43 Z3005 43),(R Z7128 u28 28),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R Z4360 u124 124),(R Z7761 u28 28),(R (R Z772 u77 77) u80 80)⟩,⟨(R u93 (R Z1516 u77 77) 93),Z5212,(R u93 (R Z1516 u77 77) 93),(R u93 (R Z1516 u77 77) 93)⟩,⟨(R Z2482 u110 110),Z6084,(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3328,(R (R Z7295 u16 16) u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3652,(R (R (R Z7382 u16 16) u64 64) u80 80),(R u65 Z118 65)⟩,⟨(R u93 Z1076 93),Z4734,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1849,Z5386,Z1849,Z1849⟩,⟨(R u49 Z2688 49),(R Z6844 u28 28),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z309,Z3864,Z7484,Z309⟩,⟨Z1165,Z4861,Z1165,Z1165⟩,⟨Z2044,(R Z5528 u87 87),Z2044,Z2044⟩,⟨Z2856,(R Z6991 u64 64),Z2856,Z2856⟩⟩,⟨⟨(R u43 Z519 43),Z4108,(R Z7649 u28 28),(R u43 Z519 43)⟩,⟨(R u26 Z1325 26),Z4992,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u107 Z2237 107),(R Z5767 u102 102),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3105,Z7167,Z3105,Z3105⟩⟩,⟨⟨Z921,(R (R Z4412 u87 87) u124 124),Z7784,Z921⟩,⟨Z1580,(R Z5234 u87 87),Z1580,Z1580⟩,⟨(R u113 Z2512 113),(R (R Z6288 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3394,(R (R Z7311 u16 16) u80 80),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z164,Z3691,(R Z7401 u28 28),Z164⟩,⟨Z1108,Z4772,Z1108,Z1108⟩,⟨Z1874,(R Z5416 u124 124),Z1874,Z1874⟩,⟨Z2750,Z6893,Z2750,Z2750⟩⟩,⟨⟨(R Z352 u87 87),Z3886,Z7531,(R Z352 u87 87)⟩,⟨Z1210,Z4885,Z1210,Z1210⟩,⟨Z2061,(R (R Z5559 u87 87) u102 102),Z2061,Z2061⟩,⟨Z2877,(R Z7015 u64 64),Z2877,Z2877⟩⟩,⟨⟨(R Z587 u16 16),Z4238,Z7674,(R Z587 u16 16)⟩,⟨Z1391,Z5024,Z1391,Z1391⟩,⟨(R u107 Z2275 107),Z5798,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3229,(R (R (R Z7187 u16 16) u64 64) u80 80),Z3229,Z3229⟩⟩,⟨⟨(R Z983 u87 87),(R Z4560 u102 102),Z7833,(R Z983 u87 87)⟩,⟨(R u93 Z1611 93),Z5278,(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u49 Z2529 49),(R Z6721 u28 28),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3467,(R (R Z7328 u16 16) u80 80),Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3496,(R (R Z7334 u16 16) u80 80),(R u1 Z18 1)⟩,⟨Z989,Z4574,(R Z7842 u64 64),Z989⟩,⟨Z1627,(R Z5285 u102 102),Z1627,Z1627⟩,⟨(R u113 Z2552 113),Z6739,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z176,Z3722,(R Z7413 u28 28),Z176⟩,⟨Z1113,Z4779,Z1113,Z1113⟩,⟨Z1879,(R Z5424 u87 87),Z1879,Z1879⟩,⟨Z2773,(R Z6916 u64 64),Z2773,Z2773⟩⟩,⟨⟨Z359,Z3982,(R Z7538 u64 64),Z359⟩,⟨Z1215,(R Z4898 u124 124),Z1215,Z1215⟩,⟨Z2066,(R Z5567 u87 87),Z2066,Z2066⟩,⟨Z2882,(R Z7036 u64 64),Z2882,Z2882⟩⟩,⟨⟨Z593,Z4256,(R Z7681 u64 64),Z593⟩,⟨Z1397,(R Z5031 u102 102),Z1397,Z1397⟩,⟨(R u45 Z2306 45),Z5810,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3237,Z7193,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3536,(R (R (R Z7352 u16 16) u64 64) u80 80),(R u1 Z36 1)⟩,⟨Z1020,Z4618,Z1020,Z1020⟩,⟨(R Z1672 u80 80),Z5315,(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨(R u113 Z2614 113),(R (R Z6777 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3795,(R Z7433 u64 64),(R u1 Z206 1)⟩,⟨Z1136,Z4803,Z1136,Z1136⟩,⟨(R u109 Z1931 109),Z5469,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2808,Z6933,Z2808,Z2808⟩⟩,⟨⟨Z386,Z4023,(R Z7592 u28 28),Z386⟩,⟨Z1242,(R Z4938 u87 87),Z1242,Z1242⟩,⟨(R Z2098 u102 102),Z5675,(R Z2098 u102 102),(R Z2098 u102 102)⟩,⟨(R u113 Z2934 113),Z7069,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110),Z4334,(R Z7736 u28 28),(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110)⟩,⟨(R u93 Z1493 93),Z5196,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z5851 u124 124),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R (R Z3312 u124 124) u126 126),(R Z7253 u28 28),(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3615,(R (R Z7368 u16 16) u80 80),(R u65 Z69 65)⟩,⟨Z1038,Z4696,Z1038,Z1038⟩,⟨(R Z1780 u102 102),(R (R Z5337 u87 87) u124 124),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2666,Z6811,Z2666,Z2666⟩⟩,⟨⟨(R Z272 u14 14),Z3829,Z7457,(R Z272 u14 14)⟩,⟨Z1154,(R Z4825 u87 87),Z1154,Z1154⟩,⟨Z2020,(R Z5491 u124 124),Z2020,Z2020⟩,⟨(R Z2838 u87 87),Z6967,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u65 Z446 65),Z4064,(R Z7626 u64 64),(R u65 Z446 65)⟩,⟨(R Z1280 u29 29),(R Z4963 u124 124),(R Z1280 u29 29),(R Z1280 u29 29)⟩,⟨(R u43 Z2221 43),(R Z5706 u124 124),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u107 Z3037 107),Z7139,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4384 u87 87),(R (R Z7768 u28 28) u64 64),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u62 (R u26 Z1532 26) 62),Z5218,(R u62 (R u26 Z1532 26) 62),(R u62 (R u26 Z1532 26) 62)⟩,⟨(R u49 Z2490 49),(R (R Z6236 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3352,(R (R Z7300 u16 16) u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3671,(R (R (R Z7387 u16 16) u64 64) u80 80),(R u65 Z130 65)⟩,⟨Z1097,Z4741,Z1097,Z1097⟩,⟨Z1858,(R Z5393 u102 102),Z1858,Z1858⟩,⟨(R u113 Z2714 113),Z6852,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z330,Z3875,Z7497,Z330⟩,⟨Z1172,(R Z4868 u102 102),Z1172,Z1172⟩,⟨Z2050,(R Z5544 u87 87),Z2050,Z2050⟩,⟨(R Z2866 u64 64),(R Z6997 u28 28),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u107 Z545 107),Z4195,Z7655,(R u107 Z545 107)⟩,⟨(R (R u26 Z1331 26) u28 28),(R Z4999 u124 124),(R (R u26 Z1331 26) u28 28),(R (R u26 Z1331 26) u28 28)⟩,⟨Z2242,Z5779,Z2242,Z2242⟩,⟨(R u109 Z3145 109),(R (R Z7176 u16 16) u80 80),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z933 u90 90),Z4479,Z7791,(R Z933 u90 90)⟩,⟨Z1591,Z5254,Z1591,Z1591⟩,⟨(R u113 Z2517 113),(R Z6496 u28 28),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3432,(R (R Z7317 u16 16) u80 80),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3505,(R (R Z7338 u16 16) u80 80),(R u65 Z22 65)⟩,⟨Z995,(R Z4592 u102 102),(R Z7848 u64 64),Z995⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z5291 u102 102),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2556 113),(R (R Z6764 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z184,Z3760,Z7419,Z184⟩,⟨Z1122,Z4784,Z1122,Z1122⟩,⟨Z1883,(R Z5430 u87 87),Z1883,Z1883⟩,⟨(R (R Z2784 u102 102) u126 126),(R (R Z6920 u16 16) u80 80),(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩⟩,⟨⟨Z366,Z3992,Z7569,Z366⟩,⟨Z1219,Z4922,Z1219,Z1219⟩,⟨Z2072,(R (R Z5578 u87 87) u124 124),Z2072,Z2072⟩,⟨Z2886,(R (R Z7055 u16 16) u80 80),Z2886,Z2886⟩⟩,⟨⟨Z606,(R Z4282 u102 102),(R Z7686 u64 64),Z606⟩,⟨Z1411,Z5037,Z1411,Z1411⟩,⟨(R u45 Z2311 45),(R Z5818 u102 102),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3244,Z7215,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3547,(R (R (R Z7356 u16 16) u28 28) u80 80),(R u1 Z41 1)⟩,⟨Z1024,(R Z4632 u102 102),Z1024,Z1024⟩,⟨(R Z1677 u80 80),Z5320,(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨Z2633,Z6781,Z2633,Z2633⟩⟩,⟨⟨(R u65 Z232 65),Z3811,Z7442,(R u65 Z232 65)⟩,⟨Z1140,Z4808,Z1140,Z1140⟩,⟨Z1959,Z5474,Z1959,Z1959⟩,⟨Z2812,Z6937,Z2812,Z2812⟩⟩,⟨⟨Z395,Z4034,Z7598,Z395⟩,⟨Z1246,Z4947,Z1246,Z1246⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5682 u102 102),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u26 Z2950 26),Z7086,(R u26 Z2950 26),(R u26 Z2950 26)⟩⟩,⟨⟨(R (R (R u78 Z723 78) u80 80) u110 110),Z4342,(R Z7743 u28 28),(R (R (R u78 Z723 78) u80 80) u110 110)⟩,⟨(R u93 Z1499 93),Z5201,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2435,(R Z5870 u124 124),Z2435,Z2435⟩,⟨(R (R Z3316 u124 124) u126 126),(R Z7277 u64 64),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3619,(R (R Z7373 u16 16) u80 80),(R u1 Z89 1)⟩,⟨Z1045,Z4706,Z1045,Z1045⟩,⟨(R u107 Z1818 107),(R Z5374 u102 102),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R Z2676 u124 124),Z6820,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u78 Z281 78),Z3854,Z7468,(R u78 Z281 78)⟩,⟨Z1158,Z4842,Z1158,Z1158⟩,⟨Z2025,(R Z5503 u124 124),Z2025,Z2025⟩,⟨Z2843,Z6973,Z2843,Z2843⟩⟩,⟨⟨(R u78 Z486 78),Z4084,(R Z7633 u28 28),(R u78 Z486 78)⟩,⟨(R u26 Z1312 26),(R Z4970 u87 87),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u43 Z2225 43),Z5757,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u107 Z3045 107),(R Z7144 u64 64),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4392 u87 87) u102 102),(R Z7775 u64 64),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 (R u78 Z1548 78) 93),(R Z5225 u87 87),(R u93 (R u78 Z1548 78) 93),(R u93 (R u78 Z1548 78) 93)⟩,⟨(R u49 Z2505 49),(R (R Z6248 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3372,(R (R Z7304 u16 16) u80 80),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z150,Z3679,(R (R (R Z7391 u16 16) u64 64) u80 80),Z150⟩,⟨Z1101,Z4746,Z1101,Z1101⟩,⟨Z1863,(R Z5400 u124 124),Z1863,Z1863⟩,⟨(R u113 Z2725 113),Z6870,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z341,Z3879,Z7507,Z341⟩,⟨Z1203,Z4875,Z1203,Z1203⟩,⟨Z2054,(R Z5550 u87 87),Z2054,Z2054⟩,⟨Z2870,Z7002,Z2870,Z2870⟩⟩,⟨⟨(R u107 Z554 107),Z4216,Z7662,(R u107 Z554 107)⟩,⟨(R Z1383 u28 28),Z5014,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u43 Z2250 43),Z5785,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u62 Z3176 62),(R (R Z7180 u16 16) u80 80),(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨Z957,Z4500,(R Z7796 u64 64),Z957⟩,⟨(R u93 Z1599 93),(R Z5269 u102 102),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨Z2522,(R Z6564 u28 28),Z2522,Z2522⟩,⟨Z3437,(R (R Z7321 u16 16) u80 80),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3517,(R (R (R Z7342 u16 16) u64 64) u80 80),(R u65 Z26 65)⟩,⟨Z1002,Z4604,Z1002,Z1002⟩,⟨Z1655,Z5297,Z1655,Z1655⟩,⟨(R u49 Z2579 49),(R (R Z6768 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z188,Z3764,Z7423,Z188⟩,⟨Z1127,Z4790,Z1127,Z1127⟩,⟨Z1887,Z5449,Z1887,Z1887⟩,⟨Z2791,(R (R Z6924 u16 16) u80 80),Z2791,Z2791⟩⟩,⟨⟨Z376,Z4003,Z7574,Z376⟩,⟨Z1223,Z4928,Z1223,Z1223⟩,⟨Z2083,(R (R Z5585 u87 87) u124 124),Z2083,Z2083⟩,⟨Z2891,(R (R Z7059 u16 16) u80 80),Z2891,Z2891⟩⟩,⟨⟨(R Z613 u80 80),(R Z4314 u87 87),(R Z7695 u28 28),(R Z613 u80 80)⟩,⟨Z1447,Z5047,Z1447,Z1447⟩,⟨(R (R u109 (R (R Z2328 u77 77) u105 105) 109) u110 110),(R Z5828 u102 102),(R (R u109 (R (R Z2328 u77 77) u105 105) 109) u110 110),(R (R u109 (R (R Z2328 u77 77) u105 105) 109) u110 110)⟩,⟨Z3261,(R Z7228 u28 28),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3566,(R (R (R Z7360 u16 16) u28 28) u80 80),(R u1 Z45 1)⟩,⟨Z1029,(R Z4646 u102 102),Z1029,Z1029⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5326,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2646,Z6788,Z2646,Z2646⟩⟩,⟨⟨Z247,Z3818,(R Z7447 u28 28),Z247⟩,⟨Z1145,(R Z4814 u87 87),Z1145,Z1145⟩,⟨Z1966,Z5480,Z1966,Z1966⟩,⟨Z2819,(R Z6949 u28 28),Z2819,Z2819⟩⟩,⟨⟨Z402,(R Z4038 u124 124),Z7602,Z402⟩,⟨(R Z1250 u87 87),(R Z4952 u87 87),(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨(R (R u106 (R Z2202 u105 105) 106) u110 110),Z5688,(R (R u106 (R Z2202 u105 105) 106) u110 110),(R (R u106 (R Z2202 u105 105) 106) u110 110)⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),Z7109,(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R Z748 u16 16),Z4354,(R Z7755 u28 28),(R Z748 u16 16)⟩,⟨(R u93 Z1510 93),Z5207,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6064 u28 28),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3322,(R Z7292 u64 64),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3635,(R (R Z7378 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z1065,(R Z4712 u124 124),Z1065,Z1065⟩,⟨(R u107 Z1830 107),(R Z5382 u102 102),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R Z2680 u124 124),Z6825,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R Z296 u102 102),Z3861,Z7479,(R Z296 u102 102)⟩,⟨Z1162,Z4848,Z1162,Z1162⟩,⟨Z2035,(R (R Z5524 u87 87) u102 102),Z2035,Z2035⟩,⟨Z2850,(R Z6981 u64 64),Z2850,Z2850⟩⟩,⟨⟨(R u106 Z500 106),Z4103,(R Z7644 u28 28),(R u106 Z500 106)⟩,⟨(R u26 Z1316 26),(R Z4975 u87 87),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u107 Z2230 107),(R Z5763 u102 102),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R Z3075 u28 28) u64 64),Z7161,(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R u26 Z894 26),(R Z4408 u87 87),(R Z7781 u64 64),(R u26 Z894 26)⟩,⟨Z1577,(R Z5230 u87 87),Z1577,Z1577⟩,⟨(R u113 Z2509 113),(R (R Z6269 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3388,(R (R Z7308 u16 16) u80 80),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z160,Z3684,(R (R (R Z7396 u16 16) u64 64) u80 80),Z160⟩,⟨Z1105,Z4768,Z1105,Z1105⟩,⟨Z1869,Z5411,Z1869,Z1869⟩,⟨(R u62 Z2742 62),(R Z6880 u64 64),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R Z349 u87 87),Z3883,(R Z7523 u28 28),(R Z349 u87 87)⟩,⟨Z1207,(R (R Z4880 u102 102) u124 124),Z1207,Z1207⟩,⟨Z2058,(R Z5555 u87 87),Z2058,Z2058⟩,⟨Z2874,Z7006,Z2874,Z2874⟩⟩,⟨⟨Z565,Z4228,Z7668,Z565⟩,⟨Z1388,Z5020,Z1388,Z1388⟩,⟨(R u107 (R u106 Z2270 106) 107),(R (R Z5793 u102 102) u124 124),(R u107 (R u106 Z2270 106) 107),(R u107 (R u106 Z2270 106) 107)⟩,⟨(R (R u62 Z3182 62) u64 64),(R (R Z7184 u16 16) u80 80),(R (R u62 Z3182 62) u64 64),(R (R u62 Z3182 62) u64 64)⟩⟩,⟨⟨Z962,Z4555,Z7823,Z962⟩,⟨Z1605,(R Z5274 u124 124),Z1605,Z1605⟩,⟨(R u49 Z2526 49),(R (R Z6715 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3463,(R (R Z7325 u16 16) u80 80),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3524,(R (R Z7347 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R Z1014 u28 28),(R Z4610 u124 124),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1662,(R Z5307 u124 124),Z1662,Z1662⟩,⟨(R u113 Z2604 113),(R (R Z6773 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z192,Z3773,Z7428,Z192⟩,⟨Z1132,(R Z4796 u124 124),Z1132,Z1132⟩,⟨(R u45 Z1892 45),Z5464,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2797,(R (R Z6928 u16 16) u80 80),Z2797,Z2797⟩⟩,⟨⟨Z380,Z4015,Z7584,Z380⟩,⟨Z1238,Z4933,Z1238,Z1238⟩,⟨Z2093,Z5667,Z2093,Z2093⟩,⟨Z2916,(R (R Z7064 u16 16) u80 80),Z2916,Z2916⟩⟩,⟨⟨(R Z617 u80 80),Z4329,(R Z7729 u64 64),(R Z617 u80 80)⟩,⟨(R (R Z1462 u90 90) u124 124),Z5053,(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z5834 u102 102),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3299,Z7239,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3609,(R (R Z7364 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z1033,(R Z4663 u124 124),Z1033,Z1033⟩,⟨Z1754,(R (R Z5332 u87 87) u102 102),Z1754,Z1754⟩,⟨Z2651,Z6801,Z2651,Z2651⟩⟩,⟨⟨(R Z268 u14 14),Z3825,(R (R Z7452 u28 28) u64 64),(R Z268 u14 14)⟩,⟨Z1150,(R Z4819 u87 87),Z1150,Z1150⟩,⟨Z1996,(R (R Z5485 u102 102) u124 124),Z1996,Z1996⟩,⟨Z2834,Z6960,Z2834,Z2834⟩⟩,⟨⟨Z406,Z4054,Z7614,Z406⟩,⟨Z1254,(R Z4958 u102 102),Z1254,Z1254⟩,⟨(R (R u106 (R Z2206 u105 105) 106) u110 110),(R Z5699 u124 124),(R (R u106 (R Z2206 u105 105) 106) u110 110),(R (R u106 (R Z2206 u105 105) 106) u110 110)⟩,⟨(R u43 Z3007 43),(R Z7129 u28 28),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z4366,(R (R Z7762 u28 28) u64 64),(R (R Z773 u77 77) u80 80)⟩,⟨(R u93 (R Z1517 u77 77) 93),Z5213,(R u93 (R Z1517 u77 77) 93),(R u93 (R Z1517 u77 77) 93)⟩,⟨(R (R Z2483 u80 80) u110 110),(R Z6100 u64 64),(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,⟨Z3335,(R (R Z7296 u16 16) u80 80),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3653,(R (R Z7383 u16 16) u80 80),(R u65 Z125 65)⟩,⟨(R u93 Z1077 93),Z4735,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1850,(R Z5387 u124 124),Z1850,Z1850⟩,⟨(R u49 Z2694 49),(R (R Z6847 u28 28) u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z310,Z3866,(R Z7485 u64 64),Z310⟩,⟨Z1166,Z4863,Z1166,Z1166⟩,⟨Z2046,(R (R Z5529 u87 87) u124 124),Z2046,Z2046⟩,⟨Z2859,(R Z6992 u28 28),Z2859,Z2859⟩⟩,⟨⟨(R u43 Z522 43),(R Z4112 u124 124),(R Z7650 u28 28),(R u43 Z522 43)⟩,⟨(R u26 Z1326 26),Z4993,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u107 Z2238 107),Z5769,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u62 (R u45 Z3108 45) 62),(R Z7169 u64 64),(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩,⟨⟨Z922,(R Z4418 u87 87),(R Z7786 u64 64),Z922⟩,⟨Z1581,Z5248,Z1581,Z1581⟩,⟨(R u113 Z2513 113),(R (R (R Z6292 u16 16) u64 64) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3395,(R (R Z7312 u16 16) u80 80),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z165,Z3694,Z7402,Z165⟩,⟨Z1109,Z4774,Z1109,Z1109⟩,⟨Z1875,(R Z5419 u87 87),Z1875,Z1875⟩,⟨(R u62 Z2751 62),(R Z6900 u64 64),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z353,Z3895,Z7532,Z353⟩,⟨Z1211,(R Z4886 u124 124),Z1211,Z1211⟩,⟨Z2062,(R (R Z5561 u87 87) u102 102),Z2062,Z2062⟩,⟨Z2878,(R Z7021 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4240,Z7675,(R (R Z588 u16 16) u28 28)⟩,⟨Z1392,Z5025,Z1392,Z1392⟩,⟨(R u107 Z2277 107),(R Z5799 u124 124),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R Z3232 u64 64),Z7189,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z984 u87 87),Z4561,Z7834,(R Z984 u87 87)⟩,⟨(R u93 Z1614 93),Z5280,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u49 Z2532 49),Z6722,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3488,(R (R Z7330 u16 16) u80 80),Z3488,Z3488⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37934 ok37934)
