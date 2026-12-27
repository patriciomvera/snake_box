import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s16436 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 105559559241774) (lf 57349) (lf 57349)) (node (lf 846773498580123812) (lf 17181311024) (lf 846773498580123812) (lf 846773498580123812)) (lf 62127843418129) (lf 3293511)) (node (node (lf 9887652990688889487364) (lf 109957605851208) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11437260579116744491030) (lf 1153024869706203172) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 1990891) (lf 878301994170105896)) (node (node (lf 6715326495144419672198) (lf 7674638242969750470664) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35738356211743) (lf 1153025970157371442) (lf 35738356211743) (lf 35738356211743)) (lf 69826572574767) (lf 900799097828081680)) (node (node (lf 57727649128485) (lf 114358739402766) (lf 57727649128485) (lf 57727649128485)) (lf 5302181895) (lf 17249059008) (lf 9371810767442782191646))) (node (node (node (lf 1597587) (lf 7516979246) (lf 1597587) (lf 1597587)) (node (lf 61026049810447) (lf 134153036005436) (lf 61026049810447) (lf 61026049810447)) (lf 729159) (lf 3473761)) (node (node (lf 113810124955787) (lf 917580) (lf 113810124955787) (lf 113810124955787)) (node (lf 7010591510958326464662) (lf 1153055656166457382) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 15638241445) (lf 139651063988270)) (node (node (lf 1548437) (lf 140747420631052) (lf 1548437) (lf 1548437)) (node (lf 106115691405471) (lf 8560172059089269456956) (lf 106115691405471) (lf 106115691405471)) (lf 62129722499121) (lf 94568200896536)) (node (node (lf 101716705222793) (lf 6936714443421567451156) (lf 101716705222793) (lf 101716705222793)) (lf 119311039013061) (lf 3293453) (lf 11274666024))) (node (node (node (lf 2617319431) (lf 1144014369366638646) (lf 2617319431) (lf 2617319431)) (node (lf 62126769446953) (lf 17181769832) (lf 62126769446953) (lf 62126769446953)) (lf 8120901717) (lf 3252619)) (node (node (lf 97316511015049) (lf 17046683744) (lf 97316511015049) (lf 97316511015049)) (node (lf 34638710399019) (lf 9003074050948594499626) (lf 34638710399019) (lf 34638710399019)) (lf 1908841) (lf 13087146060)) (node (node (lf 417827) (lf 101166075904012) (lf 417827) (lf 417827)) (node (lf 175926223028284) (lf 1153049061915164752) (lf 175926223028284) (lf 175926223028284)) (lf 2023543) (lf 83570937561112)) (node (node (lf 1053944578863022218) (lf 96768029491236) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 42336231399437) (lf 3178789) (lf 11275075624))) (node (node (node (lf 110512261111941) (lf 12483035194) (lf 110512261111941) (lf 110512261111941)) (node (lf 1089973376418857106) (lf 8707655926492527198244) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 1040479) (lf 878301992559493136)) (node (node (lf 10268876947) (lf 129751499767816) (lf 10268876947) (lf 10268876947)) (node (lf 104466155454634) (lf 8707800048277673082928) (lf 104466155454634) (lf 104466155454634)) (lf 16040960235) (lf 684626313297985552)) (node (node (lf 88859811084653856798556166) (lf 140749434142732) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1153027620096901296) (lf 1693419988130267224) (lf 900806791724908574)) (node (node (lf 59927477755949) (lf 12349423658) (lf 59927477755949) (lf 59927477755949)) (lf 1071971074416623758) (lf 3408183) (lf 11543511084)))) (node (node (node (node (lf 1106053) (lf 109958679560238) (lf 1106053) (lf 1106053)) (node (lf 1062952877965025444) (lf 134152364916786) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 62128917192721) (lf 3457359)) (node (node (lf 9887797121270329483268) (lf 109958679756872) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 11437512784544503480342) (lf 1153052357497307172) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 1990819) (lf 11544059948)) (node (node (lf 1261056275853262856) (lf 140749837500424) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 69823350956063) (lf 855787295641944124) (lf 69823350956063) (lf 69823350956063)) (lf 140203773452495) (lf 79172354015248)) (node (node (lf 101716168335525) (lf 7231916388498450808846) (lf 101716168335525) (lf 101716168335525)) (lf 13893165191) (lf 3162371) (lf 10603823134))) (node (node (node (lf 2483101701) (lf 983086) (lf 2483101701) (lf 2483101701)) (node (lf 1450033) (lf 134153170223166) (lf 1450033) (lf 1450033)) (lf 974919) (lf 3162467)) (node (node (lf 927820697673220230) (lf 113257751511118) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 9076653868811560468630) (lf 9002803834970951778346) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16443547845) (lf 12215148598)) (node (node (lf 10551960982613777399830) (lf 11811553292) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 140200686117023) (lf 1153055657642852412) (lf 140200686117023) (lf 140200686117023)) (lf 16443662515) (lf 837753101628162072)) (node (node (lf 8560081976655523119240) (lf 1153018271562596372) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 128106595131529) (lf 3457297) (lf 100066832859176))) (node (node (node (lf 10134610055) (lf 139650191573046) (lf 10134610055) (lf 10134610055)) (node (lf 97318390276241) (lf 6494001601647080685604) (lf 97318390276241) (lf 97318390276241)) (lf 6510288921) (lf 3449251)) (node (node (lf 96766755192968) (lf 17046683768) (lf 96766755192968) (lf 96766755192968)) (node (lf 67624059232299) (lf 846777896827060272) (lf 67624059232299) (lf 67624059232299)) (lf 62129453998121) (lf 1597524)) (node (node (lf 1466531) (lf 140748494503948) (lf 1466531) (lf 1466531)) (node (lf 106115691421881) (lf 1153051262549065832) (lf 106115691421881) (lf 106115691421881)) (lf 7986896951) (lf 139648178307096)) (node (node (lf 26941055131661) (lf 114360215797796) (lf 26941055131661) (lf 26941055131661)) (lf 59928551661581) (lf 3162407) (lf 1144006672785539112))) (node (node (node (lf 110512261243017) (lf 109964048269376) (lf 110512261243017) (lf 110512261243017)) (node (lf 7852236851) (lf 6936777502612443775012) (lf 7852236851) (lf 7852236851)) (lf 193520556818520) (lf 1144021517400522768)) (node (node (lf 2080579607) (lf 6936714436824497684488) (lf 2080579607) (lf 2080579607)) (node (lf 4362575917) (lf 1153051258790969392) (lf 4362575917) (lf 4362575917)) (lf 62129722466349) (lf 6715326490739862650896)) (node (node (lf 819747502366670982) (lf 936852081955274764) (lf 819747502366670982) (lf 819747502366670982)) (lf 1614019) (lf 14093884496544365527102) (lf 6863008537417445982238)) (node (node (lf 59926403915789) (lf 127554758180906) (lf 59926403915789) (lf 59926403915789)) (lf 53331750412365) (lf 3350935) (lf 864791188308672558)))) (node (node (node (node (lf 1597573) (lf 8053686318) (lf 1597573) (lf 1597573)) (node (lf 61026184060971) (lf 13960151120) (lf 61026184060971) (lf 61026184060971)) (lf 14027391120) (lf 3359063)) (node (node (lf 43433863553039) (lf 139651399532616) (lf 43433863553039) (lf 43433863553039)) (node (lf 105015777091751) (lf 828760199111524390) (lf 105015777091751) (lf 105015777091751)) (lf 7047258181) (lf 102265520603182)) (node (node (lf 119309428007061) (lf 7231979435594699227144) (lf 119309428007061) (lf 119309428007061)) (node (lf 34638576082975) (lf 1044949475108126800) (lf 34638576082975) (lf 34638576082975)) (lf 139654017663182) (lf 79172354179088)) (node (node (lf 97318121824393) (lf 93468420816916) (lf 97318121824393) (lf 97318121824393)) (lf 57729259970569) (lf 3547567) (lf 10603986974))) (node (node (node (lf 4630814725) (lf 102266795671606) (lf 4630814725) (lf 4630814725)) (node (lf 26941189333009) (lf 134153572876356) (lf 26941189333009) (lf 26941189333009)) (lf 1777863) (lf 3309929)) (node (node (lf 26939175854093) (lf 8053850196) (lf 26939175854093) (lf 26939175854093)) (node (lf 106115288604825) (lf 846777896424407082) (lf 106115288604825) (lf 106115288604825)) (lf 7047274535) (lf 12886237248)) (node (node (lf 10671538318) (lf 13153894412) (lf 10671538318) (lf 10671538318)) (node (lf 140200551833759) (lf 1153035866567475262) (lf 140200551833759) (lf 140200551833759)) (lf 66528306159701) (lf 109961363914776)) (node (node (lf 90068884478223274941366282) (lf 846777894948012052) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 7969930299079227113608) (lf 3408153) (lf 9371783751342576058408))) (node (node (node (lf 13356032135) (lf 900822186498523194) (lf 13356032135) (lf 13356032135)) (node (lf 97318323159184) (lf 6936741473815424745508) (lf 97318323159184) (lf 97318323159184)) (lf 14564262040) (lf 3219847)) (node (node (lf 82814444134824463330082835) (lf 78074452492296) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 105016045559987) (lf 7674692308155511570480) (lf 105016045559987) (lf 105016045559987)) (lf 128108541542600) (lf 1335408)) (node (node (lf 95119098552453) (lf 936842186350477324) (lf 95119098552453) (lf 95119098552453)) (node (lf 141300197744825) (lf 1153055660864077932) (lf 141300197744825) (lf 141300197744825)) (lf 17114783975) (lf 7084306415907579953182)) (node (node (lf 59926403964965) (lf 93469628776486) (lf 59926403964965) (lf 59926403964965)) (lf 100949364644900102929465358) (lf 3162411) (lf 100067101294636))) (node (node (node (lf 1006739467) (lf 9371873836529263165504) (lf 1006739467) (lf 1006739467)) (node (lf 4093943829) (lf 1044936279626416164) (lf 4093943829) (lf 4093943829)) (lf 1925349) (lf 819744752982736926)) (node (node (lf 10268893331) (lf 8560036922513145774088) (lf 10268893331) (lf 10268893331)) (node (lf 12953559213) (lf 1062950679075455026) (lf 12953559213) (lf 12953559213)) (lf 130307833233580) (lf 94567664025616)) (node (node (lf 1384489) (lf 140751447654412) (lf 1384489) (lf 1384489)) (lf 97926681079912863791333380) (lf 140204310388927) (lf 7084387480700872769566)) (node (node (lf 130304007577771) (lf 17181261866) (lf 130304007577771) (lf 130304007577771)) (lf 62128917192783) (lf 3506497) (lf 100063611633710)))) (node (node (node (node (lf 1204363) (lf 113257751363630) (lf 1204363) (lf 1204363)) (node (lf 25841409253391) (lf 2097336) (lf 25841409253391) (lf 25841409253391)) (lf 64327135043605) (lf 3318163)) (node (node (lf 113809185431691) (lf 688204) (lf 113809185431691) (lf 113809185431691)) (node (lf 135802102669479) (lf 9002866883166711824422) (lf 135802102669479) (lf 135802102669479)) (lf 6778560549) (lf 13087211566)) (node (node (lf 972878684850667656) (lf 1153049057083326472) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 69823216672815) (lf 140753864425588) (lf 69823216672815) (lf 69823216672815)) (lf 62129856946225) (lf 139647641436176)) (node (node (lf 128104984289445) (lf 134150351650836) (lf 128104984289445) (lf 128104984289445)) (lf 99135754527527676485861384) (lf 3293449) (lf 819747494782418984))) (node (node (node (lf 11074183301) (lf 109963377180726) (lf 11074183301) (lf 11074183301)) (node (lf 35737416605737) (lf 130855843250256) (lf 35737416605737) (lf 35737416605737)) (lf 2023575) (lf 3342701)) (node (node (lf 44531361882121) (lf 17046683732) (lf 44531361882121) (lf 44531361882121)) (node (lf 101717040758936) (lf 1153024870108856362) (lf 101717040758936) (lf 101717040758936)) (lf 15638257831) (lf 109964249923656)) (node (node (lf 104464276177038) (lf 15972810764) (lf 104464276177038) (lf 104464276177038)) (node (lf 1144019871287689374) (lf 1153035866970128452) (lf 1144019871287689374) (lf 1144019871287689374)) (lf 2007282) (lf 83569326850072)) (node (node (lf 837764100167843978) (lf 9002857866071852417044) (lf 837764100167843978) (lf 837764100167843978)) (lf 8560262142083443753096) (lf 3408159) (lf 11274977320))) (node (node (node (lf 79791760605864921497911300) (lf 102261024522298) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 63225610002451) (lf 1153014974101405732) (lf 63225610002451) (lf 63225610002451)) (lf 1007643) (lf 3441023)) (node (node (lf 97866602414227) (lf 96766150443016) (lf 97866602414227) (lf 97866602414227)) (node (lf 855787295844221098) (lf 7674728336952530599984) (lf 855787295844221098) (lf 855787295844221098)) (lf 128108541313192) (lf 1597560)) (node (node (lf 8412490009117514285188) (lf 846773490995822604) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 141300197728433) (lf 13872496543863466164312) (lf 94568603549726)) (node (node (lf 33538393350181) (lf 130853024677926) (lf 33538393350181) (lf 33538393350181)) (lf 131405666967695) (lf 3359023) (lf 11543347244))) (node (node (node (lf 11409670283) (lf 12885688384) (lf 11409670283) (lf 11409670283)) (node (lf 1387141673934684180) (lf 7674692301558441803812) (lf 1387141673934684180) (lf 1387141673934684180)) (lf 1925351) (lf 13087522846)) (node (node (lf 10671546515) (lf 6567833598545164107784) (lf 10671546515) (lf 10671546515)) (node (lf 35738356244527) (lf 8707709977384637136946) (lf 35738356244527) (lf 35738356244527)) (lf 15906668716) (lf 102264245534736)) (node (node (lf 26940786663433) (lf 140753461166092) (lf 26940786663433) (lf 26940786663433)) (lf 1026930679425286276) (lf 1153061708850118846) (lf 864777995511398430)) (node (node (lf 103915728511141) (lf 107763951239216) (lf 103915728511141) (lf 103915728511141)) (lf 62127843418185) (lf 3195205) (lf 102261024309294))))) (node (node (node (node (node (lf 90117) (lf 12885426222) (lf 90117) (lf 90117)) (node (lf 1062946280693907620) (lf 12349489202) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 62128917192777) (lf 3408201)) (node (node (lf 9887797105876965343236) (lf 109958679593032) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11437512784544503578662) (lf 1153049058962374692) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 1925315) (lf 900827139132686376)) (node (node (lf 1253401) (lf 8560081958509419560968) (lf 1253401) (lf 1253401)) (node (lf 69823350956087) (lf 1153051258925187122) (lf 69823350956087) (lf 69823350956087)) (lf 62129856700463) (lf 109960827043856)) (node (node (lf 57727112224777) (lf 134149948997646) (lf 57727112224777) (lf 57727112224777)) (lf 98531217785703672605851654) (lf 17249059008) (lf 900806792530427934))) (node (node (node (lf 7158066364012550996100) (lf 8053850158) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 34637770711055) (lf 17181409340) (lf 34637770711055) (lf 34637770711055)) (lf 974937) (lf 3490145)) (node (node (lf 113810124955783) (lf 983116) (lf 113810124955783) (lf 113810124955783)) (node (lf 9076653869361651925158) (lf 828759099868315690) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 16443613413) (lf 837769597188259894)) (node (node (lf 1540244) (lf 11006148620) (lf 1540244) (lf 1540244)) (node (lf 140200686117051) (lf 8560226102284798001212) (lf 140200686117051) (lf 140200686117051)) (lf 13577312605488510795824) (lf 900803493190025240)) (node (node (lf 128105521225897) (lf 9002749779680795328532) (lf 128105521225897) (lf 128105521225897)) (lf 128107132035269) (lf 3293455) (lf 1144006672784932904))) (node (node (node (lf 9597689991) (lf 12214599734) (lf 9597689991) (lf 9597689991)) (node (lf 62125695639569) (lf 17181802604) (lf 62125695639569) (lf 62125695639569)) (lf 5973385241) (lf 3375481)) (node (node (lf 114908697059465) (lf 983152) (lf 114908697059465) (lf 114908697059465)) (node (lf 33539064487979) (lf 1153051258388316202) (lf 33539064487979) (lf 33539064487979)) (lf 66528037642343) (lf 1597516)) (node (node (lf 1351843) (lf 846766893925957644) (lf 1351843) (lf 1351843)) (node (lf 1441187619047702576) (lf 1153051260938453072) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 8121147507) (lf 10201333784)) (node (node (lf 1417261) (lf 97867541135396) (lf 1417261) (lf 1417261)) (lf 59928820162629) (lf 3227941) (lf 1144006672785342504))) (node (node (node (lf 92919001391241) (lf 12483166266) (lf 92919001391241) (lf 92919001391241)) (node (lf 8929061901273685835922) (lf 9002803831672416895012) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 778271) (lf 107212048302096)) (node (node (lf 10268876933) (lf 17180983304) (lf 10268876933) (lf 10268876933)) (node (lf 1548349) (lf 9002947953457562779696) (lf 1548349) (lf 1548349)) (lf 15906726059) (lf 684626314640162832)) (node (node (lf 88859811120682653817520134) (lf 127555697704972) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 1597507) (lf 8523833403) (lf 86866519244830)) (node (node (lf 59926672416781) (lf 103365502009386) (lf 59926672416781) (lf 59926672416781)) (lf 130855776862350) (lf 3424567) (lf 11543642156)))) (node (node (node (node (lf 1138821) (lf 109959216431150) (lf 1138821) (lf 1138821)) (node (lf 26941189349415) (lf 17181327410) (lf 26941189349415) (lf 26941189349415)) (lf 114912858284177) (lf 3375445)) (node (node (lf 1171471) (lf 13422559304) (lf 1171471) (lf 1171471)) (node (lf 105015777091763) (lf 1153055656032239652) (lf 105015777091763) (lf 105015777091763)) (lf 8929278100447367282850) (lf 13087637548)) (node (node (lf 84122774184073) (lf 7231970428395444469768) (lf 84122774184073) (lf 84122774184073)) (node (lf 34638576148527) (lf 1062952878501363772) (lf 34638576148527) (lf 34638576148527)) (lf 1144045712696983758) (lf 927820694518611984)) (node (node (lf 92919941079177) (lf 8707655914397899292686) (lf 92919941079177) (lf 92919941079177)) (lf 1646665) (lf 3195139) (lf 86867861733406))) (node (node (node (lf 4630585349) (lf 139646433427502) (lf 4630585349) (lf 4630585349)) (node (lf 35737416622125) (lf 17181425726) (lf 35737416622125) (lf 35737416622125)) (lf 581655) (lf 3309923)) (node (node (lf 927828394254614662) (lf 13825212494) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 106115288719529) (lf 1153018273038991402) (lf 106115288719529) (lf 106115288719529)) (lf 16443547813) (lf 13087719478)) (node (node (lf 10551960982613777399822) (lf 1507340) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 105015911309471) (lf 7674728344649111994430) (lf 105015911309471) (lf 105015911309471)) (lf 16577880243) (lf 102264782405656)) (node (node (lf 8560118005452542083208) (lf 6936777493816350752788) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 128107668971721) (lf 3522833) (lf 9371765736944066543656))) (node (node (node (lf 11208351879) (lf 864793389479493690) (lf 11208351879) (lf 11208351879)) (node (lf 106114751766673) (lf 8560036937906308562980) (lf 106114751766673) (lf 106114751766673)) (lf 8120901705) (lf 3506553)) (node (node (lf 114358941237384) (lf 2097235) (lf 114358941237384) (lf 114358941237384)) (node (lf 34638576115755) (lf 1098979475960266800) (lf 34638576115755) (lf 34638576115755)) (lf 66527500509225) (lf 13087211616)) (node (node (lf 1351717) (lf 792726996127137804) (lf 1351717) (lf 1351717)) (node (lf 106115691421873) (lf 1153052362060709992) (lf 106115691421873) (lf 106115691421873)) (lf 8523800631) (lf 756691601904173086)) (node (node (lf 59926672416811) (lf 129753378816036) (lf 59926672416811) (lf 59926672416811)) (lf 61028331806735) (lf 3211559) (lf 139649252048936))) (node (node (node (lf 6198790635083801870468) (lf 105559559340096) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3422855189) (lf 9002812838871671652388) (lf 3422855189) (lf 3422855189)) (lf 193520556818512) (lf 10939990040)) (node (node (lf 3691192343) (lf 8560027915313891016712) (lf 3691192343) (lf 3691192343)) (node (lf 106115557187757) (lf 1153052358302613552) (lf 106115557187757) (lf 106115557187757)) (lf 110016382146554406048989228) (lf 7379409277394614468624)) (node (node (lf 1035927981128999074) (lf 1062952873400696844) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 1630403) (lf 14093884494345342271550) (lf 7084369466302363254814)) (node (node (lf 59927477723149) (lf 129753781469226) (lf 59927477723149) (lf 59927477723149)) (lf 62127843434573) (lf 3375425) (lf 900819985864507438)))) (node (node (node (node (lf 1138823) (lf 622638) (lf 1138823) (lf 1138823)) (node (lf 61026184060967) (lf 15570763880) (lf 61026184060967) (lf 61026184060967)) (lf 696403) (lf 3473751)) (node (node (lf 43433863667727) (lf 113256140750924) (lf 43433863667727) (lf 43433863667727)) (node (lf 105015777091735) (lf 846777896155971622) (lf 105015777091735) (lf 105015777091735)) (lf 7047258149) (lf 107214866432046)) (node (node (lf 828746454143238280) (lf 8560145008904202862600) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 69823216705583) (lf 140753059119208) (lf 69823216705583) (lf 69823216705583)) (lf 139654017630414) (lf 9664462864)) (node (node (lf 128104984289447) (lf 12349243412) (lf 128104984289447) (lf 128104984289447)) (lf 57729796874249) (lf 3178761) (lf 10604118046))) (node (node (node (lf 10000343173) (lf 9371783759039157452854) (lf 10000343173) (lf 10000343173)) (node (lf 62125695688745) (lf 17181474884) (lf 62125695688745) (lf 62125695688745)) (lf 2023641) (lf 3342697)) (node (node (lf 44531361898509) (lf 786516) (lf 44531361898509) (lf 44531361898509)) (node (lf 864792845495894168) (lf 140749837778986) (lf 864792845495894168) (lf 864792845495894168)) (lf 7449927719) (lf 13087801408)) (node (node (lf 12751986838) (lf 13959299084) (lf 12751986838) (lf 12751986838)) (node (lf 864796144299327646) (lf 9003074061943710777406) (lf 864796144299327646) (lf 864796144299327646)) (lf 8121131093) (lf 83569326784536)) (node (node (lf 90068884532266470469812234) (lf 1062950677062189076) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 8560226109437932765320) (lf 3424537) (lf 105564391079976))) (node (node (node (lf 7305658333200028598407) (lf 109963645616186) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 105564995944592) (lf 7674611236765148987428) (lf 105564995944592) (lf 105564995944592)) (lf 778267) (lf 3416479)) (node (node (lf 10134659219) (lf 6493893499862860808200) (lf 10134659219) (lf 10134659219)) (node (lf 105016045559979) (lf 8560136023695180660784) (lf 105016045559979) (lf 105016045559979)) (lf 128108541542568) (lf 1597552)) (node (node (lf 125905692598437) (lf 1062942977795899404) (lf 125905692598437) (lf 125905692598437)) (node (lf 141300197744817) (lf 1153055660998295662) (lf 141300197744817) (lf 141300197744817)) (lf 17114783927) (lf 756691605259616286)) (node (node (lf 33538124898317) (lf 96768163708966) (lf 33538124898317) (lf 33538124898317)) (lf 100949364644900102929432590) (lf 3195179) (lf 102266124582956))) (node (node (node (lf 2885787659) (lf 12885590080) (lf 2885787659) (lf 2885787659)) (node (lf 7852236837) (lf 1062950678135930916) (lf 7852236837) (lf 7852236837)) (lf 1990885) (lf 878301993499017246)) (node (node (lf 10671562903) (lf 1153012773199069192) (lf 10671562903) (lf 10671562903)) (node (lf 105565801365676) (lf 1071957878330212402) (lf 105565801365676) (lf 105565801365676)) (lf 130307833233580) (lf 9664053264)) (node (node (lf 26940786663461) (lf 140753058463756) (lf 26940786663461) (lf 26940786663461)) (lf 97926681115941660810297348) (lf 140754603131118) (lf 102265185058846)) (node (node (lf 103915460059301) (lf 97868346441776) (lf 103915460059301) (lf 103915460059301)) (lf 53331750412305) (lf 3522881) (lf 12214255662)))) (node (node (node (node (lf 1335435) (lf 13825065006) (lf 1335435) (lf 1335435)) (node (lf 61026049810471) (lf 104466221613116) (lf 61026049810471) (lf 61026049810471)) (lf 12544308436063486623812) (lf 3375457)) (node (node (lf 87420906365063) (lf 7516979276) (lf 87420906365063) (lf 87420906365063)) (node (lf 135801968418983) (lf 1153025969352065062) (lf 135801968418983) (lf 135801968418983)) (lf 15906709733) (lf 1335342)) (node (node (lf 972878684850651272) (lf 1153051256106614792) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 69823216672799) (lf 8707718990081450033212) (lf 69823216672799) (lf 69823216672799)) (lf 62129856913457) (lf 86871619387416)) (node (node (lf 101716168319113) (lf 17181081620) (lf 101716168319113) (lf 101716168319113)) (lf 114912455614661) (lf 3326217) (lf 837761893560336424))) (node (node (node (lf 13221666949) (lf 12214435894) (lf 13221666949) (lf 13221666949)) (node (lf 62126769446957) (lf 134154378182736) (lf 62126769446957) (lf 62126769446957)) (lf 135254427353238) (lf 3408241)) (node (node (lf 44533509398541) (lf 8053981280) (lf 44533509398541) (lf 44533509398541)) (node (lf 105565532782744) (lf 8707718980185845383210) (lf 105565532782744) (lf 105565532782744)) (lf 16040911015) (lf 13423370312)) (node (node (lf 303139) (lf 2097164) (lf 303139) (lf 303139)) (node (lf 1581121) (lf 1153049061109858372) (lf 1581121) (lf 1581121)) (lf 16443654372) (lf 83570937462808)) (node (node (lf 1053944578930204834) (lf 1153051256911921172) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 5302231115) (lf 3473695) (lf 1144006672785244200))) (node (node (node (lf 79791760605869319544422404) (lf 102262635135034) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 837769598262853778) (lf 828759099465662500) (lf 837769598262853778) (lf 837769598262853778)) (lf 12765696389844098957338) (lf 3473791)) (node (node (lf 1220629) (lf 12349145096) (lf 1220629) (lf 1220629)) (node (lf 104466222637234) (lf 8560172052492199690288) (lf 104466222637234) (lf 104466222637234)) (lf 128108407095464) (lf 17046986878)) (node (node (lf 1026913085091496068) (lf 936845484885409804) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 141300197695665) (lf 1693419988264583272) (lf 819741997224280094)) (node (node (lf 26941055082509) (lf 17181229094) (lf 26941055082509) (lf 26941055082509)) (lf 130855844044998) (lf 3391797) (lf 113261241024556))) (node (node (node (lf 42332338626571) (lf 12885819456) (lf 42332338626571) (lf 42332338626571)) (node (lf 1387172460931350548) (lf 8560136017098110894116) (lf 1387172460931350548) (lf 1387172460931350548)) (lf 1990887) (lf 1144021518340046878)) (node (node (lf 10671546503) (lf 828759097586614280) (lf 10671546503) (lf 10671546503)) (node (lf 35738356244511) (lf 9002857882564526833714) (lf 35738356244511) (lf 35738356244511)) (lf 1957999) (lf 105562780467216)) (node (node (lf 57727649128487) (lf 140753863868428) (lf 57727649128487) (lf 57727649128487)) (lf 125357547602052) (lf 140204243271870) (lf 864777996316704798)) (node (node (lf 130304007577765) (lf 114361021104176) (lf 130304007577765) (lf 130304007577765)) (lf 44535388905489) (lf 3227973) (lf 102262634922030))))) (node (node (node (node (node (lf 90119) (lf 927851479636181038) (lf 90119) (lf 90119)) (node (lf 1062952877965025450) (lf 103366038880306) (lf 1062952877965025450) (lf 1062952877965025450)) (lf 53331750363153) (lf 3424585)) (node (node (lf 9887797121270329483274) (lf 109957605916744) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 11437512784544503578646) (lf 9003074047650059616292) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 1925283) (lf 107213658914856)) (node (node (lf 10330573011789929414664) (lf 9002803816279254106120) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 35738356146207) (lf 1153052358436831282) (lf 35738356146207) (lf 35738356146207)) (lf 69826438094895) (lf 927820693310636048)) (node (node (lf 57727649128457) (lf 17181032462) (lf 57727649128457) (lf 57727649128457)) (lf 13893181639) (lf 17249059008) (lf 109961766567966))) (node (node (node (lf 872488965) (lf 786478) (lf 872488965) (lf 872488965)) (node (lf 91276186993368266130636814) (lf 107764890763326) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 729111) (lf 3514795)) (node (node (lf 711647915559436422) (lf 17046683724) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 9076653869361651925142) (lf 6936768498711723900970) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15906676933) (lf 900827140072210486)) (node (node (lf 1302559) (lf 11140382732) (lf 1302559) (lf 1302559)) (node (lf 106115691372703) (lf 1153035866433257532) (lf 106115691372703) (lf 106115691372703)) (lf 13577312605488242360368) (lf 10200924184)) (node (node (lf 128105521160329) (lf 1153011674492731412) (lf 128105521160329) (lf 128105521160329)) (lf 114912455598217) (lf 3375377) (lf 6863008542915004121128))) (node (node (node (lf 10134560903) (lf 12214730806) (lf 10134560903) (lf 10134560903)) (node (lf 62126769446929) (lf 17181818990) (lf 62126769446929) (lf 62126769446929)) (lf 6510288969) (lf 3408249)) (node (node (lf 114910844559503) (lf 139646433427568) (lf 114910844559503) (lf 114910844559503)) (node (lf 33539064487963) (lf 828760199782613040) (lf 33539064487963) (lf 33539064487963)) (lf 66528037642313) (lf 13825761358)) (node (node (lf 1368227) (lf 936838887815544844) (lf 1368227) (lf 1368227)) (node (lf 175926223028272) (lf 1153052360450097232) (lf 175926223028272) (lf 175926223028272)) (lf 8523817079) (lf 10201464856)) (node (node (lf 26941055131685) (lf 12349374500) (lf 26941055131685) (lf 26941055131685)) (lf 44535388872717) (lf 3309861) (lf 11275206696))) (node (node (node (lf 110511187435657) (lf 12483231802) (lf 110511187435657) (lf 110511187435657)) (node (lf 4094058533) (lf 1153018272636338212) (lf 4094058533) (lf 4094058533)) (lf 1585320401457315920) (lf 10939924496)) (node (node (lf 83572884127876) (lf 6125057697579801018376) (lf 83572884127876) (lf 83572884127876)) (node (lf 4362575931) (lf 1153049059767681072) (lf 4362575931) (lf 4362575931)) (lf 16040943787) (lf 684626315713904656)) (node (node (lf 100616656707719) (lf 129754720993292) (lf 100616656707719) (lf 100616656707719)) (lf 565315) (lf 2089087) (lf 10603577374)) (node (node (lf 33538124849165) (lf 107763548586026) (lf 33538124849165) (lf 33538124849165)) (lf 1712209) (lf 3506487) (lf 11543707692)))) (node (node (node (node (lf 1204357) (lf 13422362670) (lf 1204357) (lf 1204357)) (node (lf 34637904994347) (lf 12617973820) (lf 34637904994347) (lf 34637904994347)) (lf 14027440328) (lf 3391829)) (node (node (lf 25840603766799) (lf 13422690376) (lf 25840603766799) (lf 25840603766799)) (node (lf 101717107957927) (lf 8560081975002093977638) (lf 101717107957927) (lf 101717107957927)) (lf 1876069) (lf 100066497314862)) (node (node (lf 101715094462613) (lf 7674692286165279014920) (lf 101715094462613) (lf 101715094462613)) (node (lf 34638576148511) (lf 1098981675520393276) (lf 34638576148511) (lf 34638576148511)) (lf 139654017663206) (lf 927820695592353808)) (node (node (lf 128104447402149) (lf 140749837549582) (lf 128104447402149) (lf 128104447402149)) (lf 57729796874309) (lf 3252619) (lf 10603888670))) (node (node (node (lf 2483134469) (lf 17046683694) (lf 2483134469) (lf 2483134469)) (node (lf 62125695688749) (lf 114362363281476) (lf 62125695688749) (lf 62125695688749)) (lf 974871) (lf 3178857)) (node (node (lf 1187857) (lf 13825343566) (lf 1187857) (lf 1187857)) (node (lf 106115288719513) (lf 8560090984400371990570) (lf 106115288719513) (lf 106115288719513)) (lf 15369543845) (lf 12483584058)) (node (node (lf 10551960982613777367054) (lf 12616957964) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 140200551866551) (lf 8560172060188781084734) (lf 140200551866551) (lf 140200551866551)) (lf 135256306770098) (lf 105563317338136)) (node (node (lf 8560118009301034107016) (lf 9002812830075578630164) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 119311039013001) (lf 3358995) (lf 837761896110571560))) (node (node (node (lf 13355835527) (lf 105565599039546) (lf 13355835527) (lf 13355835527)) (node (lf 106114751733905) (lf 1153012775078117412) (lf 106114751733905) (lf 106114751733905)) (lf 8120901657) (lf 3539321)) (node (node (lf 114361021636750) (lf 9126903816) (lf 114361021636750) (lf 114361021636750)) (node (lf 94902964506261946789871642) (lf 140749837828144) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 108807456308923179341512744) (lf 1335392)) (node (node (lf 3020234789) (lf 101166478606348) (lf 3020234789) (lf 3020234789)) (node (lf 141300197744829) (lf 1153055660595642472) (lf 141300197744829) (lf 141300197744829)) (lf 17114783987) (lf 6715371534432717832222)) (node (node (lf 33538124898341) (lf 134151425392676) (lf 33538124898341) (lf 33538124898341)) (lf 100949364644900102929465414) (lf 3227943) (lf 94564442816556))) (node (node (node (lf 7379454317793297612932) (lf 12885524544) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 7852154917) (lf 1153019372147982372) (lf 7852154917) (lf 7852154917)) (lf 106994141370981130044981282) (lf 13087473688)) (node (node (lf 2080563207) (lf 1153011673687425032) (lf 2080563207) (lf 2080563207)) (node (lf 12953559227) (lf 1153055656837546032) (lf 12953559227) (lf 12953559227)) (lf 13429720636300764741676) (lf 86871082516496)) (node (node (lf 1035920284480454790) (lf 140750105313292) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 1613893) (lf 141304358953151) (lf 100066161770526)) (node (node (lf 97318390292645) (lf 130853293113386) (lf 97318390292645) (lf 97318390292645)) (lf 44535523155985) (lf 3440961) (lf 927841584031383598)))) (node (node (node (node (lf 1204359) (lf 113256140750894) (lf 1204359) (lf 1204359)) (node (lf 61026184060943) (lf 15839199340) (lf 61026184060943) (lf 61026184060943)) (lf 942163) (lf 3359067)) (node (node (lf 81605370723237347941498886) (lf 113257214492748) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 135802505339063) (lf 140749837746214) (lf 135802505339063) (lf 135802505339063)) (lf 7315693637) (lf 13087146030)) (node (node (lf 972861642219094152) (lf 1153029265873731592) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 69823216705567) (lf 1099008063799459948) (lf 69823216705567) (lf 69823216705567)) (lf 1144045712696983758) (lf 9664593936)) (node (node (lf 101716705222821) (lf 104463537258516) (lf 101716705222821) (lf 101716705222821)) (lf 99135754527527676485877828) (lf 3211529) (lf 10604183582))) (node (node (node (lf 11074084997) (lf 105565330604086) (lf 11074084997) (lf 11074084997)) (node (lf 35737416622097) (lf 127557308317776) (lf 35737416622097) (lf 35737416622097)) (lf 1777815) (lf 3178861)) (node (node (lf 26939175854089) (lf 917588) (lf 26939175854089) (lf 26939175854089)) (node (lf 105565532897448) (lf 7674692304856976687146) (lf 105565532897448) (lf 105565532897448)) (lf 16040927463) (lf 109964249628744)) (node (node (lf 12751986830) (lf 15570108428) (lf 12751986830) (lf 12751986830)) (node (lf 1144019871287689398) (lf 1153052359242137662) (lf 1144019871287689398) (lf 1144019871287689398)) (lf 16443654372) (lf 83570400526360)) (node (node (lf 102815948431499) (lf 1098979474081218580) (lf 102815948431499) (lf 102815948431499)) (lf 8560262138234951729288) (lf 3522841) (lf 11274911784))) (node (node (node (lf 1122313) (lf 12482871354) (lf 1122313) (lf 1122313)) (node (lf 105564995911824) (lf 8707628904894762926116) (lf 105564995911824) (lf 105564995911824)) (lf 1007691) (lf 3359103)) (node (node (lf 12013707411) (lf 6493920521460625080328) (lf 12013707411) (lf 12013707411)) (node (lf 103916399648939) (lf 8707709976285125509168) (lf 103916399648939) (lf 103916399648939)) (lf 1049465172316979368) (lf 139651063988336)) (node (node (lf 774711505958748292) (lf 140748897206284) (lf 774711505958748292) (lf 774711505958748292)) (lf 106115557171377) (lf 16577781943) (lf 92369580261406)) (node (node (lf 59927477723179) (lf 12349390886) (lf 59927477723179) (lf 59927477723179)) (lf 131405666967751) (lf 3309867) (lf 105564659515436))) (node (node (node (lf 2885804043) (lf 1144019866924777536) (lf 2885804043) (lf 2885804043)) (node (lf 7852236821) (lf 1098979475154960420) (lf 7852236821) (lf 7852236821)) (lf 1876163) (lf 107212987826206)) (node (node (lf 10268893319) (lf 7231889363602151653384) (lf 10268893319) (lf 10268893319)) (node (lf 1564735) (lf 1098979476094484530) (lf 1564735) (lf 1564735)) (lf 15906717868) (lf 819734303461523472)) (node (node (lf 22542605918217) (lf 1099008059235991564) (lf 22542605918217) (lf 22542605918217)) (lf 125907571875973) (lf 140754603131070) (lf 9371783745845017919518)) (node (node (lf 130303739125925) (lf 12349472816) (lf 130303739125925) (lf 130303739125925)) (lf 62127843434513) (lf 3547567) (lf 1144014369366392878)))) (node (node (node (node (lf 1597579) (lf 6443139118) (lf 1597579) (lf 1597579)) (node (lf 34637770743823) (lf 114361826410556) (lf 34637770743823) (lf 34637770743823)) (lf 12544182333624451366932) (lf 3408225)) (node (node (lf 113809185431687) (lf 8053850188) (lf 113809185431687) (lf 113809185431687)) (node (lf 105015642742935) (lf 1153049059096592422) (lf 105015642742935) (lf 105015642742935)) (lf 16443580645) (lf 1597486)) (node (node (lf 2080595979) (lf 1153055654153191432) (lf 2080595979) (lf 2080595979)) (node (lf 69823216607263) (lf 1153025970828460092) (lf 69823216607263) (lf 69823216607263)) (lf 62129722695761) (lf 92369177608216)) (node (node (lf 128105521160357) (lf 6567779561946705330196) (lf 128105521160357) (lf 128105521160357)) (lf 128106595147973) (lf 3178765) (lf 92365419561000))) (node (node (node (lf 13221798021) (lf 100062001266742) (lf 13221798021) (lf 13221798021)) (node (lf 62125695672337) (lf 17181573200) (lf 62125695672337) (lf 62125695672337)) (lf 6510288981) (lf 3457393)) (node (node (lf 10035389090457605750796) (lf 917600) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1531963) (lf 7674728333653995716650) (lf 1531963) (lf 1531963)) (lf 16577781927) (lf 113262784528460)) (node (node (lf 319523) (lf 765702099425329164) (lf 319523) (lf 319523)) (node (lf 35738356260913) (lf 1153051260133146692) (lf 35738356260913) (lf 35738356260913)) (lf 16443654372) (lf 10201235480)) (node (node (lf 1053936882281627786) (lf 1153055654958497812) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 5302214667) (lf 3490079) (lf 92366493712424))) (node (node (node (lf 110511187370119) (lf 12482936890) (lf 110511187370119) (lf 110511187370119)) (node (lf 1089973376620322978) (lf 6936768495413189017636) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 794719) (lf 3506559)) (node (node (lf 46730922074131) (lf 104462731952136) (lf 46730922074131) (lf 46730922074131)) (node (lf 104466222637226) (lf 1153029268558086192) (lf 104466222637226) (lf 104466222637226)) (lf 7315742763) (lf 17047249022)) (node (node (lf 1026915284114751620) (lf 1062946276330831884) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 869299194305118384) (lf 1693419988264583256) (lf 837756396002197534)) (node (node (lf 59926672416805) (lf 96768432144426) (lf 59926672416805) (lf 59926672416805)) (lf 114363102445710) (lf 3522869) (lf 11543412780))) (node (node (node (lf 42332338626565) (lf 12885884992) (lf 42332338626565) (lf 42332338626565)) (node (lf 1499191) (lf 8707709969688055742500) (lf 1499191) (lf 1499191)) (lf 1892547) (lf 92369915854888)) (node (node (lf 12282224791) (lf 6936768480020026228744) (lf 12282224791) (lf 12282224791)) (node (lf 69823350956091) (lf 1153024870645727282) (lf 69823350956091) (lf 69823350956091)) (lf 62129856929839) (lf 900799095412162576)) (node (node (lf 57727112241161) (lf 96766553096206) (lf 57727112241161) (lf 57727112241161)) (lf 1630279) (lf 2105598) (lf 864777997927317534)) (node (node (lf 130304812916909) (lf 129754184122416) (lf 130304812916909) (lf 130304812916909)) (lf 62128917192781) (lf 3293509) (lf 12482723886))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 109957605818414) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1062952877763674276) (lf 114361155321906) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 62127843385361) (lf 3359055)) (node (node (lf 9887797121270128132100) (lf 13422461000) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 11437512780695877238806) (lf 1153051257985663012) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 1990851) (lf 13087604776)) (node (node (lf 1261056275853262868) (lf 1153018270757289992) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 69823350956079) (lf 1153055656971763762) (lf 69823350956079) (lf 69823350956079)) (lf 140203773485263) (lf 79171280273424)) (node (node (lf 97318121824421) (lf 6936768483318561112078) (lf 97318121824421) (lf 97318121824421)) (lf 13490512007) (lf 2105536) (lf 86868935409694))) (node (node (node (lf 1409359877) (lf 917550) (lf 1409359877) (lf 1409359877)) (node (lf 91277957943850287122137102) (lf 114361960628286) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 778263) (lf 3539297)) (node (node (lf 7600770206283894702214) (lf 113257214640206) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 9076653869361651826838) (lf 8707655929791062081578) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15906676901) (lf 107214598209590)) (node (node (lf 10551960965571011592206) (lf 11408850956) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 140200686117047) (lf 1153051259596275772) (lf 140200686117047) (lf 140200686117047)) (lf 13577312604388730732592) (lf 100065759117336)) (node (node (lf 6789194545579406164104) (lf 1153014973027663892) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 128107668906181) (lf 3440913) (lf 819747497601056808))) (node (node (node (lf 11208302727) (lf 12214796342) (lf 11208302727) (lf 11208302727)) (node (lf 106114751766697) (lf 17181868148) (lf 106114751766697) (lf 106114751766697)) (lf 8120967257) (lf 3424633)) (node (node (lf 114910844559497) (lf 17046683760) (lf 114910844559497) (lf 114910844559497)) (node (lf 67624059232307) (lf 1153019372953288752) (lf 67624059232307) (lf 67624059232307)) (lf 66528037642281) (lf 13826023502)) (node (node (lf 1400995) (lf 1062939679260966924) (lf 1400995) (lf 1400995)) (node (lf 175926223011888) (lf 1153055658985029712) (lf 175926223011888) (lf 175926223011888)) (lf 8121147447) (lf 10201530392)) (node (node (lf 33538393350187) (lf 103365099356196) (lf 33538393350187) (lf 33538393350187)) (lf 59928820162573) (lf 3326245) (lf 11275272232))) (node (node (node (lf 110512261177481) (lf 139650460008506) (lf 110512261177481) (lf 110512261177481)) (node (lf 4094058517) (lf 828760198977306660) (lf 4094058517) (lf 4094058517)) (lf 1585320401457315920) (lf 13087408144)) (node (node (lf 1237015) (lf 6493992579054663139336) (lf 1237015) (lf 1237015)) (node (lf 4094124077) (lf 9003074054247129382960) (lf 4094124077) (lf 4094124077)) (lf 1941613) (lf 83572547584016)) (node (node (lf 127005875298439) (lf 17181376524) (lf 127005875298439) (lf 127005875298439)) (lf 581699) (lf 14093884496544902398014) (lf 1144001175226794014)) (node (node (lf 59927477723173) (lf 114360618450986) (lf 59927477723173) (lf 59927477723173)) (lf 44535523156041) (lf 3359035) (lf 139649520484396)))) (node (node (node (node (lf 1335429) (lf 6443073582) (lf 1335429) (lf 1335429)) (node (lf 26941189349391) (lf 12752191550) (lf 26941189349391) (lf 26941189349391)) (lf 14027440272) (lf 3539285)) (node (node (lf 43432789811215) (lf 13422755912) (lf 43432789811215) (lf 43432789811215)) (node (lf 135802102669491) (lf 1153018272770555942) (lf 135802102669491) (lf 135802102669491)) (lf 7315726437) (lf 107214597963822)) (node (node (lf 101715094446217) (lf 8560136001704948105224) (lf 101715094446217) (lf 101715094446217)) (node (lf 69823216705591) (lf 140750643200068) (lf 69823216705591) (lf 69823216705591)) (lf 131407344877774) (lf 9664364560)) (node (node (lf 101716705222823) (lf 1153055654555844622) (lf 101716705222823) (lf 101716705222823)) (lf 44535120437257) (lf 3350935) (lf 86869472444446))) (node (node (node (lf 4630618117) (lf 7084387493895012302902) (lf 4630618117) (lf 4630618117)) (node (lf 35737416622121) (lf 129755526299716) (lf 35737416622121) (lf 35737416622121)) (lf 103367511432038938879508502) (lf 3211625)) (node (node (lf 9346855575561) (lf 139651802185806) (lf 9346855575561) (lf 9346855575561)) (node (lf 101717107875993) (lf 8707664936990316838954) (lf 101717107875993) (lf 101717107875993)) (lf 7449944167) (lf 13087752250)) (node (node (lf 86441664369572064459407374) (lf 12751192076) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 140200551866527) (lf 8560226103384309628990) (lf 140200551866527) (lf 140200551866527)) (lf 2007157) (lf 900803496411463704)) (node (node (lf 25841543503883) (lf 1153019371074240532) (lf 25841543503883) (lf 25841543503883)) (lf 128107132035209) (lf 3375385) (lf 102265856147496))) (node (node (node (lf 11208417415) (lf 9371810782835944980538) (lf 11208417415) (lf 11208417415)) (node (lf 105564995944616) (lf 6494019616045590200356) (lf 105564995944616) (lf 105564995944616)) (lf 14564270233) (lf 3187075)) (node (node (lf 114361021636744) (lf 140746615259144) (lf 114361021636744) (lf 114361021636744)) (node (lf 94905178124558541550665770) (lf 7231970450385677025328) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 108807751456828358694338600) (lf 1597536)) (node (node (lf 88255274378863047984037892) (lf 846770192460890124) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115691389105) (lf 1153052362329145452) (lf 106115691389105) (lf 106115691389105)) (lf 16577880247) (lf 6862945487022662680606)) (node (node (lf 24741897609229) (lf 17181212708) (lf 24741897609229) (lf 24741897609229)) (lf 100948774286038799349235726) (lf 3326247) (lf 11543101484))) (node (node (node (lf 1138699) (lf 113262583201856) (lf 1138699) (lf 1138699)) (node (lf 7852154901) (lf 846777896021753892) (lf 7852154901) (lf 7852154901)) (lf 1892581) (lf 107212987285534)) (node (node (lf 3691241495) (lf 6494001586253917896712) (lf 3691241495) (lf 3691241495)) (node (lf 12685107373) (lf 846777896961278002) (lf 12685107373) (lf 12685107373)) (lf 15906717924) (lf 92368640737296)) (node (node (lf 1035927981061849222) (lf 140750642249740) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 46734412161093) (lf 141304358887615) (lf 9371765731446508404766)) (node (node (lf 103915728511147) (lf 134151828045866) (lf 103915728511147) (lf 103915728511147)) (lf 53331750412361) (lf 3473729) (lf 100062001020974)))) (node (node (node (node (lf 1597575) (lf 113257214492718) (lf 1597575) (lf 1597575)) (node (lf 34637770743847) (lf 16376070260) (lf 34637770743847) (lf 34637770743847)) (lf 679955) (lf 3391835)) (node (node (lf 87420906365067) (lf 6443139148) (lf 87420906365067) (lf 87420906365067)) (node (lf 101717107859607) (lf 1153024869840420902) (lf 101717107859607) (lf 101717107859607)) (lf 7315693605) (lf 10939727918)) (node (node (lf 972878684850667668) (lf 1153035862943596552) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 34638307647519) (lf 140753327554668) (lf 34638307647519) (lf 34638307647519)) (lf 62129856946281) (lf 9664659472)) (node (node (lf 97318121808009) (lf 114359142055956) (lf 97318121808009) (lf 97318121808009)) (lf 99135754527527676485877768) (lf 3227913) (lf 139648580960286))) (node (node (node (lf 13221568645) (lf 9371810780636921724982) (lf 13221568645) (lf 13221568645)) (node (lf 62126769446959) (lf 129756331606096) (lf 62126769446959) (lf 62126769446959)) (lf 1630359) (lf 3309933)) (node (node (lf 26939175837705) (lf 983124) (lf 26939175837705) (lf 26939175837705)) (node (lf 105565532897432) (lf 8707709972986590625834) (lf 105565532897432) (lf 105565532897432)) (lf 16577798375) (lf 927851487487967304)) (node (node (lf 104464276177038) (lf 15838576652) (lf 104464276177038) (lf 104464276177038)) (node (lf 9371810785588751548574) (lf 1153055657777070142) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 16443654372) (lf 10201169944)) (node (node (lf 129205167038635) (lf 140749837598740) (lf 129205167038635) (lf 129205167038635)) (lf 8560262142083443769480) (lf 3359007) (lf 92365419872296))) (node (node (node (lf 22541666230281) (lf 113262180548666) (lf 22541666230281) (lf 22541666230281)) (node (lf 3959873587) (lf 9002776810074652622884) (lf 3959873587) (lf 3959873587)) (lf 614427) (lf 3383707)) (node (node (lf 12013723795) (lf 93467615510536) (lf 12013723795) (lf 12013723795)) (node (lf 105015911276715) (lf 1153025970023153712) (lf 105015911276715) (lf 105015911276715)) (lf 1049465172316979368) (lf 1335416)) (node (node (lf 1026915284316102818) (lf 101166881308684) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 141300197728441) (lf 1144050111280365750) (lf 9371702681051725103134)) (node (node (lf 59926403964941) (lf 114360350015526) (lf 59926403964941) (lf 59926403964941)) (lf 114912858267791) (lf 3326251) (lf 109962706092076))) (node (node (node (lf 11476787339) (lf 105561170116672) (lf 11476787339) (lf 11476787339)) (node (lf 7852040213) (lf 140749837729828) (lf 7852040213) (lf 7852040213)) (lf 1876131) (lf 10940039198)) (node (node (lf 12282175639) (lf 7674611221371986198536) (lf 12282175639) (lf 12282175639)) (node (lf 35738356244535) (lf 140749837844530) (lf 35738356244535) (lf 35738356244535)) (lf 130307833233580) (lf 100065222246416)) (node (node (lf 57727112241189) (lf 140753326931980) (lf 57727112241189) (lf 57727112241189)) (lf 109964384813188) (lf 140754603065534) (lf 7600923336363444011038)) (node (node (lf 130304812884139) (lf 103365904662576) (lf 130304812884139) (lf 130304812884139)) (lf 53331750395977) (lf 3178821) (lf 864793387331960878)))) (node (node (node (node (lf 1335443) (lf 688174) (lf 1335443) (lf 1335443)) (node (lf 61027123585067) (lf 129754989428796) (lf 61027123585067) (lf 61027123585067)) (lf 12544308436063486623764) (lf 3440993)) (node (node (lf 113810124972175) (lf 786508) (lf 113810124972175) (lf 113810124972175)) (node (lf 135802505322663) (lf 1153051258119880742) (lf 135802505322663) (lf 135802505322663)) (lf 15638241477) (lf 139648916504622)) (node (node (lf 3959676955) (lf 9529573388) (lf 3959676955) (lf 3959676955)) (node (lf 106115691405495) (lf 7674728343549600366652) (lf 106115691405495) (lf 106115691405495)) (lf 62129722695729) (lf 9371702677753190219800)) (node (node (lf 128104447385737) (lf 828752501322055700) (lf 128104447385737) (lf 128104447385737)) (lf 114912455614601) (lf 3244301) (lf 92367030173736))) (node (node (node (lf 882795696851320965) (lf 12214501430) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 35737416572945) (lf 129757942218856) (lf 35737416572945) (lf 35737416572945)) (lf 5973385289) (lf 3482023)) (node (node (lf 10035389090457605750792) (lf 983136) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 34638710399027) (lf 1153035865225297962) (lf 34638710399027) (lf 34638710399027)) (lf 15503777959) (lf 13087014988)) (node (node (lf 352291) (lf 792723697592205324) (lf 352291) (lf 352291)) (node (lf 1441187619047702576) (lf 1153052359644790852) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 2007268) (lf 83570400690200)) (node (node (lf 8633913990596238000266) (lf 93469494558756) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 59928551710789) (lf 3522847) (lf 92367030583336))) (node (node (node (lf 84122371432581) (lf 102262635233338) (lf 84122371432581) (lf 84122371432581)) (node (lf 1089971177395601554) (lf 8560081973902582349860) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 778319) (lf 878288798419763216)) (node (node (lf 5704458261) (lf 114358336749576) (lf 5704458261) (lf 5704458261)) (node (lf 103366643826858) (lf 8560226095687728234544) (lf 103366643826858) (lf 103366643826858)) (lf 7449960491) (lf 7379382255796850196496)) (node (node (lf 30239724216359) (lf 140749299908620) (lf 30239724216359) (lf 30239724216359)) (lf 1153027620231151800) (lf 1693419988264484952) (lf 864777994169073694)) (node (node (lf 33538393350157) (lf 97867943788586) (lf 33538393350157) (lf 33538393350157)) (lf 130855844044942) (lf 3359031) (lf 94565516967980))) (node (node (node (lf 42334217707533) (lf 139650862661696) (lf 42334217707533) (lf 42334217707533)) (node (lf 34638307680295) (lf 9002857874867945439268) (lf 34638307680295) (lf 34638307680295)) (lf 1892515) (lf 107213658374184)) (node (node (lf 12282159239) (lf 7231916385199915925512) (lf 12282159239) (lf 12282159239)) (node (lf 35738356211759) (lf 8707718984583891894322) (lf 35738356211759) (lf 35738356211759)) (lf 69826572574799) (lf 900799096754339856)) (node (node (lf 26940786647049) (lf 104463134605326) (lf 26940786647049) (lf 26940786647049)) (lf 5302198343) (lf 17249059008) (lf 105563719991326)) (node (node (lf 130304812884133) (lf 130853695766576) (lf 130304812884133) (lf 130304812884133)) (lf 53331750395921) (lf 3342661) (lf 1144016568389681198))))))
set_option maxRecDepth 524288 in
private def p16436 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x193c23640078c9e001a236c62908d91806315846c88b7185422d45ad8c2e116a217c613085d0e0e300838281a316b40684c518962058e09e816288cb11742324c4f81de04a6231812888cf11742334c4d81e604ca2b5c4610ad530ce2278c3297d705245f54ba9827e2ea25d1c14717452e4e0a28b9289b7051c26d4b8182922e02289c1470a2505660a1815882df05140b741b9828e06e20b6c14502d905ae0a2816a82d305140b4437786d20dda0e0c147038106ee0a381ba837f051c0df41bd828e06f2130c14904c1098e0a4826284bf052412f425b8292096a12ec14904b92d5e0a48b568a5b15342964193828a064a5c3c1ed170d312e0118bcb01e20452624c01501c916d62da8626981b30342ae4c4786622f22622c47b09a530ae06f8c2a988709dc5374c4181d616c2301c4a109a90e563018394987f30442b04c3d81e6300a234c45d08d130ee23180e9025130e62018524986f17241a24c358bd60d0a302c6490c0916ce2d986490bda0d02619c0f300ca045260cc4610ac6306232ac65708c219542b34c31977a157a5e0c56308c20c3c2a5856682372f04212842302352fce1c2840b17e530be2a3855e846308c40af89d2985b0cc45d2441d88261072615c5330b61305e2318c168b7f118c2df4635828e18d2614c0e9020d309e02b810896c3118c18d8b60984b045407b82b4984710dc08a45ab8bea16aa303c6570c0d308631385f3068d18f631f863c96fb154c5be8bf4983f17cc1a24bbb82be0a225dcc463177518361a08bb90c192fc62318235011a2fc41a14b7d865a2df4604411b88c2046a60ecc110ab92f362308bcc981303f409c4397898a0e5a311cc090ab90a8e223862285430a8421c82a28237046c0944c1b865a2e9260cc54505fa2f3260bc129182b2ee41a24c1380ca2dd2608cb710c89177e32b85de978f104c5b18533178d303e2ae85898b12177a606cbd70c85184632b8611085d302e5f18329087215d2604c275020d301e5ee834497a711645e9462584ca27122f9c5f50be5188e5b186230c4a192c299855c8c1318fc3044c058a8e2da25becb7d05b9300e19781329803112c262855e88cb1114201846497cf10e45e7c321026516de2f585f10cae18942db862317ce04a22dfcbcf01d2189c09485f50b7d2ffe14285e38c92178a5fec10717f7187c5fcc6490b652eee5dd812897ef17c4312862308d117262e4865496df03ac1868b6e97c70ca40994bdb97c616da5b7c44908ba047c5b781288b7b16f45ed834297eb0cbc2bd4bf3813e0f724ffc9ff13ba086c4e94bf18be22efc0954bef893613c25f6c6250c452fae06a825a96df2dbc0834be981d218325f3c42508d12f9611b8344978311845e04be38cae186a5f0c32517912f06234861b0cae16dc32a8bc0813703ec04d4097812e04c22d8c443082616c25efcb6306822f763118bdb8c4a17c25ecc61b17af195c32a4bd582660b6c07c80fd04bd2f4e230854b0636159a5e8c32b17912f3e2248468979b159c32a86570bd60d025e5c0e301c2008a5e4c0fd02652f1e5b9841e8c1b118c17d811f0251180e30686530c052f16209843d083e2f0e5b98b628b63107c083860d0ca616c25e0c129085a159a5dfc6250b792ef631186250c952eee1a08bb98b6e172632b85ea829f00c40a744bf80b217243278592897b12fc25e843a976f13942864ba58aa615d214cc145056a0a6421d84bf17492ed6254853e9767126c269449d893a134a5d8c4a309ed2ebe27181ba975b12042784639829218e25d5c4e1040d2ea626f822100ea06c20c9c4b903262e4a024c04908752e9e25a850c974b01440b64ba380ee06f25d0c5d10b812e7e0a4852904bd17f630c85fc973b0524239825e97370e1c0114b998292005412f4b7980762de22c4c6570c85001e2c480068b17162c0034b5982862d622dac1090b2316442da415b828612840ad4b97894e2e560a1815a86f70da41bd44f989ba04fc03983c909f12e4e025816c972312ac0abc14302ad13e627c81b08c6f00bc03983c90c6e13aa31cc0d51701163e2c78638971f193c2e445cd828600f4256815a8b1b16342e641678916008c0b3848b0046155407f82a6971b14a429b45d38b9619442e94b87830e050c5c6815908de11c45c34b8d8012002c0b68479037905760a1800b02b92e2e0a1815c86f30da401e84ad06f12e260a184a102ad174632785d0970f05b400981bc970b10d415344ed89da18de04386370b4318642d04b838b3e17ee32085fa970314a41304155828605525bfc143007a12b40ac45c38c82170a5bec0770c6b13940de44f989d61744327863489eb13d423884f896f7195c2db48eb808212c40b044db80ee138c0e044d9868a191c32485ec8137026c09843a789b611bc26c417382f605cc475439d874e0e7421d43b989ca143a1d9c3b908620eca5bcc36909520dea5bbc143095a05725bac44f02312dce30e8b718ca61832213c42d084e159a1f0c38507c1144e27281c08a23144c23c851096df16dc32b85ae96db154c19c411b8ace16f4312865c8227046c21a811296d70b941a04b6984ae0a125b3c36508060ff41b84b65822a045c03182b496c7117421e846896c303bc0944b5d88ba10245ae4b5f88ba0ffc5aec44908c92d6e242847116b300e40ae4b5781aa097a5aac13b029d) (ReplayFast.packedGroup 6 0x5f45244cc1888e131c61884688e6b065c0aa46e5894e055a370c6e107fe102439a46e18dca0ff43704cbf888e11a265ec3fd08cd028e05180a1004532ee31884cc8caf11c42874287888e195c2344141827a05041434107889a041a65cc5290a6f128c29b4cb784ba14ac2ba4caf861a2cda640c44908d1313e2b1865493e727cc4fb82c313b9266621a8437076916c66408c4e8b2332bc15887390b62266429980df083e2dc4322860f0b222dca659c533148d26664cc85b1195e14cc1588739055632cc39b83fd0e8932ce233861f0c2615742a387269083120429d45b1856232bc4cc82ab0b621ce44208323065220fc3c689c310b92106420835106921cf441f80eb1966288a2d8c2ab107e32bc2d8835705da21744e182570f1a310412d8a0a8b6316c40914cb388d2187c3098bf90c4532be45b82b10e8e266421e82ab01be211c652c0eb195d26664cc88be977f0c340778a1b023e17945df812e933326641588742933316c44cc88b2988303e409949998a66037c29c8998983b218450d884298171c9c12b872a980b133402c85990c612ff61f48bc787760f424e1ca1b13863152320c0fb0c81162e1fc83bb06fe162a5b7cc1d0835286e0778c0493872efc2f245b185560ac44e185b1107e1ce406d8bc7108516c615889c30e722ff450d80db181616c4459885d16de1cf22d8c2b101de14cc20f860b0bbe16c4602872a98171e34620871a97fb0ac450d8bfd065204d45f180f901ca00e465989c30556302c5f180f901ca00e464c80db06ae0d6c39c8ca5196b06e46514ca58fa232943ee4cb3848e0bc45ffc20109b608224e1cbfd0a720ac41558a1b17d6036c43288470e8e095c45f8b6f0f2a2f8c07c80e50072270c1aa835705e22b1c4b08a6d03b61f925feca1b05620aac5fe8bfe9093151c2a288489947328c65a8cb3154a07944a54cb5838a076c0ec894e996707340e789589947328c52e893f03a6293a651cca3127a077c5284cb1838a07740ec8ab6995307340e88ad4994707240e389428203034c0804c498012312264fc4ab17153266005801901c9324e299883c8e73111c39c49cd80760dea458c56b17b2119a39cc441089a1ce239dc73b089222c24e1c9c31399281620486558caa119a4e1ca0504d2270a50dca1b193e2ff615880db055632a42a28c99088e0a8c234873d107e187c0758c9296bf2ff45af4a0981d6041a4e6ca21139a282250dc2ab193e328c3ca88c91436211a651c0db064204cc0738ca3116e110c45f8caf820e2fec2344a1b85da152c077831b0ca60a1450d8269195e14e45144caf86a214e45234a1b94360d445114cad888232ae2998bf6995322e44248ca788823296299854717ed10761b7841c908315142a3884099470ac43a34ca18aba2ef42334c9f85620bb4155832305b60b745ab80d50a5611cc24080e50aea002c01c835b09de08240de4c9d8a562d5a64dc52916ad326645987431882210a64bc00b037931062998c40939b09944e649c384e6270a502ca0504da271a5ffcbff0e8d32562a28bf699272fe40834a3186de28c2648c5330e79323e1c88a32981b151c220853318192ffe42388c910ca2f04187865981d6095c2a58bff0cb130366068bc091a3247c46880b712f93236204846a99170c04644c45d0681163e03482af01ee2dd2275c58f09d5195632a861a990f12e40b74c858a0215aa641c0770045195e32b861a98fb0c7463e4c8197b62d8a5bbc31316ed31fe18b8c7d811a04b263dc30d18f3047c30d8b7b189d31de188812a8ca717942f18bbf0cb2194a08dc11f062a158c08d46018c0217f41b84c118bfe171a2accc110ab131d65f6846898e703dc08c4c7184e62712637c4c70ac131b6032811298d710cc21c81148c8f10f41fb836f0c8d31a604e802298cf132c6174c6597b6119a631c06302253186079809701362f2a256c4ad06f5317e2a382a298bb03cc0984c5b8c12188262cc0f3023130fe61f841e98af0db429f4c55861a047c6274c05861a3012629c6090cb615aa621c4b50a1d2fde60e841e97a70cbc2ba45bb8c1216ea5d7c44901be18525bbc5010ad12dce0838b61885a1572475c45908c1195e5bd8bd70ca72f4c5b0463580ee18d2328c54508c1042607581088c9f2dec30d84688c932dcc20d4647883a2dc430e8466872b0dbc1ca841c8c8303e4011463f8892119a29fcc11083514e629f84730a7118ce22b83ce8c57124c5aa461588ce18745b886148c53119c5b9841e88b703e406c42c7858e116a1ccc4c50731186601e8b768c2f186c23346158a66107a2cac501063215aa2c5c4ff0799009e01380dd00b2162c2ca445d88ba2fda2dbc45d0b6d13e60eb84f88beb09d4621414f8932053a0bcc147175d05ce0bc81728acf05f4475412b88c604aa0b0c13d02c106c609f81b0836704fc0d9437186ca0dc21b9c36506e50f3e22f83ce883f104c20f441b8826106a235c45d08d511862308566825f118c097412788c6049a096c463025915a6230856887a7117c1e943cd88be0f321e8c45f07a117762fa85dc8b2f19042cb458b8ca2162a2fcc6510bf116a631f85a88c27192432345ad8ca616b22edc6530bb5116e32b845a81a3195c06845e78cae179a2ecc6570bb117a62f486328bff17a42ff43838c320e0a2d1c6190b45166630c859888db)) (q (ReplayFast.packedGroup 6 0x982691c1db12d52bce1768d18809f05a40b5804f09792b16274823d00fe257210ac257177e2b1410a8af29a430d3c5154d1f8286051c1004a7584ca29d268ec2f109e9346e2748a429a330d841ae83230af9345e1b0835d064e15f268ac4e309dd344e23c84ee80d7010c0354d11961a09c453a4a79910a14da4d9ca791365343e2a98578910b11cc24084ee8a0b11042258884879b0eec1f48505079a15aa686c3e908cd041e0778c8117f6041a634c4a71715026604c8c689a0306d416e4cfd89562e521c4c38907c532ee2a384470ab90d9e1b38cba950b0c345424ce585e2048a1fbc44707ed32ae1888cf698770bc46804c37985622e25c2c43317093066191857496e7318461943f78a660fda5afc0eb16bd20ce04f81308e17111c234861f0c262fe45b945d98bb221ea380c58f14bd192625289cc8bdf151c2ae43f787ee0dbc324846687bf0f7c1f183850821176645e85d90e8a17bc15688b501ee22f422384690c3a2dc4299841f0836036c1b78117089e22322f7c8450a8e0a8c45a45d9985622d22c9c3f70e0111862df846089fb11246148bfb1901130e22c812a844f0b9460c422586020bec419411d99ca1c2c3ba40ed811a100411b8305182a0d14212842d01de03b42f585ed0bde2dec2ec86130b5204ac2af8c01017a02fc08e84c7098601fc03e805b0b262e3c2e88cdb044e089427e81b2985732ac2168c2a982f08dc2a28501060e33f25e3c503178d30560468305182a04b2311c0e90a8a0c24311865196f62f5c3284b1b823e0bec60b46238bd60d0422686430b5e188a328c3090ca2116461d4aff986e341257cc3c915b12aee5308c7f154d2abe299887285872abc55d8aff05862c6a557caf9156e0afc5574af985960b0457c4c2586d610ea573c4e90a4514fe220853e95832ecc24d84f295532c3c58b83c912cd295e52b8aa903ba07145604aa995ce0744554427b84f6107a06cc0f101b1308e07a805294bf113c0328c2518d910c62188c228edf019452f83688e170bec3b743b1876e0ec424f837a8ac310041fe83eb0e15156e2ad84230ac114fe29f85609437151c6078a1a9a1703dc0318673855e0462338c6710ce6008a670c6770cf2008a02ec0f500ba04525b7c44b06de14cc5b7484188e221022a6c5530a9a097a655c44d01be32aa3b7c2f705fa1dba64ac4471929309e2268c26872b10fc1ca4bf1860a2fc2654c30319c10f3e0e483ce8b2b152c2ca4c7f838a32a239dc7390e75105e0778c7e870711346174109889a0422068c41701a10d9e1b38382853b013c14e4735806a1cd2684c0770371053e09d814e8a5714ac240847b1a0f143c2bd4bcf81e62f3a682c56305fa1942232c4650806188431e85269a07092c681433d941e0cf44fa4d0385e20812585c0cd0192019c2064a73962a2c2c1398a729a03092c10446cb9a020bc436581229a031b6423a848309ee121c29e8a4b162a33fe34586c309d21b4a52fc47d08ea134a525c5330d91254603184d48d97036c36486cb0db214cc20f8b710c3a1b3c66983e512ae1aec32386c28d9710f422086ca91e30bb419182da91cb01a41b44615888e1852350c19702b11a5627f86d50a0a1a5227fc50309fe1a820b9c8e514be05cc525817f11e10da61b4836b089e0ed24a2c94512a12a3621681288297052c53181e719951af61b586b78aa633fa35ac6b507d20fdc35b46b58d7a0fbc35a495786d20dac032844f076125364ab89650396253252fc8e51206297c0ba8a8c950b047c5424cff81ee10ea542ca8502510b3e12b8a66859b0b3c22c82cc8b7f11642df469b8d361a742454cfb837206ec0058cfa8acf05240a382de827b04f42b34cfd868a17242b54cfb88e2056267cc013037933de08f8c3a99eb016466fc5990b8913ce23c84f28f03337c3c04cf3862a20ba27cc49509f133c626e81b099df200c43f850510dd33b627f881a915b141445644bb897605aa675c04b02d1213e18e884e808f011c0b64ce9808e05a2673c0af01011d363a68757062e1eaa3a6c31d06321d32163c38b08190b1616282c699cb0c2418182fd0ed1338e2e285a10101338618d830f0ee133660208cd899bf0c344274cdd8322011c25d816c99b701040b14cd98966058266bc4b102c1335603b851299a710f42334cd1899a17a42e74b8389762e4a141c077009602aa140c283085a0a0247dc181030623ea041c02f06e22e0c0414c5380522d525bbc4e303e22e8a578c02d16a90f3e039820b03610dfe1bf83ef079d2ad628183f107a10a7621c85730aea12ec14e816e94f329cc1358af0821713842774045808a042c0364a53814201e232dc44508cd18262b18b76879b196c32e860917da0f3421084668b1713fc2c5854b18a529264ac8a5d03d22b524b4c4e3094e07d427948ef8c7a1882473c38b09a12396473818102f6061447248e791ce060c0bb88ee91cf2924473406d806601b24a2c94514f2073c4b4494583a607344a24951956a25440f28a52999f03541314ccd927607944e74a63999a298c4a781d11285298e0eb8a62999b25ac53e81cf156d332e66581d303ca2952665c953039a251a664c44707fa3282314c43d0c512a1621e8c6494c707a452845dd8b220ae213dc60f0bba09ea52bca57150a072c5314cc784da26f2662c2cb13e1330e27281ba9493) (ReplayFast.packedGroup 6 0x102423348b988ea121c29d48598a6617ba42ac533107d08fe17d823e90a3047c0468c768bdb14cc6698bbd0bd915662628464883f156420f4651888e14cc328484b8a663322410c4c7185d1c2e06f85330e150dee252837a82cb0f94066405382ca014a40ec1e913f9196e201861b0cb520062628c38885b10b430f47f980720552216c61308591f3647189cf02ea276a3dec0c9019e102c05547b7888214cc50d4225861208923cec8ef0a49183e15b8a188bcb111c1808c8b0c1e09a42f24241898e090429247018292051c16c46f5807233f22c7c4fb15cd041e13d8107106a151c43982a310f1041e083827b0e5a21cc43c887b0b0e163c43484c5080614e45578615169a036c68d83a68b1f03dc439844100ca113c2c781150f662abc06d8651898e30fa326c05501b6044a325c0ef062e2eea230c5811431041e13d887904f621b4640861b17ae192c426887b0b0e118441a810701b634c45e34461983621fc23088028c97320430d8b7b04f633dc188880288c3151418e84608897139c4a681d703c62a8a024c04d00910e561fc8394835b112c63341a7834e08d411b8714834f2b5c379411980c6092408c81ad034e03d4643422f845e08dc12087a0845f209c11787c48c87218c11b87fc8abb08ac39244d98be60d0a094c5bd025109ee26c833b0b0209ec29c855d148d17b6265855a8abb14cc44c44d98aba17b468985330af613622f6c55d04f62ee442a45e58a8e03bc1428c750bc9157613d855d0bda227a307c5ef18ea192a2f6c83b0a8e0a8c44c457b888e11722aec33b0c8914fe2238ca0885b14cc2ad43d587aa10ea13dc53f04f6217408f82fb01da16dc26c427b8a7e03b422384690c3e184c30d85df0aba09ec2bd842d110d15ee22384690c3e184c19d86450b0222e450c8545055e157c26587b8885b03b422384690c4e17cc216857b09b203b4216857b088e14cc6158b610e5515ee29f855d888e11a430f86130c36177c19d873d04f619443228c368a7f14e419d8587196510b629c80ed088e11a431385f3067610b42c38a470a66136642e82fb16d510b629c80ed088e11a430f86130c36177c19d8587148e25d4216853304f510b62c78c1b0a661ee445c8545198109ee223883f0a8e0c04077828504f60d362238c8a84f709a42ae423f860220c2081c31b19e503b6689827b109603b40778b6f103a0c0421640ed81da09ec081884a81db03b413d884b09b215ec076827b10960d3411f823517721fe211fc23f10a20dbc29f8801183e183a26cc4d9046a207226cc50509b220722bdcd17069a191229fc441083510b6077854708822fdc29f855c81db03b413d884b085a324c0778b6f0a662072216c0ed04f6212c08180ef16de2092081c0ad02062efc3f786f5046a15ea081c42d0a8e1bd2076c0ed109609ec081853310b2047c40e82e517e108fe11f84251635040e0768103109513661828643182908fe17d864c82072ee443040ed9a2634a4425827b01da040c2c787b68207040c182881c820708fc1a284d90bda109408144d9847e1362081c61316de156c263882081db34a413d884b069a040c380858f01d91c060568171047e095429c8aca820734a4157870101db0af4425827b1a52040c3de80ed0f391c064258b3304f6212c11f844109b30d1426c85ed085a184c5b78c6f1041193658d8643885a13622bdc42509b1153e2a9832d0af514fe321864d0bbe17cc1428267068109ee3898d17109634a41a6853f01b6153c13d88b3195a151c42186458b0e306a13dcd131166110420f8cad0c1e2dc42a385f30c8a156c421858f10c21f0417d82e5067e060413d454f9a5214fc07183770a72344c4598a31111514fe694834d0a7e113c0328c6d14be1c045b28d130a72161c07889bd0a9e34c43e688b310862bb422085470346157462b89988a9f096c583826704d62ca454582f3033a054c0a8837b133114fe6948d131166153c4218d1b11160dbc29f87c08a9f151c2a74d3185de048a1d8c38508160ec2693cb9b0769346e1578c629a2f0d342c085391a26291a29fc4cb0a7d344e29988b29773047c17d82e516c210945dc4b6185f6047c1728b6b17722d842f644d989b215725b0c61316c132be5b78826984b09d450b4c018a72285a5cdc36b173510a611d82e9068d0e56262841d072a2dc421486451801307603f8976978f13d468d87d495af091441345b98aa615ca2d6c5ad0b711f7e11b8ad6897f04f402084be8deb1fbc5b786f48f9b1f7c11b823b0f991f7e410822b0fbd15462a8857a977f0c1418087ee96df08d460a4b33860a2092425c34d10f116ee1f58093025e16ec5e3480190020c1417d87f89003212c188880092eb14cc45a47ad88de344a2abc47d090e155c61244d188ea11f426847a78f5a2efc3d3460b81b6048a1a6c8b308820d34694833b0a7214cc2ec8b3301b6107c3058b710bbe191463787c1056225d468b8d19183925d6123824d09ea1f8438984e900fe25d2599c34d0245153e5b7888a869b34a41768539069a153c1568349116621844218533195d153e1a68539116614cc58c44ad854e0a842a78260869b0d3429c82f105da0cec45988610fc214cc2ec8d1d09d2349c599403d807a12b2697c47108f2134a696c039172934ae1d783a69a531d0c61588b29a4f0c444124d2581aa))) (q (q (ReplayFast.packedGroup 6 0x70c5bf89e51322249c54685f7171e05540068b9102ae27bc23989e104de277c12f827d051a274402084b102fa058a542c4e7135929ae2738a6b135929fe0e18a7d806a0552535ca67137e070c39a4a6783a207a449349eb93d624b449381d5126d06860d0810f05751a8601a86a0947f28fc1c88a2e94c706544f049eb94c627ac0e98a1e94c707ac0eb89e294a3294449381c5124529460ed81c9137d26e60e38926936b070c27a49ad935626b40f181d713b926b64f581c913f926ae49489370396249a24cc49906e630440a749a38c8210ea153c2ad0aa60a9a30bc24d00c6032222ac54b189d0dfe22383ef08aa0dfc303861688ab111c2a284550ca915ee11a857b068926860988017003a02a24cfc54516c12676125835c8eaf00d408943cd860e0f323a7c74f06220c4c3ab474f8e9e0c743d8454d8a9a30624ccc149028a0a8247bc491136912ce19782dc825b12cc26f821b0259154655e839111ed12ee0b584bb0aa125d624d84ee8487090c3d946e984f61ba2475ca4b0db122ee3ca87698a661e323adc929015e236211fc23f11761da417c875a91770bdc17f875c81070e44041489d913a2702454c1d7149d13ce23784f2913b27740e78928912f1c5c299870e90bf2abc43e485792ea230a3f4c533103d1d7e18282f90ee512de3fb875f061a1fa21cec4b7073a0e9a3dfc7bf196231fc55247bf94ba29f40e58a508f4f0c8419282628beb267c2fa8d108f1f09cc533478b84d229d23a9ca6f04da2bba0ccc1991711183606a8b57063e0982300cd01004501ae087806a870f06541c3429783f21cd2035c03303420304035404f852e013a2ebc49703d22bc22e7c3fd08d516ee22e83428847108c63a405180a205b22d1c23705f20d0a28dc2e50c19136e2f5845d0b6e2f5c21188ea88af0cac6264431889228c41a0441f8612116461a43b186ca180219ec33d14190dc65068c2513250a661e1838f06e10a5e14b8298870f07e40ab437b87620dec1c3827304ca26b21d8c3b1083e29fc1378a68883f099c13a8a6a876326744d0826913450e1e1bd89ab04da26e21bdc27704e209ac57d415394c6332c0f581d5127905460158c2100b1025603a8ba9012a168c2ea412f8b9e175c096c161000a06c2049c093023303bc09640f58c362f5c30440f19456331450540e7933609ac505405d8a36147c5a7403f80ca113c1258c2f01ce0ac401f8bcf05d6032402e87bd0012013407a8b9b02320dec1da405d801630ea01fc0650496033c064808b01ce0ac43b782ad025e30bc227815118660174218811501e2054c01f8c1500161ef201fc03f02d205ca01fc3a3023200fc641820282a71d4c3d387be82a3039c1588c2f021a092c03280c905e2038c5cd84db15ad04663d68bb281cf01945ba8c2f01ea039c3b7844f186d039e032811301b62dd407b80e716d604bc125844f0232054c0a889cd0762266417884c106ba2fdc17a83870f1e22a444e8823117616ec42f43879a260e1c3c580ed112d0e1e220841f0a8e210a097c38700ca092c2c88b7501ce2dac22780cf08162a14223824b019e0f94064808b02262fdc61c82f106ba0bd4233861b16f6181c0978457023e1ff44318ab510ad30e606d86150f192a162c88d0b0f2a039c1258bf7019e0f945424387985e0194227876f070e03d461bc24b0192339417880e31876312a542c865108e2a1445b438780ca113c08a80e30ede30bc032824b089e30dc61c837b076a0e1c1788c4b019230ee03b8ad6987330bc5cdc065089e04541258c3b1a0603840648c1500ee2e6a61bcc370942126c61d4c37972a30dc3d68c3a986f0194125844f022a273461782f101c2032456b84d300ee349a617c24b0286051c17882009843337c0a74c158b9a2e5425083b48b77047c2dd4bf785d634622bbc32f0aea15dc21c863502712e5e5cb820502a92f560798be28a5314a412e4bc7891e12c41c9851d0999172e248813d06e217e42e54b0d97fe00e45cb8b95040a11c44a1c077038107660ec894294eb2bd453a8b0c9523057c12b8a90859f05341674bbf85ce095c0a68a689777038c0914bb996de2f646824b6f888e119a524c03502b507665b78a4903b2348a524cb6f12ba07945244b6f83ce07a40ee895892872dbc4a1893f03d629224a1c1e112852dbe530894703be29f2144c54b05112dae0798b7496cb0ffc2354b61860e3212599c2ff17c92ca61ff8c65082d2c6e2a3864a89af126c26b49b1855a304a148c291136106fe006800b05aa07cc0df848104c12a36012848f079226d61c88370936306240b4499f936226d4139899e8ff709146108c8c8c53138c5d1456b823e0bec095450585f615aa15bc3050ff508962ee82b6823b089408e441b887a106a21fc4470a09107621f841c80bb113c02e44c38e022f52213c31d16f6109c04684c289b31364313442b87e610aa2b5c3f308d610ac30d456981be18a222ccb7b17ae15a42b5845915192b9e264846495af08145cb8200884f2f5c5bd831d084e31f24a1c1e312852a8e20b8bdb08d519762508b58820b2fec082463387e2024c632812c8b7f0c7428085bf0ad219745f68c808857181c5bd808f025a04ac215863294bf1024518cbdd08cd286e587839116250e661b7839890a309bc142482f862220ba327c64f10a126f642887ce929b) (ReplayFast.packedGroup 6 0x33fc11288eb162903ae15e8021090e009c5f08263002211d462680f3043a0ca436585570b220d240888b950a760dea013c6cf0db21acc3638447044e009c16780eb043a119c30d86270be6042413086750cbe0506122834482132dec17d8c5508561982075c2cf04f21aaa013c2270db2111c35982590d8e02b413e802716de34341f886c0804f0e2c36483630cda1aac20986270be6187c5fc86130c36177c223845f0a8e0bdc1c180eb021228243088bdf068a0504142818507020b141de802684fb111c032811706d21304233861f0c26156c2af85330a8e1a9a130c0110042007400b82f505ee313433842278db2096435986c7044e113c35e827d088e0b3c2338bb90c4e1b54334824504c2141433d4227844e19b436c84470d661b1c16784670c362dec5dc8be905110b3e1f983f10cc50a2636986d9088e1acc16786c6844f1b1c35986d9044e041c2238289059f0fc423386270be60b3c623866f05f22f92167c2890d8e120c23e850b0b0a13fc52242898cea311c36a427d889e342c3b7427985ee151c22384670c36187c2ef861317f217bc33680eb10a22822130cc4d05ea307a12ec0ed0d7d096636c848708ea161c369853509a21aec26288eb1699087e0e4893a843b03cc4d041af94ea1e3c3a94163991e29020acc11f0b61054e0cf8a488297052c0a9411787ca255c35a40d989562e3204dc4dd079d008e4138329105a008c190832505ea20943fe86f30fe6207c2b1854b087a281204bc0b11199008e0118725065220b4190809705ea06bc3fe4097864a1fca011c3210ffa026c079832506520bd401187f50fe21a3c098883316e6022c3f687eb06fe1fba011c09b103e0ca417a80d91056152c2b18823087a008c04b865480471a641588c6100450366194882d181a207a04dc81f06420c94194869f0d1a1a44606869680473394011409781e6304c04d8097100e20541f3880e812f026c0798096813703cc41940979826025c4028403102d025e60983ef07e22022011c32100b6025c0118149028619f43488bbf028605241a482ce812f0c8402d8475003a00842438483002219fc0ac81b90f4e025c1a4834b089613dc09089b2812f0c843498021090e1e9c5df402384fa026c190832900b6045c079813118c22dcc04b88331a12058c0aa802301b20974239848109ee048c29c82f50696295c3f488571056202c40c858b1021058e5dd805f0692044a08bc32105ea016c10e854b0ffa1c943d0881f05ce095c08b814d01be058c13c421d865220b20d7c6591781016e3f2805b04c1045e0758b6880b7016c3e887e10fba10f45b1861f0c2621643f2405b8fc206bc3ea81170eb21f9410f821d0656016c5dc87d2843f1f8412c86f108121f8a10ec117189a1d620d7c11717c21d6208bc7dd0fc209643788b630c362dec0d782590de20a243e981170fba1f8412c86f116c6189c30d821f043a1f3a144c7dd0fc209643788b630c362dec4de42598fca09643eb87e10fba0fdc3ec42598512036c12c87d5089e019416887d10fba329c3f242d1855a31ca144c06505121d6412c87d502260ab43f287d102461f7417687b70fa50a2607982590faa0a245f187e6851309643ea8bcf0fa603cc3e783130fc21a2c344813116e620cc04587d70fb60dfc3f242598fc2096416887e705121d64079845710661f3c3ec87d10fb6152c1e6428986760a22168c259067630f43ac8289820e1f9208bc7e1022e1f62130c7e104c21c820d7c1af0fa1098638587dc84b30cec3f082f30d121a2c12c875918c2048a12cc7d305f60b945ef87dc849f03bc3298288843f1f9c21387ce843b17cc3ea8235043a1d641828344843b1f543448b7d05c60d1a08bc7dd0fca0fdc3eb8b650c362dec1ff844f043a087c3e882ad022e1f7406d86150fc9087e30f86130fba1f9421e8858843b03dc07987d10eb206be20b87ce830f0cc468741638bb6178209fca030c4a283209ec47b0aaa098415240dd863e0d7a049c3170125034601d8376817b0444086843a80b71f9c198875880130b4412e400794ce058c0eb8923000e058c0eb86191261001e53380bd000e058c0eb893502c6075c27381c3033226aa003c5cb02c6075c0e58a67000e0e444918929052e2332003c16303ae072c49480070b96058c06881d70386016c0aa829702ae0024466846f02da24940be813c80b7075c0e1805b125e0d2c127405b842e087c10e892512722e0c48f400782c6075c53380070056248c02d81d7032e233202dc1d7039624a2003ca6702c6072c0eb80071252248c258805a800f058c0eb81cb1252001c0b181d700b6034653380bd82c6075c491405b830e2492003c171000e04f40b181d70396299c02d400782e2058c0eb84dd039604fc53381af0432086c10b800700b7233449481971245001e24a836500820ec4316862f0c622e3c23680070bf2166466d8415053223dc1b9805b00b203ac12c854909d20efc22180dd017a16942d4860701a20f442298367085d0ec6020849506ca133c2668bc709d223dc1d885f70bfe150c5c780070b36336c02d805901d6096405e82850bc6169a2e5c4e713d504f62588391005612542e5813d09d2334246bc1c302a918660e1861882c7299c4df8a8514c62a1453389bf0386058c0cc89e882c7299c4df81c30ff229ac46b8a67137e)) (q (ReplayFast.packedGroup 6 0xe4089453390f613a443642c5858a107228ac57d06bd143e1ad8a2286370724496429d853a06aa127c31b049d06760e8819c87ef00a41fb429980560a62148c04b052102d6183857a812f23443ad80b5012d116660b87fc86d70dac22c450b8ebe1d92107c301041d141622284688a0722b441343e987d22ff462d846a85fb0c1c17e875c854b0b4c16a82a4899707a449644bd8b2a17242654051887612f402844ff8aa60cc426dc5870af113665e9832f087204e2268c32f05c109fe5778a9304fe2c22048c0911569132e11b82ff068512fe2d98a08896f057c54c44ad8a3e28d21efc3df081d12ae2238140893331ec4a6448788122a8a229c453191911f6032895088f3105c5ed894c88b30f8c01340f581ea2d7218ec31d0a0211620a0c94d17ba050222fcc0308722f4a229c24509b1107e2808237083d112e172811f17e1110e3e284e90f69110622088af0a0620b2220c50119d910fe5768a8b02fe24721d8c3b115ed10be1588c6287b7291c13b899a876329dc1368b18870733ac67480c8870301042588c0483ab0dac1ed8026838f1efc1c081d5038e078452a41d594c2075452743818f7e32c40f38aba84f30e0413c83b103920e0a1d8c279156e077c4a9427983c2078c0e5894e80bf05543fc805e83b70ec413c89cb03b624da1d8c9c1103a24a20eec1dd076110ae684813082bb06ec0dc847102b907160e281db12a90d561aa8a64884713845d343b188460ec40f488a8876324fc0e8894a833b01cc0ce85d686ab2aac0e7895e8697252453281c914b10c4e58c89b704ee29da187c01506b90a9e19382a6811b0c44046426993aa284c0bb89c482572f642ca4015825609a400a831f06960c2e12380d9827e0c2c1b880d9061d0c2e09f860d193611cc696813c84d304ac1a5801504cf091c006c13f001a04f431c830e801b003409fca0d140604fc133826913261bd450b421181420f8a095c12b04220d6400a853906150c3e50689c504e2264a185c13d044707b416e413d941a31c450b400d827a0dc45c0800d19f904f601c8d2508e62e52095c247002a04ac3d78223027a1e84188875484471ea418587a082570054507408d811a047c0958bdb16dd084600a82f106bd04f662080fd026e084409e8b92802b10ac1a7835b06aa092c123843f055a288c1878bcf076212ec4ed87a1042e088c4f8898503da00544e7854d085d0c3e22083130f321e6c18787a2888332dc50582bf0f5d10fe12382b9048e10ac21f844306b60d3c2208ba50e9d1106220844b0e3e1f0c3e4870b0f75112e18e87548887091c3d0444198360ae2189c44106260c2c3d544418f4a0c643d8443f848e2f8415c442f84ca282a215c35b1a410ec63a683b10f31017e02f8112884b027c09a42c58c9a0b12211c1dd14c22a9c0e7895c864308fc190842306160c5c3b84423905e1daa20ac11f05f616dc1a04413865e0b6a202c9fb11be02dc49943f78926060c5aa43ef804a12fa149c2930875089e113893283ff129c0ff8b5887cf1cec39c843d08861d021e8c5f51a4a06ba1e7cb1d1572085c54b43cd963a2bf41658ab8878b162458d43c3888e10f445b43bf908a102437b43bd81ee26c20fbc56305fa0d045e684230be105e60fb817887631e8c18d874a833b2e84678415b833a056a1ccc4e10a1d0e562b7857e8707071c4b5438187020e0c4a581d512b10e0e0f581d715490e064ae8aa703a62b520eec1dd03b6078c0e48a5483bb07744a381c512a507760e581dd12790dfe23784710a190dee202840911050dce00b801d01490da61b4840107fa1bfa1b4c6fd081222021b3c36712de2ce41e38b3c86cf0d9c5a183c512ed0d9e1e183c912e10ce619985b9067106be0d7875314e9005600a8019014906be3c581ae86c714345db8baa86932db4199434789be086c0398cd90ba606c2192ca511139008e0118c4c84430c2426d409584420252190c23f096d0b161fc82c4806300c424c42a781ee0a9a14cc495053101d60e5807480130a2c00442cf972611e45d141679332059a162c44107310a262208394850b11245af427d889230a2081c309020504a612281290686109452f420f848a0d142f88bed191901d6107807519e109e60ee81e3124509ae135826f1515098666389a484bb0fa438642598dc21b8c39f84010e65089e51b83c91459084e24b8c52842303f42564117822e276410889d0822f084c10589ec814f11cc622408f980610e45fa4027844e1b64013808f0d8e292c36486c30cda0fa42b44027804e097436c408f8d9e1b6404786cb0b221dbc21f8a4b022e119c30f8613014e156a047c08f004d089e359802704f61b62013c6cf0cf2089c01386af06422f9c36c88b914960964363848308fa2f4c28a869516a50966241847d1a0e15f2113c0270cf21abc11386dd0db21b1c2a286c30d660f3434e4227980610e42c38bd2821311245998bdd1979009e01386d881d70d5450c40278da61b1c36783f101d6009c5b7861b16f619b46558483090e11f423a869a814f029c26284cb0d09029e35c84c70d05009e01380a70d960ac43b782ad01d61b1c36786c90f6e211434086a507e217b2053c0eb011f0494363801d002e029c45c88eb0cce023c4c140eb8cf203ac084421d8afa2862084c0271172008400880e508ea2f842418ce509de) (ReplayFast.packedGroup 6 0x1cdc12c808d036e1caa0acc60b0839049e20485948223008c187410d8046099c1b040d98046145200ac023043a0bc4011801506be0c2c0864015802a0bc4086824702bd00560868353048e03641788123189205a400a802311e2049c16e410d81b20bc4011835d021a0bd41948287022222dc432884702b21e52088c53907ce059206cc2f10046044412383610afa03640b588bf17aa08ce4218231846221820b5cbd502d61e5438b88471052121c461416b81b205aa0b2c1650eda16e4418416582ca036c1b8416b97aa0bc409180db02ca20fc42a8bc482cb329c127885c82bf008c006411180460bc400680d981b2091c08640d980460bc4088815f0afa03641af415f802a008c17888f1064605ac16e855b024f07b45ab80a704d1044601182f101b20d7206ec02305d60372086c02317ed0146227805080af17643c340238046015c08681270f8e0ac4088412797c205c415c8c4d17aa0bd443288c3108e228c45f88c907fa0f0c22a4023867611ec02b802317c208945f082b117aa1f043da87b91092212a011c05702e22f8419d82b9189a008c62e8351069e14e46758127046611ea093caed151e057c42a411180ae2f841124057877e044415582ad0f2a22fc46187470f8e11240868865023e03a402b87170496339406d827d0b5e2fe45bd861f024e119c045816480af112402b85b516b90efe08882ab055a0efc3e0871d0e161ee21dfcce501b60444156833b077e11041e2847b8bb22282220c79101da227a1e2c65109fa1e321dfc7430e8a194439e43a987521c2c3c643a981d21c2c38787b9116a309c5fd8b5c82230444112428985121e12088c2b105e204341d4811104963394087856287530434143c861117e210c118c7910f6e22ca088c2b104620444423879507861c5c24c88c28223093c42a83bf02221ea2127c5471386093c3764231821a21940868831056204342a387af0df2218c22384c718622532088c53f0a8e0f14422410d822204320b5c16b02d211ec5cc410d821a06b63c8889f01da22fa086c10d02232f845e785dc821b0434118844902221d943ca81ad0f2e151467280db195a1e320d6c7950b221d542a7879309f608cc26381ad0f1104460888231821a0ab42c887250e3a1d1c39b81b70e92151467280db195a1cf20dbc4470a9e1d1427d8233098e06b665e83fd0f39044667280db09f904362c8810d0f5220ec423884507fa0f12086c1b70462339406d810d0f2e1e3445d8c950f29043667280db0b2204343e38ca70f7104362c882b90786092c1758d1f19ca16445dd803f021a043c0888ad7019e03242ab81b507ca2f2c233804d0c36187c21d85df0c26150432581ad105108c60db82310dda1e5c2a58795049f22ec3c483ff0a7d08c62c882310f8e0a1c3e54231878617241188b29049e2292118c717112e21246078b1a836f164417588f10462092c6728b5708e634b40db42318646164425d83a90dda1d943aa879502be1da4118853906b62a821d4c59108821f1c3d086ef07521ed2220c3230976172418b815f088212da2e4c82918be207a25bc5390462225c18b84b68ab70bac09143c5888e21542638467177a156a127c24f050e057c41442a7878a2082028c0f70aa6014415345bd8e0218020dbc201041206dc2774105889203a40828c808b731bdc32787f28b0b16145a245958a0222c22bbcb3105822afa08bc11713fd158e58680c88a07238c50080b7127511061ad8a9a811f023c2ca84b2885715dc2154369815a0da207fc0250ac5014e07f8052870305f41c043ef82fa0fba1aac4410a06231a1a5c3090b7107161aa81c5069516e61108342866b04c419a81348b670cc462645b185ee0d020d6c7a1035a2032215ccc3085610e42b945a9866230222d3c0071485105e2de84168b37257c2cd8ae88b4b245446783c91235166e1e48adc823b05dc47940b1931e02c45764103823a040a177c2ef00b50bf618482fc8b271904099410382061e0441b431590fe0c543bf41038206164a2ccc85f1801165631a81348b2732a43b5458b85f21d9a19ac0fd06690bce0e182f285270a5414940df81be207a2bdc5391922302c57a44e581ee19ca0b6c4e303e205b4278439d89ca0e72289c25d0e210ea62238b2881af035c12d439d964624341c88b1e808b0ea426a80450739134e0f4896c831b063425084d282ff05fc52e88fd03062b4a269c4b909a505b6237847119f205b20dec1c30379084e109804119e90ee61c5841082c312d41dc4157800205820aac15702aa11c464b4369880e0da2272c4e516420e4c48544e5871a0e3c48743ad8ff2048a1cfc4e51885020e03880af0105061625a8bb68303326428941398c8204c2044c641027102161cf83ad0875000e0428003011101660128058825b1744096417f82fe23a40c28a7a82ff06040bf890e814b02b405244eb875e15ea097c4dd041613ac09743f78052338c1fb440388060dee1ff837a84bb097438444cd841612c426685e9025d162625381fb0d4115fe0e18c688af712d40cf86028807100c1fe85928af3043c0914569818e1042041c48f0792020a201c70908061bf22b1c07119cd0ee61ec83b88abf11c4696455587f21c1a2a6c1cf12d90c5618a8309109915262398bac8997287c26589c684a7070c129454383c624aa29aca7d02aa)))) (q (q (q (ReplayFast.packedGroup 6 0xd6c27a8539038e29ca0a5c171022700341d6409982e202640b5816903ca23b452c817d02da2932053c007002e05c4006805b0332029c5608168814f05c41d383bd1a5e029c00b800d033200fc003805b06b60d4c0898b5703a2052c16d81ba83a300345f741cf802e05c4006805b039e0d6c29a896303ca29c20e7c00d00b625cc0f581e516921b94541403f800e15e400b8171001a07442c4803f09e6073a01fc1d1001a00fa0e8c00d00b6001c0468017001a1cd20e7c04704d1005e0038171001a005c560800d02e2005c5c481ce802f07440b8800d02aa074400b8171001a15e40b982cf01910746006805b02e20074651401782e2003429a8017001a016c0ec805f801a13d200bc171001a017c00b41cf83b2016a0e6cac9159609cc52d41c783ce07ac4a041c5871613520dbc993142e09dc4e2417985da05e2042c085140106be0088592805300a40ba821282d705ac0e6854c82d72a040e9894882d305a4540894903d62a1a0b4c16909a62c9a0b4c1e703ca25da046c08d0995059e50e81eb1265057e2a189f4828b09bc50b4007802e0034176815d001a016c003814482930e441f741459a3a290c1ab8d1d1429005e68e8016825307fc3ab8c68803f04a400f814507da0fcc44d41458a2604a62b0812907e20fd438341298ac21c142048892803f229c12e83ff1129003e007801f0d6101fe4f889cf039e24ea00fc01f0d9a003c356807f0cee1b44244848508fe11dc34d812905c6159a094c1470292107c36d82e1065a1aa41a686d680ff1b442448485028e050c23f84770292134403f85830d3614341838501160a2a2459a8265065612f4354401f8d9a1224242847f08ee04a4368869b05ca0be400f866b089210c408083f108121aa4362866501fa20ca00fc23705f20514354801f0dae2bfc36d414598ba022c079823705f20b9412b833f0ff617ac33285df0bce181c4198281059a1b1410d83f107a6108451841298cee047c17d86cd001e1b4417281290cca041c36b40eb81ee0aa2055c9cf141609b4523407f828e052426886da803f154c0a28149066203f4154401b84d60982007c48508ee0034278800f00360d6400f401b8036003402d81470286071200fc00d00b6051c0a181dc803703ac007c00d00b6051c0a4816905b205ac242814308ee057c007807f015629a40e884f10585003e008814702920b642448485003e003c00d814508ee1a440d7835b02ce09fc35141af828e05141e7416b85ce1ab20b4c15f0912050c23b8149069e14f40d7415f801a016c2428147028611dc27881c6815701fc006805b05ce0b2c584835b163901fe006805b05ce051c0a48ab106b60f32013c46f0cad0086008814719050076372813c802f003402d815f06b2008a008c07f0d661a7400884fb0d9e1b6422386c90da61b0c65e83fd046e188431e82410a4a200434384c10d7623945d7866c80231b3c36c844700fe07541b583e508ce186c3138bd70be61b4c4cf86dd00220dcc27f8b330d55004601380110042007400b809f020e338203fc6cf0786003402d80ab0cce05a403f86c281571b4c36c869d19fe1b0c1168559197a0ff435d8621015618f42c741698da6199c006805b047a120c23a84f119fe25dc4ae835b12c902c6058897a82cb0bd42ba85530641057e00681db00b505061c68912827b09e4102805a8257278c18d89f68237081c0a5805a822304443ae87ff06121fda088c111060a213a088c775060e1dc2086c2fb0b15040622e85b081cf0884184834081bb039c4e740d9887a0502047c32f011d033648c8175153902664678949030625ca046c08d03ce079449b408d924607ac4e54085843e27c2036c26d138900fe279849b08f9008e4e78a4303d224ea006c2f1001a092c011803f133a0ca42be836080af0c7432d403f80ae339406d803f117e1e5427e8746807f00fc006824b00460d741b0857d064e015c0468d1f19ca2eec36580e100da018c30b80cf01321032036cbeb07062194423882915221f1a01fc00d0496008c1ae83610afa15b4193808d19ca00fc0368c4919320212036cc49020201b2055c0270816075202bc057001a0364125802306ba0d842be856d064e0234672833b0e72312464c80dd020201b40428451113210ec2ec83fd06fa32f430f8605015601541cb88868157032406783d70155015e00680d90496008c1ae83610afa15b4193808d19ca036c19d8c49193204040368085019a015c1448788819b0034125802306ba0d842be832701b233940468beb01b6110427e857a810b019c3de406d961a158c066808500d90366006824b00460d741b0857d0ade0c9c0468ce517d603643c6881f10ba085441f40dd846220f206cc00d19ca008c125835d06c215f4193808d01b6036403180cf07ca185411940d981b62c3422080cd07ca1852046c00d0496008c68c4015802a100c37f85550e210146095894c802b0dec046400d801a00545f080510f2900360068051117d02361b4888907f6226a006c051002a00342b282f101b20c7c08d8864801b014400a82f100462324193835d0a72091c09e82230019014619d847b00a215f400a80dd05e20432028c01517c211041788023064e0d740888247098e01442088403074e2c42028c2f1002a0c9c088802306ba091c5f0844100a20ea438d87250dce) (ReplayFast.packedGroup 6 0xaa041c145010606f40f38022828b001c179408385da00ae16a802b028a00ac11e81d5037208240f6815f03aa18640f3829703de2c4c5878b17131a259c0418908805708f40ea81b9005607e4075c1e7044100ae11e81d503720b540f3821f047a075410b82d505a6079c015821b170e065415d8c6b01d508f60f382d5015508ee0f383b106260b545f5405d80ba2ba428b851f15d508d6145801a82b700e40ad422f83ce290a0f1cb3d0a3e2cea0a0c14111be2cac1c88b2e828305044888393165905061c7814083bf079c0068013025b017c0968a1f13fa077c49b412d83c607ac09641e393ee078c496415f82be2852116c0e70a150816179803e83f306541024145940605144c9407980f204e20fac1e7143102de44b80b683cf001c2c341e19176039c42f41bf890200640e041a7839631aa0c4c02f092a0f242764149804a078206fc229034e08bc0a4882501be1c9403180cf103e048c1f280db0c2a20a206fc14901be052411481a7045e06243b284fd1049062641284490246036c409881f08d2191c30f880d17f2019c5f98a090192206c3f9808b07d2311c1aa4149846e069c45e822f045205243a28063019e22d409183e501b618544614149867605240c485831445052611b88bd08920b940a4864304ea13f43c98bd1194a21120c4c237117a11240c48845188e08543c94189846e22f422482ff0c1612fa0a4c8bd0246036c5e288b48057078c0ef81c9164e2b0c29c8b51005600e40df81488057078c30c8b3d03ce235c2508b49162e085c0c4891b00562a7a0f8c00502a106ee4c280b3127505f658b81eb12cd05765418a4d02fa23b20a4cb0304de26ea075c2b501d60aea095c1d313e102de5e2870e805702dc0a4822d005502360d18bb2802b08d4095401380be003400983590119004e1ac8013047215fc0064013801a004c1ac89ea80270d4c1ac800d002a004c12681f9024608ec16d401592d22e1c1a9835b06b200340dd8197024608f400a80e102ba07c45ce82da802b048c11d82db03ea07cc1ef801502ce07cc0fa801507be28da11ec2a1170a0b4411dc039003f0354072401587ca007c1f08014847300e409141b989c6129c0dc4235846a077c4dc423593ba074c4944233884e186c65f4113832a044a111cb97033107ee1a98394805700ac11141d983f600fa0cccca30331072e1478c9c825f072c097417b82f613320dbc1d9036d08ae0078c5d193204e20feca25132a106451441bd83fa002c0de42219276290c0f18a00837b21040de4217833629fa080c2e50201011624f804483cb287449981e51391067610b819c83c302dc040412999c62d5201fc00d0b0e00340f08539148e00fc500406d942e01b4501403f90ae217c11b803e8037006c5368129160d05561ed89ce825309dc4d740e781ce04a4171841481cf039c094c27b117d039e0aa822101ce0bbc119822b047204a4157827b0f3d04a6073822102aa08cc11481290aa60cec230412985de03dc1528325025226b2119c2e3069608cc11081550676161c60d827b118908ce11082ef02aa0cec171823b0696161c60d827b119105560aa827b108d088643082e30442219437c84470ffa0c1411942218676041c43240e7847a039c0aa884301ce1d0c073833b0b0e306c45f86231181039e1108235060a0b8c073833b105a161c60d860e844308843a4815506761914393422185c60c2411083430aba0bba11ec86104f61ca415b823585c611246444215860a32220aac23505c608541a6815505de0c045ef885a846b03bc180851a842b03bc180851b02aa0bbc430415585c605541a688c305c605541a684290be22fb423583fd11450556412822b05c60554389833b042908ce11a85ba8463149c4778466844712441c88380843f2584490826f12f5086e4d48ac704de2bb210ac107117d070e5e1841a803b070c00e408f8386023a094c1c30251016e5ff805a82d305a402d400d801a016a109c1c3085508260e1865c82bb070c0ae420786c6016a102c1c30ff1080e0e1862884032c3402d41fd8386327a0fdc1c3176107e60e18cfa83eb070c66141f3838634220f8c1c316b107be0e18ba283db070c5ad41e983f6016a0f3c1c3171507860fe805a83bb07e402d41db83ea016a0eac1f300b507460f6805a839f07c402d41c783de016a0ddc1c304a106e60e184f6836f082402d41b58406016a0ccc20100b505b6124805a82d706d402d415585fe105a079c7930b0e03cc5f1857c825b24a40f0893681472e3c096401d82aa0072008c011014505a600885bc82b300444d14139802204e2044c0110111053600886408297004463040a780222f2a04cc0110915005e5b881588027005c1588012802f026400b87c68133005c04c8013055a1ea204cc0170f82151c15180170f71004e006814b029a03840718007002613d4053824d0a6a046c0dd847109020262053c00d014e016a009c00702d2004c0a680e3029600340dc813d001a016c6348cb482d314e400980070296003412681b90a6a046c2a483d0829b003421785350a7206da0a5c2ed15e614e4006824d0a6a13d400b805b088629ca053c1d9027a14d40108616807f1fa44144017800e005c01f850f007e001c0b8800d00b614d40a68a6e813314ec1e8403f814e073c01f8007002e003402d814b0132)) (q (ReplayFast.packedGroup 6 0x48e0da8833086e027c1ee8bf3038e0f8c1bf822b0ad208f4091808301a2026401c807902c706140b1422b803a025c50c819b01cd080e585801c836b071c28883551489069e0418033018608aa0bfc44f0131058e0b188e282fb333401a4141828206fa086c10d04750526041803301c9044623b848509dd043617e810d022104fe1728862825b286c484412995b20e4456f40eb857a3492071c0ad036903261da80988123091411f404d817a090c075401d840e007450c4047807e128c073401d803a05fc0f3401d8192079c04b808301c2038c0948021009a00740968047034e05ec14a8090825b016c2af894280db14dc03640c9812e04a40648083027e04b200ec01d040600fa096c1f3025904fe16b813e825305240be8084819304a411c40978192025c02742438722044a003c3b3000e026210bc97f015e24ba0fec3910131070e5ed8c8081cf00fc68a8084809f1bcc38a8717009e1c6460b8216809f085c0278716816f0e1404c404f81ce013c37387130e161c3a027c539112e1c3c61e87130dda013c05b81c30dd21bcc06d836d065a0c140fe40e78486225c29c80e684870b9437c404f8dda1794389400d801a013a120c00d072908fe006824282cb00340b24111801a044211ec00d066908ee0068314847300342cc4235801a14ca117c00d09b508b60068338844700341a441a1801a0682110c00d155d087e0068254843700344354217801a1bea106c00d10e1082e00687768413003443a4207801a161a102c00d10dd0806006887a83ff003443941f9801a21f20fbc00d10d907d6006875083df00343d941ed801a1cb20f3c00d05750796006887e83c3003440141df801a1df20eec00d0ef50766006877883af00343bf41d5801a21da0e4c00d109904ae095893a838f00342c0406580ca02620dfc3b3013106f65208a3d071a28ca034c069013106e600685110b09042609e8085094e13ba04cc88d101a06f40dc888b089206fc04c8109166617c45f6894d0df906e604c81c7037207241978c4d0dbe06fc0de872305fe222c255872e838f071c0de80990dd606fc3b082ff111603643c141c990a6072444541cd980e18fa0e4c1bd013206fc17b870305ca114a04cc1c70f0a003c0de81bf0132222c22484690c4e17cc599880c813302643984137865e04dc212852b0235071e0de827b111d06fe0df8838837306e444841bf837222440de888f04f6311c3c241b9837206f60068868837322344478c17101906de0068644836b00341294107801a041a0cec00d10f1066600688348133052c0414091801a0ad203ac00d0565017e0068cee80470034199401387760242006c1df001a004c02f802280270264009803500be01d2003c0070739037e00380de8317001c0f2417f800e15e20bec007047105ee00382da803b001c00e4167800e059a00bc007002d05e600389f282d3001c0e6415f800e0f4202dc00700b5055e003816882a7001c0bf413f800e04fa0a4c007044505160038206827b001c09e4137800e104a097c007096504b600382008253001c19e4123800e159a090c00705b9046e00384c28227001c56740f9800e046a075c00715a5039e0038a2081bb001c56840bd800e23f2059c00705bd02c600389868137001c5924099800e04b40064095800e2872047c007128902160038198802b001c00a4083800e048a03fc4b10b8616340ab862a80eb001c089817d0019011e00380bd024500fe00381b6806b001c511402b800e023a000cba90baa168403883cb0166020400080948037001c50f4009801e0262003c00703ce24ec01a802b003600240f38a4713e22ed403984dd031228ca015c22f0056081200dc1f5003600240f38035007e011c0ee88e313e2290c49d8a0100e601fc2ce85d119e201d404d820d130a276c1488a2a80ff01cc0a44047806a00fc297802b003600240f38155139e27c40558a4317d624ec146828b13b61f340ce8a2a806b0bcc015c00903ce0bbc03f802b05de00240f38035134e24840eb89b5137500d6177800903ce07fc2d3402b8a720bbc00481e7010a00ac06d81e702aa079c2538387143100ae17781e70012169a00dc01b03ce24ea00dc539001200ac01f801b036a00340f381f503420552015c1e70036002403f401b808e079c14b8153006a00ac01f801b0b9a2e542468a011486290451984dd0a3e18da023c00903ce27c2015c57f01d5006e14b819b0012079c5668ab3039200fc0da8b17006a054c589851f00362e542e6846f161e13e410580471529006e58b848f0a3e13740b8818b152a12c40bd812f07160de4554400980560bbc05880e7001200ac00681e70036037411f876d0ee6095c58081e1196e14a404140dd801200ac0ea8133024203e406e401b8162039c00481e705c6006c45e879310c603f409b8cd51a1e07dc463401b803602c4004802b038e039c0f38765045a1f7a058c02b03aa00fc0e3800d03ce14e442f8b5110f62a2c24b897b15da147c28c8521169a2d4c5a38cd5131e02c4038810302e234ac21f401b9792002601581d50a72002409081e7046a0c4a004c539005607540f3823b0252006c12d81bf001104a601581d503ce2fac055405d80ba2d2c5a4851915c9040e016812881bb079c0aa8b8101b9020e0f3833702062cda015c08302f2020c27182f303b2) (ReplayFast.packedGroup 6 0x20a015c4e107c500a649d88e3015e2612006c03b026e050c08e803d004e00a40068163010a0a0c04b400d801a00aa014c03b0106052c0978143007a01040b180c5040e00d4066804301f2013c0228b1711b629dc0148a94809f051c61180a702d604fa022c03b029600f40a1804102c6079a021c649010501060d4801c8077020c01d815e806701dc02180a8805f0f640b2402182c6025a007c22d01e1002e103815d1481001e09a800b01e6001c09980fb01a631340138021029200ec01c811b040e117c2398437086a00bc07380cf03460872005c007026603ec07e80d3057a04d4010894301ae00e44208009840e02aa003c12101e60af4020800b026603f421c8437086a009c00780d714a6053401d8039006603e400480c9015a001a004c49b00da138425a8423001214e42964041826603f409080d701e203ca005c13301f6034c6268027026a02a400580e4800f06fc0a0800705820afc0688aac805f02d40648407015a01d200ac015022200ba01bc2070a0500be4ee89d3068e24a2016c05d0169009628c80b48007147c05a4001840e016c0008a01000602ec49d4003800200740278067006e06f40d28a18800301ac00088e3000624ec065802516ee27c4095807302c607a404089cf0b3e16741fb85971482126c0c989db0f9a028c0208059148a12d40e2400380b601ac05a8a430a3a290400088e3006a24ec04181eb078e058c001859f0bf60a64519803b16f2127c5238b9504e6273a000c06b016a00d402d893b01060004521851d03d60f1c5208163000601142cf8a330bf612540178b67113d000649d80c1130a01c42c489cf02fa00b40e7808113e2167c0008a4519ba276c10c807f148212d40468a1880d7016c49d8083037602e4471806b1431021e033804e80b728f402d80870222043c4e4809504e2265c0d08a1080b7021c0b8810f1392056c04a88df00b605d44eb84b9093a0612043c08713ce02540b6816713f6289c04781fb1471023e08789c902b628b4043808f029e17042e889e701462ea44eb89810326016c0c880cf018105b617a82c1024203ca0b3c10f010e08a4042415b821e27240cf8094821f021c4f38095021e074c499410f821e056c0cb808713ce07a451b84dd126601cc0c485cd1459056e508816700b6056c0414167821e06542e6405b946a237c02d8a2c821f05dc0c0801c810f025405a81671392021c1398265147632e45034087816a059c4e48933146e00fc08788df02da26040da85d7016a059c4e480950106021c0cd8226810f069c05a8167007e021c51a81a31421021e2e285fd034e063c4eb85a1016a059c0c58933139200b40438005010617045c7803f021e237c0b68981036a01dc51b81470a2e335c5468c51147228f4516803b048206bc51383170f11063e05a8167007e063c50841a78b8a168405a8167007e24cc0c580cf034e000a0dac1750306275c0c98a34834f02d40b389c9012a089c0cfc08303372de40c2c273147505b604580af0195043e05a8167139202541388265132e281c5088033021d059e0b381d103b627ec0bb8a37003a067c0b6416782ce25a451b4181833628420bbc405009d05b629084ac827f03cc17281ee822b153c079410f81aa043c072411182e20072079c11101e620c2088c8650222072413d87728223311c0e48867016a11644324037806e057a083c0cf003903ce430885d18be2192077c17f00ca045205ac0ef117a080408388c7104e02d446140ef840203bc092811101e600d40b6832f027d044608880ee82db03bc62681118e8a22f40838083188e036c42282851141041e01380ee80c301840a640ef840203bc4318793020e112c41340ef822203bc0db884481df1e4c08380ef195d02b605683b882cb02b420740a9815a02a2067c0ad043d013e067804e8197032c0274137826e013a033c067009d0196032804e818b031402740c38186013a063c0c7009d058e0b6804e813b027402740c18182013a013c027009d04ae095803480ff05dc03f410d82ca04320afc38b06ed05761c583a681330edc04c414b874602620a1c3a5013104de2058098825f0e6c04c406780ce0262030c061013104b61ba809882530eac04c4123875e026208ec3a10131041e3c981071185044645e88c30f26231c0838233104d01d603a8916819b057406681830239018e031804e820f041c02740d18aa20e341c988f4813f0ecc04c809f01a204a448040d1871a0e4c47f409f8766026456f8903071e2b6a03cc21711b901d65a08391167101b611781c680b70ecc0fe4027804e050c041809f0296311c112802b840e2862013c027013e00ac036813700b501b604f80270056311c041816d00da051c0a5813700ea250c240884102bd01b604f8c47004e00ac0b6808301f204bc08888850296333c03a806c805700ac4da81f301f1009e04f81310872009c1038572804f0344101809f026a0cbc62e80830ade009c03c810b030203e2068c09f026a04c421b83e30ade048c0688079813e020c0a1803900f2084c0e840d1813e04d4098843707c615bc1ee8bf3024615a42838509010603441978c5d188e05f40b6812d01f232640e0412d8132135c03a812c824704c421b83dd034e025a04fc083036a20cc04f8bf3086e0f741f181c7013203441bf810b045615a4091816301f1))) (q (q (ReplayFast.packedGroup 6 0x241c575818d002900ae0048023008e0124000814b026e028c05b8989079200ac4c54047804600240008137008e081c09181290296130405183e5019e068c62c83e7009a03d4029c3c9146501364598743185622fa024c0230002052c0918137016e022c05782070b4a00ae0158974808f00041f281370296041c00480230982028c10381ad014e188431e807509ce166c0d18aa88077081c49d402d89be2ea401681b28017002c4ad402d8012118c08f856b059216b2010c2e50011006604e83888027008c4da80e301a5002e0118af915c100260118009033a0234103805b009a290c0038a33079224ea004c02303f20674046844708ce186c5bd803b001600244da820703ca00640cc81e101e2016407d81ef0116011c010400b801600ec092804900a5002e01d80130012014c00580b702fe079401686b70331002e01181f900fe00ec029808d16de187c302861d16e2002c01681ff03320abc072403b83f2075c0118013040e00240f2803b0332009c044819d16de187c3098221197500ee0118027011200640c383310b52141c1ec803a8027008c009802700ba017c0cc820503ae03e430d8b7b01260782009c19d0046081407c861b0c0e004c0f04025804a008a02fc00903ca0814031805f00a607b410381f903c2113407480bb0622006202fc00900be0834623820a80bf008c04a81d7004e311c0b2805f0371018e011806300da01bc04a806900ca01c42d981c70a22017c01380cf01222baa038c1dd03be07d466980a5085901be01182c7011e016a036c009041a16cc1054065801208242d981d880c7008c029808d00c6008c029808d01b2014c07b80ef01b607e40ff8221178900b6011830d18f203e2004c1ff033a008c03680890012334c30d8bd701560782004c06d001201940fc802d033a078411981d680db008c013805d03f202345b781e103ae034430d4065833a07840cc854b063203b421e81fe801300240f640518132001c064400983f20194013844d033a00240cc805103c100260328027001203340f0406580ba075c07981e080c70b1c02d404d936a08d452140438046023c056805a804b022406c402383ee010c013889f1132008c3c48b630c3622940688812804700943c4804d004620ea026c81305f6047c2db82e501810096036889916c6189c2f9881300f20d12001c13d007e00f42cd8367000603f459e8025167e05842758096800700fc01e83670b3604f40268977000600944b98979094212d41cf88e7026d01361e48a42808f016c02a8027018e0074041806301b607b40eb8105033900464da8969039e0192002c9b5039e00144b489c0800b26d40e78929136a138c0e784c1008e027c023849312d226d40e784c1000e0134008806f0009004624984c107ee040c0b988fb04e2099413988d511f2241406a828d173d00164da81cf008e001c0388011000a27e2008c96909c626d40e784c102e2060c040817311a604dc675828300220022002c071000a13044da81cf008e01cc1c888d880e726d44b481cf026e05444698065803a06a40138282809b054c05e804d022607c40814047936a073c4b48047092625a44da81cf00e601c40818171010201940f3816880e726d40e78073019602c406180dc819701cc4da81cf12fa26d40e780c304e62b8a04fc09f094a13ba034c17f00d2139205ac4fb010d01b618082ff0ec5010e44f806d014601cc0218737039a0bfc40940439132227c21e80b5114a227c03681010196010c3c440b5913e01b418180b481b3059402d40b581b22262009c0130169015e02b80b481fb078c05a40fb88f202d2048c091016903e62e780b481eb08c405a40d981b202d2028c051016903ce2df80b481e30a9c05a40ed824e02d2072c2c50169035e57380b481a72b1405a40d1863a02d2066c0f50169032e10780b48183168c05a40bb8c6602d205cc559016902ce23280b48157182405a40a7991a02d2052c4c70169028e12280b48143140405a409b89d202d204ac3eb0169023e1fc80b4811b0ff405a4089880202d2043c5230169020626480b480ff131405a4079846e02d203ac527016901b641d80b51146227c2558813182e0be4036407387ca0002024c04903c100ee04d803b0aed01b601188a4803f020c00f804480d7021c00e405d80a6077202cc3170231014e10d80ed03a901260f681d7038632aa007c2bd001d011605980f2808730f4079403b857a250a016c45701e5008e0db80f28033306c0794011857a0702007c00f01e50036003805a80132f440794007808a11cc01d800d02ca00f4021803f019e04b407c8007025e050c041800907c60dfc00880790032081c086401982f603540ab805316ad004601e804301f214e4003803b029604bc0a1811d00320042004c03b001a14e4003814b0286047401e8077014a012c02481ab0396002200cc2d70011004611180230ade0f54149829c801300f40044007801a05940228207007604b4254847708e6050c021800d029604bc08e803d000e00441bf8c2d09b200b400c82630155013e471898501fe24ea016c1590ae20222008c03d007604740a1812f029600340218207095204b40038477042204e2003c47708e60f6400880a1005a0564067800702aa2d5c0554007809e06ac14f829b000d013e1478295000f001c22d4045939a) (ReplayFast.packedGroup 4 0x2a008c03f0026138c4ba801d002200cc033401180ee0104008804b0151006e01a89b50056006a00ac02d006222aa009c001026e004c10380148007000c011400981be002200bc0170045013610a80088093191c01140478792008a01dc36f004500de0518008806b026c0114031812a008a017c08f004500b6046802280570ba4004402980f2002200ac009000204dc0518a01000204dc0678023000204dc00a8171000e00ac49d8a33148201f41b283c90922290c0f481cf139e294c4f8813b0c5600c42e085c70bd200b452283d9021604c4014847700c100b625784df099e11b42988a79148d00ae0118015000204dc01781c7006e001c02387ad005607a40e780cf028a00ec0b8807b00fa00d45198a411196273c4f88a45078218ac26f85c10ba200b40d880a10f2d011e0008137005e071c5218023127600dc0038052806f008c4da809b183900be0008137002600240118001016e04dc00a803b005e001c05183e5040e06b45b286270c4216ac31e80bf0116008c00083e514660f8c1e480b4805f01540578051040e10cc4c2802f0ae500ae00480a314010056000802b040e005409b80cf0346259a015c001026e048c01b40158002052c0918137008e00ac01780150012008c05182070b35005600480a312ea126c27180e7040e)) (q (ReplayFast.packedGroup 3 0x58c4fc40058052002c3d68003005e141405980b901ae1884002863d010e13ec004801902de045c0b187c6801300a4001802f0a0a188431e808709f60024222804d0172015c46480210229002e037800280131e4400180830f1a036c02440038026009400d80030026005402d80c5018e001c103893b130a28cc02780470b3a290c2e887ad039e0e644f88ba91489000e0058003027a020c04288850072003c00f80eb001205e2007c00b0006004c012813d0212138400e888500d6030c041802702fe1394070825f008a081c007400b8026007404b802500cd000e0098015002225a401e800b040e000a005c03702ca) (ReplayFast.packedGroup 2 0x441280010006020c06d8049103d000600080270086000a000c0030086006c0008005040e28cc023893a800b000c017800c800300a40018005000202cc2608029005e016c00389fd147e031c4704001800a000c0008007116600ec5174005805200040038005000600bc459803b002e18ec03a80810f82)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16436 : (runProg 6 (evenMask 217) (s16436,get4 s16436 0) p16436).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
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
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h28 h62 h64 h70 h78 h80 h87 h90 h110 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u110 (R u109 Z2313 109) 110)
  have u105 := (R u110 (R u109 Z2314 109) 110)
  have u101 := (R u110 (R u109 Z2315 109) 110)
  have u125 := (R u110 (R u109 Z2316 109) 110)
  have u77 := (R u110 (R u109 Z2317 109) 110)
  have u46 := (R u110 Z2329 110)
  have u112 := (R u110 (R u109 (R u78 Z2359 78) 109) 110)
  have u106 := (R u110 (R u109 (R u78 Z2362 78) 109) 110)
  have u102 := (R u110 (R u109 (R u78 Z2364 78) 109) 110)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s16436 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5546 u87 87) u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1142 u70 70),(R (R (R Z7342 u16 16) u64 64) u80 80),(R Z1142 u70 70),(R Z1142 u70 70)⟩,Z2065,Z3649⟩,⟨⟨(R Z268 u14 14),(R (R Z5791 u102 102) u112 112),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R Z1381 u28 28),(R Z7460 u64 64),(R Z1381 u28 28),(R Z1381 u28 28)⟩,(R u113 Z2515 113),Z4268⟩,⟨⟨Z559,Z6823,Z559,Z559⟩,⟨Z1578,(R Z7711 u64 64),Z1578,Z1578⟩,Z2796,(R Z4872 u120 120)⟩,⟨⟨Z1002,(R (R Z7062 u16 16) u80 80),Z1002,Z1002⟩,(R u43 Z1802 43),(R (R (R Z3313 u112 112) u124 124) u126 126),Z5276⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5577 u87 87) u112 112) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1164,(R (R Z7368 u16 16) u80 80),Z1164,Z1164⟩,(R u43 Z2212 43),Z3761⟩,⟨⟨Z341,(R (R (R (R Z5833 u62 62) u102 102) u120 120) u126 126),Z341,Z341⟩,⟨Z1407,(R Z7566 u64 64),Z1407,Z1407⟩,(R u113 Z2552 113),(R Z4420 u87 87)⟩,⟨⟨(R u110 (R u78 Z716 78) 110),(R (R Z6916 u64 64) u70 70),(R u110 (R u78 Z716 78) 110),(R u110 (R u78 Z716 78) 110)⟩,⟨Z1601,Z7777,Z1601,Z1601⟩,Z2856,(R (R Z4964 u62 62) u126 126)⟩,⟨⟨Z1032,Z7193,Z1032,Z1032⟩,Z1874,Z3378,(R (R (R Z5338 u62 62) u87 87) u126 126)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5697 u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1219,(R (R (R Z7391 u16 16) u64 64) u80 80),Z1219,Z1219⟩,(R u43 Z2245 43),Z3854⟩,⟨⟨Z385,(R (R (R Z5868 u62 62) u112 112) u126 126),Z385,Z385⟩,⟨Z1468,Z7628,Z1468,Z1468⟩,Z2628,(R (R Z4636 u102 102) u120 120)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z6936 u28 28) u70 70),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),(R Z7836 u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,Z2999,(R (R Z5048 u112 112) u124 124)⟩,⟨⟨(R Z1094 u87 87),(R (R Z7295 u16 16) u80 80),(R Z1094 u87 87),(R Z1094 u87 87)⟩,Z1950,Z3488,(R (R (R Z5410 u62 62) u112 112) u126 126)⟩⟩,⟨⟨⟨Z183,(R (R (R Z5745 u62 62) u112 112) u126 126),Z183,Z183⟩,⟨(R Z1305 u90 90),Z7430,(R Z1305 u90 90),(R Z1305 u90 90)⟩,(R u45 (R u43 Z2394 43) 45),Z4004⟩,⟨⟨(R u78 Z486 78),(R (R Z6775 u16 16) u80 80),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R (R Z1518 u77 77) u125 125),Z7674,(R (R Z1518 u77 77) u125 125),(R (R Z1518 u77 77) u125 125)⟩,(R u113 Z2708 113),(R Z4743 u102 102)⟩,⟨⟨Z959,(R (R Z6991 u64 64) u70 70),Z959,Z959⟩,(R Z1677 u80 80),(R (R Z3078 u28 28) u64 64),(R Z5226 u87 87)⟩,⟨⟨Z1110,(R (R (R Z7322 u16 16) u28 28) u80 80),Z1110,Z1110⟩,(R Z2047 u111 111),Z3574,(R (R (R Z5501 u62 62) u112 112) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5555 u87 87) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1147 u70 70),(R (R Z7351 u16 16) u80 80),(R Z1147 u70 70),(R Z1147 u70 70)⟩,Z2069,Z3684⟩,⟨⟨(R Z273 u14 14),(R (R Z5807 u112 112) u120 120),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R Z1385 u28 28),(R Z7487 u64 64),(R Z1385 u28 28),(R Z1385 u28 28)⟩,(R u113 Z2519 113),(R (R Z4362 u62 62) u126 126)⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R Z6847 u28 28) u64 64),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1582,(R Z7733 u28 28),Z1582,Z1582⟩,Z2830,(R (R Z4879 u102 102) u120 120)⟩,⟨⟨Z1017,Z7111,Z1017,Z1017⟩,(R u107 Z1828 107),Z3317,(R (R (R Z5290 u62 62) u102 102) u126 126)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R (R Z5584 u62 62) u87 87) u124 124) u126 126),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1201,(R (R Z7375 u16 16) u80 80),Z1201,Z1201⟩,(R u43 Z2222 43),Z3765⟩,⟨⟨(R Z349 u87 87),(R (R Z5844 u112 112) u124 124),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1412,Z7576,Z1412,Z1412⟩,(R u113 Z2556 113),(R (R Z4506 u62 62) u126 126)⟩,⟨⟨(R Z747 u16 16),(R (R (R Z6920 u16 16) u70 70) u80 80),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1608,(R Z7796 u64 64),Z1608,Z1608⟩,(R u113 Z2928 113),(R Z5009 u124 124)⟩,⟨⟨Z1038,(R Z7237 u64 64),Z1038,Z1038⟩,Z1879,Z3395,(R (R Z5361 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5707 u62 62) u126 126),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1239,Z7399,Z1239,Z1239⟩,(R u43 Z2249 43),Z3861⟩,⟨⟨(R (R Z400 u70 70) u80 80),(R (R (R Z5872 u62 62) u124 124) u126 126),(R (R Z400 u70 70) u80 80),(R (R Z400 u70 70) u80 80)⟩,⟨Z1475,(R Z7643 u28 28),Z1475,Z1475⟩,Z2647,(R (R (R Z4688 u62 62) u106 106) u126 126)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z6945 u64 64) u70 70),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1652,(R Z7845 u64 64),Z1652,Z1652⟩,(R u43 Z3015 43),(R (R Z5056 u62 62) u126 126)⟩,⟨⟨Z1098,(R (R Z7301 u16 16) u80 80),Z1098,Z1098⟩,Z1962,Z3498,(R Z5416 u124 124)⟩⟩,⟨⟨⟨Z187,(R (R Z5759 u62 62) u126 126),Z187,Z187⟩,⟨(R u26 Z1314 26),Z7435,(R u26 Z1314 26),(R u26 Z1314 26)⟩,(R (R (R Z2458 u16 16) u46 46) u64 64),Z4048⟩,⟨⟨(R u43 Z519 43),Z6784,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u26 Z1530 26),(R Z7684 u64 64),(R u26 Z1530 26),(R u26 Z1530 26)⟩,Z2750,Z4772⟩,⟨⟨(R Z983 u87 87),(R Z7003 u70 70),(R Z983 u87 87),(R Z983 u87 87)⟩,(R u113 (R u65 Z1714 65) 113),(R Z3235 u64 64),Z5247⟩,⟨⟨Z1114,(R (R Z7327 u16 16) u80 80),Z1114,Z1114⟩,Z2051,Z3613,(R Z5522 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5563 u87 87) u102 102) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1152,(R (R (R Z7356 u16 16) u28 28) u80 80),Z1152,Z1152⟩,(R (R (R Z2101 u102 102) u112 112) u120 120),Z3716⟩,⟨⟨Z310,(R (R Z5816 u62 62) u126 126),Z310,Z310⟩,⟨Z1391,(R Z7512 u28 28),Z1391,Z1391⟩,(R u49 Z2525 49),(R Z4378 u87 87)⟩,⟨⟨Z607,Z6856,Z607,Z607⟩,⟨Z1586,(R Z7754 u28 28),Z1586,Z1586⟩,(R (R Z2837 u87 87) u120 120),(R (R Z4894 u112 112) u120 120)⟩,⟨⟨Z1021,(R (R Z7175 u16 16) u80 80),Z1021,Z1021⟩,Z1853,Z3339,(R (R (R Z5305 u62 62) u112 112) u126 126)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5661 u62 62) u126 126),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1207,(R (R Z7381 u16 16) u80 80),Z1207,Z1207⟩,(R u107 Z2228 107),Z3799⟩,⟨⟨Z356,(R (R (R Z5854 u106 106) u112 112) u124 124),Z356,Z356⟩,⟨Z1456,(R Z7588 u28 28),Z1456,Z1456⟩,(R u49 Z2579 49),(R (R Z4582 u62 62) u126 126)⟩,⟨⟨(R (R (R Z772 u77 77) u80 80) u111 111),(R (R (R Z6925 u16 16) u70 70) u80 80),(R (R (R Z772 u77 77) u80 80) u111 111),(R (R (R Z772 u77 77) u80 80) u111 111)⟩,⟨Z1617,(R Z7807 u64 64),Z1617,Z1617⟩,Z2949,(R (R Z5027 u62 62) u126 126)⟩,⟨⟨Z1065,(R Z7248 u28 28),Z1065,Z1065⟩,Z1885,Z3433,Z5372⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5720 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1250 u87 87) u120 120),Z7414,(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,(R (R (R Z2294 u106 106) u112 112) u124 124),Z3868⟩,⟨⟨Z429,(R (R Z6732 u16 16) u80 80),Z429,Z429⟩,⟨Z1493,Z7654,Z1493,Z1493⟩,(R (R Z2675 u120 120) u124 124),(R (R (R Z4714 u62 62) u120 120) u126 126)⟩,⟨⟨Z921,(R Z6965 u70 70),Z921,Z921⟩,⟨Z1658,(R Z7851 u64 64),Z1658,Z1658⟩,(R u107 Z3042 107),Z5198⟩,⟨⟨Z1102,(R (R Z7307 u16 16) u80 80),Z1102,Z1102⟩,Z2020,Z3517,(R (R Z5452 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5773,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u26 Z1324 26),(R Z7448 u28 28),(R u26 Z1324 26),(R u26 Z1324 26)⟩,(R u113 Z2507 113),Z4206⟩,⟨⟨(R u107 Z542 107),Z6801,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u78 Z1559 78),(R Z7693 u28 28),(R u78 Z1559 78),(R u78 Z1559 78)⟩,(R (R Z2782 u120 120) u126 126),(R (R Z4811 u62 62) u126 126)⟩,⟨⟨Z989,(R (R Z7026 u64 64) u70 70),Z989,Z989⟩,Z1754,Z3255,Z5258⟩,⟨⟨Z1125,(R (R (R Z7331 u16 16) u64 64) u80 80),Z1125,Z1125⟩,Z2057,Z3618,(R (R Z5529 u87 87) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5569 u87 87) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1160,(R (R (R (R Z7361 u16 16) u28 28) u64 64) u80 80),Z1160,Z1160⟩,Z2175,Z3756⟩,⟨⟨Z330,(R (R (R (R Z5826 u62 62) u102 102) u106 106) u126 126),Z330,Z330⟩,⟨Z1395,Z7544,Z1395,Z1395⟩,(R u49 Z2532 49),(R (R Z4412 u87 87) u124 124)⟩,⟨⟨(R Z616 u80 80),(R Z6877 u64 64),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1590,(R (R Z7768 u28 28) u64 64),Z1590,Z1590⟩,Z2844,(R (R Z4903 u62 62) u126 126)⟩,⟨⟨Z1028,(R (R Z7186 u16 16) u80 80),Z1028,Z1028⟩,Z1863,Z3357,(R Z5328 u87 87)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5678 u62 62) u126 126),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1212,(R (R Z7385 u16 16) u80 80),Z1212,Z1212⟩,(R u107 Z2240 107),Z3817⟩,⟨⟨Z366,(R (R (R Z5862 u62 62) u106 106) u126 126),Z366,Z366⟩,⟨(R (R Z1463 u90 90) u124 124),(R Z7604 u64 64),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,(R u113 Z2605 113),(R Z4608 u120 120)⟩,⟨⟨(R (R Z776 u77 77) u111 111),(R (R (R Z6929 u16 16) u70 70) u80 80),(R (R Z776 u77 77) u111 111),(R (R Z776 u77 77) u111 111)⟩,⟨(R Z1622 u87 87),(R Z7822 u64 64),(R Z1622 u87 87),(R Z1622 u87 87)⟩,(R (R (R (R Z2995 u90 90) u106 106) u124 124) u126 126),(R (R Z5042 u106 106) u112 112)⟩,⟨⟨(R Z1089 u87 87),Z7263,(R Z1089 u87 87),(R Z1089 u87 87)⟩,Z1889,Z3462,(R (R (R Z5406 u62 62) u106 106) u126 126)⟩⟩,⟨⟨⟨Z164,(R (R Z5738 u106 106) u112 112),Z164,Z164⟩,⟨Z1270,(R Z7422 u64 64),Z1270,Z1270⟩,(R u45 Z2311 45),Z3883⟩,⟨⟨(R (R Z455 u77 77) u105 105),(R (R Z6767 u16 16) u80 80),(R (R Z455 u77 77) u105 105),(R (R Z455 u77 77) u105 105)⟩,⟨(R Z1514 u125 125),Z7667,(R Z1514 u125 125),(R Z1514 u125 125)⟩,(R (R Z2679 u120 120) u124 124),(R (R (R Z4724 u62 62) u124 124) u126 126)⟩,⟨⟨Z932,(R Z6973 u70 70),Z932,Z932⟩,Z1666,(R Z3073 u64 64),(R (R Z5220 u62 62) u126 126)⟩,⟨⟨Z1106,(R (R Z7317 u16 16) u80 80),Z1106,Z1106⟩,Z2032,Z3536,(R (R (R Z5486 u62 62) u102 102) u126 126)⟩⟩,⟨⟨⟨(R (R (R Z244 u70 70) u77 77) u101 101),(R (R (R Z5781 u62 62) u112 112) u126 126),(R (R (R Z244 u70 70) u77 77) u101 101),(R (R (R Z244 u70 70) u77 77) u101 101)⟩,⟨(R (R u26 Z1328 26) u28 28),Z7455,(R (R u26 Z1328 26) u28 28),(R (R u26 Z1328 26) u28 28)⟩,(R u113 Z2511 113),(R (R Z4248 u62 62) u126 126)⟩,⟨⟨(R u107 Z551 107),Z6818,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1574,Z7701,Z1574,Z1574⟩,(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R Z4857 u62 62) u126 126)⟩,⟨⟨Z995,(R (R Z7035 u64 64) u70 70),Z995,Z995⟩,(R Z1780 u102 102),(R Z3262 u111 111),(R Z5271 u106 106)⟩,⟨⟨Z1132,(R (R Z7336 u16 16) u80 80),Z1132,Z1132⟩,Z2061,Z3633,(R (R Z5537 u87 87) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z5549 u62 62) u87 87) u126 126),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1144 u70 70),(R (R (R Z7343 u16 16) u28 28) u80 80),(R Z1144 u70 70),(R Z1144 u70 70)⟩,Z2066,Z3653⟩,⟨⟨(R Z269 u14 14),(R (R Z5792 u102 102) u120 120),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R Z1382 u28 28),(R Z7482 u64 64),(R Z1382 u28 28),(R Z1382 u28 28)⟩,(R u113 Z2516 113),Z4280⟩,⟨⟨Z565,Z6824,Z565,Z565⟩,⟨Z1579,(R Z7729 u64 64),Z1579,Z1579⟩,Z2797,(R (R Z4874 u62 62) u126 126)⟩,⟨⟨Z1005,(R (R Z7066 u16 16) u80 80),Z1005,Z1005⟩,Z1807,(R (R (R Z3314 u112 112) u120 120) u126 126),(R Z5279 u106 106)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5578 u87 87) u112 112) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1165,(R (R (R Z7369 u16 16) u64 64) u80 80),Z1165,Z1165⟩,(R u43 Z2213 43),Z3762⟩,⟨⟨Z344,(R (R (R (R Z5835 u62 62) u102 102) u124 124) u126 126),Z344,Z344⟩,⟨Z1408,(R Z7568 u28 28),Z1408,Z1408⟩,(R u113 Z2553 113),Z4470⟩,⟨⟨(R (R u78 (R (R Z718 u70 70) u77 77) 78) u80 80),(R (R (R Z6917 u16 16) u70 70) u80 80),(R (R u78 (R (R Z718 u70 70) u77 77) 78) u80 80),(R (R u78 (R (R Z718 u70 70) u77 77) 78) u80 80)⟩,⟨Z1602,Z7782,Z1602,Z1602⟩,(R Z2864 u64 64),(R Z4970 u87 87)⟩,⟨⟨Z1033,Z7200,Z1033,Z1033⟩,Z1875,Z3388,(R Z5339 u87 87)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z5700 u62 62) u112 112) u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1220,(R (R (R Z7394 u16 16) u64 64) u80 80),Z1220,Z1220⟩,(R u43 Z2246 43),Z3858⟩,⟨⟨Z386,(R (R (R (R Z5869 u62 62) u120 120) u124 124) u126 126),Z386,Z386⟩,⟨Z1471,(R Z7629 u64 64),Z1471,Z1471⟩,Z2633,(R (R (R Z4644 u62 62) u102 102) u126 126)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z6937 u70 70),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z7839 u64 64),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,(R u43 Z3002 43),(R (R (R Z5049 u62 62) u112 112) u126 126)⟩,⟨⟨Z1095,(R (R Z7296 u16 16) u80 80),Z1095,Z1095⟩,Z1955,Z3491,(R Z5411 u112 112)⟩⟩,⟨⟨⟨Z184,(R (R (R Z5748 u62 62) u120 120) u126 126),Z184,Z184⟩,⟨Z1306,Z7432,Z1306,Z1306⟩,(R u45 (R u43 Z2395 43) 45),(R Z4036 u120 120)⟩,⟨⟨(R u78 Z496 78),(R (R (R Z6778 u16 16) u64 64) u80 80),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1519,Z7676,Z1519,Z1519⟩,(R u113 Z2714 113),(R Z4746 u112 112)⟩,⟨⟨Z960,(R (R Z6996 u28 28) u70 70),Z960,Z960⟩,Z1678,(R u45 Z3121 45),(R (R Z5227 u87 87) u102 102)⟩,⟨⟨Z1111,(R (R Z7323 u16 16) u80 80),Z1111,Z1111⟩,(R (R Z2048 u101 101) u111 111),Z3575,(R (R (R Z5504 u62 62) u120 120) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5556 u87 87) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1149,(R (R (R Z7352 u16 16) u64 64) u80 80),Z1149,Z1149⟩,Z2082,Z3707⟩,⟨⟨Z300,(R (R (R Z5809 u62 62) u112 112) u126 126),Z300,Z300⟩,⟨Z1387,(R Z7488 u64 64),Z1387,Z1387⟩,(R u113 Z2521 113),(R (R Z4364 u62 62) u126 126)⟩,⟨⟨Z593,Z6849,Z593,Z593⟩,⟨Z1583,(R Z7737 u28 28),Z1583,Z1583⟩,(R Z2834 u120 120),(R Z4884 u112 112)⟩,⟨⟨Z1018,Z7114,Z1018,Z1018⟩,Z1837,Z3319,(R (R Z5298 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5585 u87 87) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1203,(R (R (R Z7376 u16 16) u64 64) u80 80),Z1203,Z1203⟩,(R u43 Z2223 43),Z3773⟩,⟨⟨(R Z352 u87 87),(R (R (R Z5845 u62 62) u112 112) u126 126),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1444,(R Z7577 u64 64),Z1444,Z1444⟩,(R u113 Z2557 113),(R (R Z4508 u62 62) u126 126)⟩,⟨⟨(R Z748 u16 16),(R (R (R (R Z6922 u16 16) u28 28) u70 70) u80 80),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1610,Z7797,Z1610,Z1610⟩,(R u113 Z2934 113),(R (R Z5010 u62 62) u126 126)⟩,⟨⟨Z1039,Z7239,Z1039,Z1039⟩,Z1880,Z3399,Z5362⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5712 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1241,Z7406,Z1241,Z1241⟩,(R u43 Z2250 43),Z3863⟩,⟨⟨(R (R Z401 u70 70) u80 80),(R (R (R Z6289 u16 16) u64 64) u80 80),(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨Z1477,(R Z7650 u28 28),Z1477,Z1477⟩,Z2648,(R (R Z4700 u112 112) u124 124)⟩,⟨⟨Z883,(R Z6959 u70 70),Z883,Z883⟩,⟨Z1653,(R Z7847 u64 64),Z1653,Z1653⟩,(R u43 Z3018 43),(R Z5194 u87 87)⟩,⟨⟨Z1099,(R (R Z7303 u16 16) u80 80),Z1099,Z1099⟩,Z2006,Z3500,(R (R Z5417 u62 62) u126 126)⟩⟩,⟨⟨⟨Z188,(R (R Z5763 u102 102) u112 112),Z188,Z188⟩,⟨(R u26 Z1315 26),Z7442,(R u26 Z1315 26),(R u26 Z1315 26)⟩,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R Z4114 u62 62) u126 126)⟩,⟨⟨(R u43 Z522 43),Z6788,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1547,(R Z7686 u64 64),Z1547,Z1547⟩,Z2757,Z4775⟩,⟨⟨(R Z984 u87 87),(R Z7005 u70 70),(R Z984 u87 87),(R Z984 u87 87)⟩,(R u113 (R u65 Z1720 65) 113),(R Z3236 u64 64),Z5248⟩,⟨⟨Z1115,(R (R Z7328 u16 16) u80 80),Z1115,Z1115⟩,Z2052,Z3614,(R Z5523 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R (R Z5564 u62 62) u87 87) u102 102) u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1155,(R (R (R Z7357 u16 16) u28 28) u80 80),Z1155,Z1155⟩,(R u45 (R u43 Z2103 43) 45),Z3721⟩,⟨⟨Z320,(R (R Z5818 u102 102) u112 112),Z320,Z320⟩,⟨Z1392,(R Z7522 u28 28),Z1392,Z1392⟩,(R u49 Z2526 49),(R Z4380 u87 87)⟩,⟨⟨(R Z612 u80 80),Z6858,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1587,(R (R Z7762 u28 28) u64 64),Z1587,Z1587⟩,(R (R Z2838 u87 87) u120 120),(R (R (R Z4896 u62 62) u112 112) u126 126)⟩,⟨⟨Z1022,(R (R (R Z7178 u16 16) u28 28) u80 80),Z1022,Z1022⟩,Z1856,Z3351,(R (R (R Z5308 u62 62) u120 120) u126 126)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5662,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1208,(R (R (R Z7382 u16 16) u64 64) u80 80),Z1208,Z1208⟩,(R u107 Z2229 107),Z3800⟩,⟨⟨Z357,(R (R (R (R Z5855 u62 62) u106 106) u112 112) u126 126),Z357,Z357⟩,⟨(R Z1460 u90 90),(R (R Z7596 u28 28) u64 64),(R Z1460 u90 90),(R Z1460 u90 90)⟩,(R u49 Z2588 49),(R (R Z4584 u62 62) u126 126)⟩,⟨⟨(R (R (R Z773 u77 77) u80 80) u111 111),(R (R (R Z6926 u16 16) u70 70) u80 80),(R (R (R Z773 u77 77) u80 80) u111 111),(R (R (R Z773 u77 77) u80 80) u111 111)⟩,⟨(R Z1619 u87 87),Z7813,(R Z1619 u87 87),(R Z1619 u87 87)⟩,(R u26 Z2962 26),(R (R Z5031 u102 102) u112 112)⟩,⟨⟨Z1067,(R Z7253 u28 28),Z1067,Z1067⟩,Z1886,Z3434,(R (R Z5380 u62 62) u126 126)⟩⟩,⟨⟨⟨Z139,(R (R Z5723 u62 62) u126 126),Z139,Z139⟩,⟨(R (R Z1251 u87 87) u120 120),Z7417,(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,(R u45 Z2305 45),Z3875⟩,⟨⟨(R u65 Z434 65),Z6736,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1494,Z7655,Z1494,Z1494⟩,(R (R Z2676 u120 120) u124 124),(R (R (R Z4716 u62 62) u120 120) u126 126)⟩,⟨⟨Z922,(R Z6967 u70 70),Z922,Z922⟩,⟨Z1660,(R Z7852 u64 64),Z1660,Z1660⟩,(R u107 Z3044 107),(R Z5203 u112 112)⟩,⟨⟨Z1103,(R (R Z7308 u16 16) u80 80),Z1103,Z1103⟩,Z2021,Z3519,(R (R Z5462 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R (R Z5777 u62 62) u106 106) u126 126),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u26 Z1325 26),(R Z7449 u28 28),(R u26 Z1325 26),(R u26 Z1325 26)⟩,(R u113 Z2508 113),Z4208⟩,⟨⟨(R u107 Z545 107),(R Z6805 u64 64),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R Z1567 u90 90) u126 126),(R Z7694 u28 28),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,(R (R Z2783 u102 102) u120 120),(R (R (R Z4824 u62 62) u87 87) u126 126)⟩,⟨⟨Z990,(R (R Z7030 u64 64) u70 70),Z990,Z990⟩,Z1755,(R (R Z3258 u111 111) u125 125),(R (R Z5266 u62 62) u126 126)⟩,⟨⟨Z1126,(R (R Z7332 u16 16) u80 80),Z1126,Z1126⟩,Z2058,Z3619,(R (R (R Z5530 u62 62) u87 87) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z5570 u62 62) u87 87) u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1161,(R (R Z7362 u16 16) u80 80),Z1161,Z1161⟩,(R Z2176 u46 46),Z3758⟩,⟨⟨Z331,(R (R (R Z5828 u102 102) u112 112) u120 120),Z331,Z331⟩,⟨Z1401,(R Z7545 u64 64),Z1401,Z1401⟩,(R u113 Z2549 113),(R (R (R Z4414 u62 62) u87 87) u126 126)⟩,⟨⟨(R Z617 u80 80),(R Z6880 u64 64),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1591,Z7772,Z1591,Z1591⟩,Z2847,(R (R Z4935 u62 62) u126 126)⟩,⟨⟨Z1029,(R (R (R Z7187 u16 16) u64 64) u80 80),Z1029,Z1029⟩,Z1864,Z3359,(R Z5329 u87 87)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5685 u62 62) u102 102) u126 126),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1216,(R (R Z7386 u16 16) u80 80),Z1216,Z1216⟩,(R (R u107 (R Z2241 u105 105) 107) u111 111),Z3827⟩,⟨⟨Z369,(R (R (R Z5863 u112 112) u120 120) u124 124),Z369,Z369⟩,⟨(R (R Z1465 u90 90) u124 124),Z7608,(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,(R u113 Z2614 113),(R (R Z4616 u62 62) u126 126)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R (R Z6931 u16 16) u64 64) u70 70) u80 80),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1625,(R Z7826 u64 64),Z1625,Z1625⟩,(R (R (R Z2996 u90 90) u106 106) u124 124),(R (R Z5044 u106 106) u124 124)⟩,⟨⟨(R Z1090 u87 87),(R Z7289 u64 64),(R Z1090 u87 87),(R Z1090 u87 87)⟩,(R u45 Z1892 45),Z3464,(R Z5407 u106 106)⟩⟩,⟨⟨⟨Z165,(R (R Z5740 u106 106) u124 124),Z165,Z165⟩,⟨(R Z1301 u90 90),(R Z7424 u28 28),(R Z1301 u90 90),(R Z1301 u90 90)⟩,(R (R u45 Z2312 45) u46 46),Z3884⟩,⟨⟨Z459,(R (R (R Z6769 u16 16) u28 28) u80 80),Z459,Z459⟩,⟨(R (R Z1515 u77 77) u125 125),Z7668,(R (R Z1515 u77 77) u125 125),(R (R Z1515 u77 77) u125 125)⟩,(R (R Z2680 u120 120) u124 124),(R (R Z4730 u62 62) u126 126)⟩,⟨⟨(R Z933 u90 90),(R Z6976 u70 70),(R Z933 u90 90),(R Z933 u90 90)⟩,Z1669,(R (R Z3074 u28 28) u64 64),(R Z5223 u87 87)⟩,⟨⟨Z1107,(R (R (R Z7319 u16 16) u64 64) u80 80),Z1107,Z1107⟩,(R (R Z2043 u101 101) u111 111),Z3564,(R (R Z5492 u62 62) u126 126)⟩⟩,⟨⟨⟨Z251,(R (R (R Z5784 u62 62) u120 120) u126 126),Z251,Z251⟩,⟨(R (R u26 Z1333 26) u28 28),Z7456,(R (R u26 Z1333 26) u28 28),(R (R u26 Z1333 26) u28 28)⟩,(R u113 Z2512 113),Z4252⟩,⟨⟨(R u107 Z556 107),(R Z6819 u28 28),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1575,Z7703,Z1575,Z1575⟩,Z2787,(R (R Z4866 u62 62) u126 126)⟩,⟨⟨Z996,(R (R Z7036 u64 64) u70 70),Z996,Z996⟩,(R (R Z1782 u102 102) u106 106),(R (R Z3263 u111 111) u125 125),(R Z5272 u112 112)⟩,⟨⟨Z1134,(R (R Z7337 u16 16) u80 80),Z1134,Z1134⟩,Z2062,Z3635,(R (R Z5539 u87 87) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5552 u87 87),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1145 u70 70),(R (R Z7344 u16 16) u80 80),(R Z1145 u70 70),(R Z1145 u70 70)⟩,Z2067,Z3654⟩,⟨⟨(R Z271 u14 14),(R (R Z5802 u106 106) u112 112),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R Z1383 u28 28),Z7484,(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R u113 Z2517 113),(R Z4300 u120 120)⟩,⟨⟨(R Z587 u16 16),Z6827,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1580,(R Z7731 u64 64),Z1580,Z1580⟩,Z2807,(R Z4876 u102 102)⟩,⟨⟨Z1008,(R (R (R Z7067 u16 16) u64 64) u80 80),Z1008,Z1008⟩,(R u107 Z1815 107),(R (R (R Z3315 u112 112) u120 120) u124 124),(R (R Z5283 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R (R Z5579 u62 62) u87 87) u112 112) u126 126),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1169,(R (R Z7370 u16 16) u80 80),Z1169,Z1169⟩,(R u43 Z2214 43),Z3763⟩,⟨⟨(R Z347 u87 87),(R (R (R Z5837 u62 62) u102 102) u126 126),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1409,Z7569,Z1409,Z1409⟩,(R u113 Z2554 113),Z4480⟩,⟨⟨Z724,(R (R (R Z6918 u16 16) u70 70) u80 80),Z724,Z724⟩,⟨Z1604,(R Z7786 u64 64),Z1604,Z1604⟩,(R Z2865 u64 64),(R (R (R Z4977 u62 62) u87 87) u126 126)⟩,⟨⟨Z1035,(R Z7201 u64 64),Z1035,Z1035⟩,Z1876,Z3392,Z5352⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z5703 u62 62) u120 120) u126 126),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1221,(R (R (R Z7396 u16 16) u64 64) u80 80),Z1221,Z1221⟩,(R u43 Z2247 43),Z3859⟩,⟨⟨Z389,(R (R Z5870 u120 120) u124 124),Z389,Z389⟩,⟨Z1472,(R Z7633 u28 28),Z1472,Z1472⟩,Z2645,(R (R Z4666 u62 62) u126 126)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z6940 u70 70),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R Z7841 u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,(R u43 Z3005 43),(R (R (R Z5052 u62 62) u120 120) u126 126)⟩,⟨⟨Z1096,(R (R (R Z7297 u16 16) u28 28) u80 80),Z1096,Z1096⟩,Z1956,Z3495,(R (R (R Z5413 u62 62) u120 120) u126 126)⟩⟩,⟨⟨⟨Z185,(R (R (R Z5750 u62 62) u124 124) u126 126),Z185,Z185⟩,⟨(R u26 Z1312 26),(R Z7433 u64 64),(R u26 Z1312 26),(R u26 Z1312 26)⟩,(R (R Z2456 u46 46) u64 64),(R (R Z4042 u62 62) u126 126)⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z6779,(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨(R u26 Z1520 26),(R Z7681 u64 64),(R u26 Z1520 26),(R u26 Z1520 26)⟩,(R u113 Z2720 113),(R Z4747 u120 120)⟩,⟨⟨Z970,(R (R Z6997 u28 28) u70 70),Z970,Z970⟩,(R u49 (R u1 Z1688 1) 49),Z3211,(R (R (R Z5233 u62 62) u87 87) u126 126)⟩,⟨⟨Z1112,(R (R Z7325 u16 16) u80 80),Z1112,Z1112⟩,Z2049,Z3578,(R (R (R Z5506 u62 62) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5557 u62 62) u87 87) u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1150,(R (R (R Z7353 u16 16) u28 28) u80 80),Z1150,Z1150⟩,(R (R (R Z2096 u102 102) u112 112) u120 120),Z3708⟩,⟨⟨Z308,(R (R (R Z5812 u62 62) u120 120) u126 126),Z308,Z308⟩,⟨Z1388,Z7507,Z1388,Z1388⟩,Z2522,(R Z4374 u87 87)⟩,⟨⟨Z594,Z6850,Z594,Z594⟩,⟨Z1584,(R Z7739 u28 28),Z1584,Z1584⟩,(R (R Z2835 u87 87) u120 120),(R Z4885 u120 120)⟩,⟨⟨Z1019,(R (R Z7136 u28 28) u64 64),Z1019,Z1019⟩,Z1849,Z3322,(R (R (R Z5301 u62 62) u106 106) u126 126)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5586 u62 62) u87 87) u126 126),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1205,(R (R Z7377 u16 16) u80 80),Z1205,Z1205⟩,(R u43 Z2224 43),Z3793⟩,⟨⟨Z353,(R (R (R Z5848 u62 62) u120 120) u126 126),Z353,Z353⟩,⟨Z1445,Z7583,Z1445,Z1445⟩,(R u113 Z2558 113),(R (R Z4546 u62 62) u126 126)⟩,⟨⟨(R Z749 u16 16),(R (R (R Z6923 u16 16) u70 70) u80 80),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1611,Z7798,Z1611,Z1611⟩,(R (R Z2942 u105 105) u125 125),(R (R Z5019 u62 62) u126 126)⟩,⟨⟨Z1041,Z7246,Z1041,Z1041⟩,Z1881,Z3401,(R Z5368 u112 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5715 u62 62) u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1244,(R Z7410 u64 64),Z1244,Z1244⟩,(R u43 Z2252 43),Z3864⟩,⟨⟨(R (R Z403 u70 70) u80 80),(R (R (R Z6715 u16 16) u70 70) u80 80),(R (R Z403 u70 70) u80 80),(R (R Z403 u70 70) u80 80)⟩,⟨Z1487,(R (R Z7651 u28 28) u64 64),Z1487,Z1487⟩,Z2651,(R (R (R Z4702 u62 62) u112 112) u126 126)⟩,⟨⟨(R u26 Z894 26),(R (R Z6961 u28 28) u70 70),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1655,(R Z7848 u64 64),Z1655,Z1655⟩,(R u107 Z3037 107),Z5196⟩,⟨⟨Z1100,(R (R Z7305 u16 16) u80 80),Z1100,Z1100⟩,Z2017,Z3501,(R (R Z5426 u87 87) u112 112)⟩⟩,⟨⟨⟨Z191,(R (R (R Z5766 u62 62) u102 102) u126 126),Z191,Z191⟩,⟨(R u26 Z1316 26),(R Z7443 u64 64),(R u26 Z1316 26),(R u26 Z1316 26)⟩,(R u49 Z2505 49),(R (R Z4116 u62 62) u126 126)⟩,⟨⟨(R u43 Z530 43),(R Z6792 u64 64),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u78 Z1548 78),(R Z7687 u64 64),(R u78 Z1548 78),(R u78 Z1548 78)⟩,(R Z2759 u62 62),(R (R Z4782 u62 62) u126 126)⟩,⟨⟨(R Z985 u87 87),(R (R Z7008 u64 64) u70 70),(R Z985 u87 87),(R Z985 u87 87)⟩,Z1731,Z3244,(R (R Z5256 u62 62) u126 126)⟩,⟨⟨Z1122,(R (R Z7329 u16 16) u80 80),Z1122,Z1122⟩,Z2053,Z3616,(R Z5525 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5567 u87 87) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1158,(R (R (R Z7358 u16 16) u28 28) u80 80),Z1158,Z1158⟩,(R u45 (R u43 Z2114 43) 45),Z3733⟩,⟨⟨Z323,(R (R Z5819 u102 102) u120 120),Z323,Z323⟩,⟨Z1393,(R (R Z7530 u28 28) u64 64),Z1393,Z1393⟩,(R u49 Z2528 49),(R (R Z4408 u87 87) u120 120)⟩,⟨⟨(R Z613 u80 80),(R Z6868 u64 64),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1588,(R Z7764 u28 28),Z1588,Z1588⟩,(R Z2839 u87 87),(R (R (R Z4899 u62 62) u120 120) u126 126)⟩,⟨⟨Z1026,(R (R Z7180 u16 16) u80 80),Z1026,Z1026⟩,Z1858,Z3352,(R (R (R Z5310 u62 62) u124 124) u126 126)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5670 u62 62) u126 126),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1209,(R (R Z7383 u16 16) u80 80),Z1209,Z1209⟩,(R u107 Z2230 107),Z3810⟩,⟨⟨Z359,(R (R (R (R Z5858 u62 62) u106 106) u120 120) u126 126),Z359,Z359⟩,⟨(R (R Z1461 u90 90) u124 124),Z7599,(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,(R u113 Z2602 113),(R Z4592 u102 102)⟩,⟨⟨(R (R (R Z774 u77 77) u80 80) u111 111),(R (R (R Z6927 u16 16) u70 70) u80 80),(R (R (R Z774 u77 77) u80 80) u111 111),(R (R (R Z774 u77 77) u80 80) u111 111)⟩,⟨(R Z1620 u87 87),(R Z7816 u64 64),(R Z1620 u87 87),(R Z1620 u87 87)⟩,(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R Z5032 u102 102) u120 120)⟩,⟨⟨Z1076,(R Z7255 u28 28),Z1076,Z1076⟩,Z1887,Z3439,(R (R (R Z5395 u62 62) u102 102) u126 126)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5730 u62 62) u102 102) u126 126),Z141,Z141⟩,⟨(R (R Z1252 u87 87) u120 120),Z7419,(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,(R u45 Z2309 45),Z3880⟩,⟨⟨(R u65 Z440 65),Z6752,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1497,Z7656,Z1497,Z1497⟩,(R Z2677 u120 120),(R Z4720 u120 120)⟩,⟨⟨(R Z930 u90 90),(R (R Z6970 u64 64) u70 70),(R Z930 u90 90),(R Z930 u90 90)⟩,Z1662,(R u107 Z3045 107),(R (R Z5206 u62 62) u126 126)⟩,⟨⟨Z1104,(R (R (R Z7310 u16 16) u28 28) u80 80),Z1104,Z1104⟩,Z2028,Z3524,(R (R Z5471 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z5778 u106 106),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u26 Z1326 26),(R Z7451 u28 28),(R u26 Z1326 26),(R u26 Z1326 26)⟩,(R u113 Z2509 113),(R Z4240 u120 120)⟩,⟨⟨(R u107 Z547 107),Z6811,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1572,(R Z7695 u28 28),Z1572,Z1572⟩,(R (R (R Z2784 u102 102) u120 120) u126 126),(R Z4844 u112 112)⟩,⟨⟨Z992,(R Z7032 u70 70),Z992,Z992⟩,Z1773,(R (R Z3260 u111 111) u125 125),Z5267⟩,⟨⟨Z1128,(R (R (R Z7333 u16 16) u28 28) u80 80),Z1128,Z1128⟩,Z2059,Z3620,(R Z5531 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z5572 u87 87) u106 106) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1162,(R (R Z7364 u16 16) u80 80),Z1162,Z1162⟩,(R Z2177 u46 46),Z3759⟩,⟨⟨Z333,(R (R (R Z5829 u102 102) u112 112) u124 124),Z333,Z333⟩,⟨Z1403,(R Z7560 u64 64),Z1403,Z1403⟩,(R u113 Z2550 113),(R (R (R Z4416 u62 62) u87 87) u126 126)⟩,⟨⟨(R u45 Z633 45),(R Z6883 u64 64),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1592,(R Z7775 u64 64),Z1592,Z1592⟩,Z2852,(R (R Z4950 u62 62) u126 126)⟩,⟨⟨Z1030,Z7191,Z1030,Z1030⟩,Z1866,Z3372,(R (R Z5335 u87 87) u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5693 u106 106) u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1217,(R (R (R Z7387 u16 16) u64 64) u80 80),Z1217,Z1217⟩,(R u43 Z2243 43),Z3829⟩,⟨⟨(R Z377 u16 16),(R (R (R (R Z5864 u62 62) u112 112) u120 120) u126 126),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1466,Z7612,Z1466,Z1466⟩,(R u113 Z2616 113),(R Z4624 u102 102)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z6933 u70 70),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1627,(R Z7829 u64 64),Z1627,Z1627⟩,(R (R (R Z2997 u90 90) u106 106) u126 126),(R (R (R Z5045 u62 62) u106 106) u126 126)⟩,⟨⟨(R Z1091 u87 87),(R Z7292 u64 64),(R Z1091 u87 87),(R Z1091 u87 87)⟩,(R u45 Z1905 45),Z3465,(R (R Z5408 u112 112) u120 120)⟩⟩,⟨⟨⟨Z176,(R (R (R Z5741 u62 62) u106 106) u126 126),Z176,Z176⟩,⟨(R Z1302 u90 90),Z7425,(R Z1302 u90 90),(R Z1302 u90 90)⟩,(R u45 (R u43 Z2383 43) 45),Z3885⟩,⟨⟨Z463,(R (R Z6771 u16 16) u80 80),Z463,Z463⟩,⟨(R (R Z1516 u77 77) u125 125),(R Z7672 u64 64),(R (R Z1516 u77 77) u125 125),(R (R Z1516 u77 77) u125 125)⟩,(R u49 Z2688 49),(R (R Z4732 u62 62) u126 126)⟩,⟨⟨(R Z934 u90 90),(R Z6978 u70 70),(R Z934 u90 90),(R Z934 u90 90)⟩,(R Z1672 u80 80),(R (R Z3075 u28 28) u64 64),(R Z5224 u87 87)⟩,⟨⟨Z1108,(R (R Z7320 u16 16) u80 80),Z1108,Z1108⟩,(R (R Z2044 u101 101) u111 111),Z3570,(R (R (R Z5497 u62 62) u106 106) u126 126)⟩⟩,⟨⟨⟨Z260,(R (R (R Z5786 u62 62) u124 124) u126 126),Z260,Z260⟩,⟨Z1360,Z7457,Z1360,Z1360⟩,(R u113 Z2513 113),(R Z4258 u87 87)⟩,⟨⟨(R u107 Z557 107),Z6820,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1576,(R Z7704 u64 64),Z1576,Z1576⟩,Z2791,(R Z4868 u102 102)⟩,⟨⟨Z999,(R (R Z7056 u16 16) u80 80),Z999,Z999⟩,Z1784,(R (R (R (R Z3311 u112 112) u120 120) u124 124) u126 126),(R Z5274 u124 124)⟩,⟨⟨Z1136,(R (R Z7339 u16 16) u80 80),Z1136,Z1136⟩,Z2063,Z3639,(R (R (R Z5540 u62 62) u87 87) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5554 u87 87) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1146 u70 70),(R (R Z7347 u16 16) u80 80),(R Z1146 u70 70),(R Z1146 u70 70)⟩,Z2068,Z3680⟩,⟨⟨(R Z272 u14 14),(R (R (R Z5805 u62 62) u106 106) u126 126),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R Z1384 u28 28),(R Z7485 u64 64),(R Z1384 u28 28),(R Z1384 u28 28)⟩,(R u113 Z2518 113),(R (R Z4308 u62 62) u126 126)⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z6828 u64 64),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1581,(R Z7732 u64 64),Z1581,Z1581⟩,Z2827,(R (R Z4878 u102 102) u112 112)⟩,⟨⟨Z1016,Z7109,Z1016,Z1016⟩,(R u107 Z1819 107),(R (R (R (R Z3316 u112 112) u120 120) u124 124) u126 126),(R (R Z5288 u102 102) u120 120)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R (R Z5582 u62 62) u87 87) u120 120) u126 126),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1173,(R (R Z7371 u16 16) u80 80),Z1173,Z1173⟩,(R u43 Z2221 43),Z3764⟩,⟨⟨Z348,(R (R Z5843 u112 112) u120 120),Z348,Z348⟩,⟨Z1411,Z7574,Z1411,Z1411⟩,(R u113 Z2555 113),(R Z4492 u106 106)⟩,⟨⟨(R Z746 u16 16),(R (R (R Z6919 u16 16) u70 70) u80 80),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1605,(R Z7793 u64 64),Z1605,Z1605⟩,(R Z2866 u64 64),(R (R Z5000 u62 62) u126 126)⟩,⟨⟨Z1036,(R Z7226 u64 64),Z1036,Z1036⟩,Z1877,Z3394,(R Z5358 u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z5705 u62 62) u124 124) u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1238,(R (R (R Z7397 u16 16) u64 64) u80 80),Z1238,Z1238⟩,(R u43 Z2248 43),Z3860⟩,⟨⟨Z398,(R (R (R Z5871 u62 62) u120 120) u126 126),Z398,Z398⟩,⟨Z1473,(R Z7642 u64 64),Z1473,Z1473⟩,Z2646,(R (R Z4668 u62 62) u126 126)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z6942 u70 70),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),(R Z7842 u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,(R u43 Z3009 43),(R (R (R Z5054 u62 62) u124 124) u126 126)⟩,⟨⟨Z1097,(R (R Z7298 u16 16) u80 80),Z1097,Z1097⟩,Z1959,Z3496,(R (R (R Z5415 u62 62) u124 124) u126 126)⟩⟩,⟨⟨⟨Z186,(R (R Z5752 u62 62) u126 126),Z186,Z186⟩,⟨(R u26 Z1313 26),(R Z7434 u28 28),(R u26 Z1313 26),(R u26 Z1313 26)⟩,(R (R Z2457 u16 16) u46 46),(R (R Z4044 u62 62) u126 126)⟩,⟨⟨Z512,Z6781,Z512,Z512⟩,⟨(R u26 Z1524 26),Z7683,(R u26 Z1524 26),(R u26 Z1524 26)⟩,Z2734,(R (R Z4749 u62 62) u126 126)⟩,⟨⟨Z982,(R (R (R Z7000 u28 28) u64 64) u70 70),Z982,Z982⟩,(R u49 (R u1 Z1694 1) 49),(R Z3234 u64 64),(R Z5234 u87 87)⟩,⟨⟨Z1113,(R (R Z7326 u16 16) u80 80),Z1113,Z1113⟩,Z2050,Z3589,(R (R Z5508 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5561 u87 87) u102 102) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1151,(R (R (R Z7354 u16 16) u28 28) u80 80),Z1151,Z1151⟩,(R (R (R Z2099 u102 102) u112 112) u120 120),Z3715⟩,⟨⟨Z309,(R (R (R Z5814 u62 62) u124 124) u126 126),Z309,Z309⟩,⟨Z1390,(R Z7511 u64 64),Z1390,Z1390⟩,(R u49 Z2523 49),(R Z4376 u87 87)⟩,⟨⟨Z605,Z6851,Z605,Z605⟩,⟨Z1585,(R (R Z7753 u28 28) u64 64),Z1585,Z1585⟩,(R (R Z2836 u87 87) u120 120),(R (R (R Z4892 u62 62) u106 106) u126 126)⟩,⟨⟨Z1020,(R Z7172 u64 64),Z1020,Z1020⟩,Z1850,Z3328,(R (R Z5304 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5653,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1206,(R (R Z7379 u16 16) u80 80),Z1206,Z1206⟩,(R u43 Z2225 43),Z3794⟩,⟨⟨Z354,(R (R Z5852 u62 62) u126 126),Z354,Z354⟩,⟨Z1447,Z7584,Z1447,Z1447⟩,(R u49 Z2576 49),(R (R Z4548 u62 62) u126 126)⟩,⟨⟨Z750,(R (R (R Z6924 u16 16) u70 70) u80 80),Z750,Z750⟩,⟨Z1614,Z7803,Z1614,Z1614⟩,Z2946,(R Z5026 u124 124)⟩,⟨⟨Z1045,(R Z7247 u64 64),Z1045,Z1045⟩,Z1882,Z3432,(R (R Z5371 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5716,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1249 u87 87) u120 120),Z7411,(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,(R u107 Z2277 107),Z3866⟩,⟨⟨(R (R Z405 u70 70) u80 80),(R (R Z6730 u64 64) u70 70),(R (R Z405 u70 70) u80 80),(R (R Z405 u70 70) u80 80)⟩,⟨Z1488,Z7653,Z1488,Z1488⟩,Z2652,(R (R (R Z4704 u62 62) u112 112) u126 126)⟩,⟨⟨Z906,(R Z6962 u70 70),Z906,Z906⟩,⟨Z1656,(R Z7850 u64 64),Z1656,Z1656⟩,(R u107 Z3041 107),Z5197⟩,⟨⟨Z1101,(R (R (R Z7306 u16 16) u64 64) u80 80),Z1101,Z1101⟩,Z2018,Z3506,(R (R (R Z5429 u62 62) u87 87) u126 126)⟩⟩,⟨⟨⟨Z194,(R (R Z5772 u62 62) u126 126),Z194,Z194⟩,⟨(R u26 Z1317 26),(R Z7444 u28 28),(R u26 Z1317 26),(R u26 Z1317 26)⟩,(R u113 Z2506 113),(R Z4200 u87 87)⟩,⟨⟨(R u43 Z531 43),Z6794,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u78 Z1553 78),(R Z7688 u28 28),(R u78 Z1553 78),(R u78 Z1553 78)⟩,(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R Z4797 u62 62) u126 126)⟩,⟨⟨(R Z988 u87 87),(R (R Z7021 u64 64) u70 70),(R Z988 u87 87),(R Z988 u87 87)⟩,Z1742,Z3246,Z5257⟩,⟨⟨Z1123,(R (R Z7330 u16 16) u80 80),Z1123,Z1123⟩,Z2054,Z3617,(R (R Z5527 u87 87) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5568 u87 87) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1159,(R (R (R Z7360 u16 16) u28 28) u80 80),Z1159,Z1159⟩,(R u45 (R u43 Z2115 43) 45),Z3735⟩,⟨⟨Z328,(R (R (R Z5823 u102 102) u106 106) u112 112),Z328,Z328⟩,⟨Z1394,(R Z7538 u64 64),Z1394,Z1394⟩,(R u49 Z2529 49),(R (R Z4410 u87 87) u124 124)⟩,⟨⟨(R Z614 u80 80),(R Z6873 u64 64),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1589,(R (R Z7765 u28 28) u64 64),Z1589,Z1589⟩,Z2841,(R (R (R Z4901 u62 62) u124 124) u126 126)⟩,⟨⟨Z1027,(R (R Z7182 u16 16) u80 80),Z1027,Z1027⟩,Z1862,Z3353,(R (R Z5312 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5671,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1210,(R (R Z7384 u16 16) u80 80),Z1210,Z1210⟩,(R u107 Z2239 107),Z3816⟩,⟨⟨Z365,(R (R (R (R Z5860 u62 62) u106 106) u124 124) u126 126),Z365,Z365⟩,⟨(R (R Z1462 u90 90) u124 124),Z7601,(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,(R u113 Z2603 113),Z4596⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R (R (R Z6928 u16 16) u70 70) u80 80),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1621,(R Z7817 u64 64),Z1621,Z1621⟩,(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z5034 u62 62) u102 102) u126 126)⟩,⟨⟨Z1077,(R (R Z7256 u28 28) u64 64),Z1077,Z1077⟩,Z1888,Z3460,(R (R Z5403 u106 106) u112 112)⟩⟩,⟨⟨⟨Z158,(R (R Z5736 u62 62) u126 126),Z158,Z158⟩,⟨(R u26 Z1255 26),Z7421,(R u26 Z1255 26),(R u26 Z1255 26)⟩,(R u45 Z2310 45),Z3881⟩,⟨⟨(R u65 Z446 65),(R (R Z6766 u16 16) u80 80),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1503,(R Z7666 u64 64),Z1503,Z1503⟩,(R Z2678 u124 124),(R (R (R Z4722 u62 62) u124 124) u126 126)⟩,⟨⟨(R Z931 u90 90),(R (R Z6972 u28 28) u70 70),(R Z931 u90 90),(R Z931 u90 90)⟩,Z1664,(R Z3047 u124 124),Z5207⟩,⟨⟨Z1105,(R (R Z7314 u16 16) u80 80),Z1105,Z1105⟩,Z2029,Z3525,(R (R Z5479 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5780 u112 112) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1327 26),(R (R Z7452 u28 28) u64 64),(R u26 Z1327 26),(R u26 Z1327 26)⟩,(R u113 Z2510 113),(R (R Z4246 u62 62) u126 126)⟩,⟨⟨(R u107 Z548 107),Z6812,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1573,(R (R Z7696 u28 28) u64 64),Z1573,Z1573⟩,(R (R Z2785 u102 102) u126 126),(R (R Z4847 u62 62) u126 126)⟩,⟨⟨Z993,(R (R Z7033 u64 64) u70 70),Z993,Z993⟩,(R (R Z1779 u102 102) u106 106),(R (R Z3261 u111 111) u125 125),Z5270⟩,⟨⟨Z1130,(R (R Z7334 u16 16) u80 80),Z1130,Z1130⟩,Z2060,Z3632,(R Z5532 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R (R Z5575 u62 62) u87 87) u106 106) u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1163,(R (R Z7366 u16 16) u80 80),Z1163,Z1163⟩,(R Z2178 u46 46),Z3760⟩,⟨⟨Z335,(R (R (R (R Z5830 u62 62) u102 102) u112 112) u126 126),Z335,Z335⟩,⟨Z1404,(R Z7563 u64 64),Z1404,Z1404⟩,(R u113 Z2551 113),(R Z4418 u87 87)⟩,⟨⟨(R u45 Z634 45),(R (R (R Z6885 u16 16) u70 70) u80 80),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1599,Z7776,Z1599,Z1599⟩,Z2853,Z4951⟩,⟨⟨Z1031,(R Z7192 u28 28),Z1031,Z1031⟩,Z1870,Z3375,(R (R Z5337 u87 87) u124 124)⟩⟩,⟨⟨⟨(R Z87 u70 70),(R (R (R Z5696 u62 62) u106 106) u126 126),(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1218,(R (R Z7388 u16 16) u80 80),Z1218,Z1218⟩,(R u43 Z2244 43),Z3830⟩,⟨⟨(R Z378 u16 16),(R (R (R (R Z5866 u62 62) u112 112) u124 124) u126 126),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1467,(R Z7622 u64 64),Z1467,Z1467⟩,(R u113 Z2617 113),(R (R Z4632 u102 102) u112 112)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z6934 u70 70),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1647 u28 28) u64 64),(R Z7831 u64 64),(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,(R (R (R (R Z2998 u90 90) u106 106) u124 124) u126 126),(R (R Z5047 u112 112) u120 120)⟩,⟨⟨Z1093,(R (R Z7294 u16 16) u80 80),Z1093,Z1093⟩,Z1949,Z3467,(R (R Z5409 u112 112) u124 124)⟩⟩,⟨⟨⟨Z178,(R (R Z5744 u112 112) u124 124),Z178,Z178⟩,⟨(R Z1304 u90 90),Z7429,(R Z1304 u90 90),(R Z1304 u90 90)⟩,(R u45 (R u43 Z2393 43) 45),Z3984⟩,⟨⟨(R u26 Z475 26),(R (R Z6773 u16 16) u80 80),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R (R Z1517 u77 77) u125 125),Z7673,(R (R Z1517 u77 77) u125 125),(R (R Z1517 u77 77) u125 125)⟩,(R u49 Z2694 49),Z4742⟩,⟨⟨Z941,(R (R Z6981 u64 64) u70 70),Z941,Z941⟩,(R Z1674 u80 80),(R (R Z3077 u28 28) u64 64),(R Z5225 u87 87)⟩,⟨⟨Z1109,(R (R Z7321 u16 16) u80 80),Z1109,Z1109⟩,(R (R Z2046 u101 101) u111 111),Z3572,(R (R Z5499 u112 112) u120 120)⟩⟩,⟨⟨⟨Z263,(R (R Z5788 u62 62) u126 126),Z263,Z263⟩,⟨Z1371,Z7459,Z1371,Z1371⟩,(R u113 Z2514 113),(R Z4260 u87 87)⟩,⟨⟨(R u107 Z558 107),Z6822,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1577,Z7708,Z1577,Z1577⟩,Z2795,(R Z4871 u112 112)⟩,⟨⟨Z1001,(R (R Z7060 u16 16) u80 80),Z1001,Z1001⟩,(R u43 Z1789 43),(R (R (R Z3312 u120 120) u124 124) u126 126),(R (R Z5275 u62 62) u126 126)⟩,⟨⟨Z1139,(R (R Z7340 u16 16) u80 80),Z1139,Z1139⟩,Z2064,Z3641,(R Z5541 u87 87)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16436 ok16436)
