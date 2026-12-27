import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s29819 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10939760704) (lf 57349) (lf 57349)) (node (lf 1071961176328683662) (lf 1008908577555349562) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 2023647) (lf 8560090965708674318344) (lf 2023647) (lf 2023647)) (node (lf 2007273) (lf 8781397866791225835556) (lf 2007273) (lf 2007273))) (node (node (lf 909820593553129611) (lf 918821190502891550) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 69823350956087) (lf 8855365006862502707272) (lf 69823350956087) (lf 69823350956087)) (node (lf 876645) (lf 103365099159564) (lf 876645) (lf 876645)) (node (lf 3227941) (lf 846773498377797674) (lf 3227941) (lf 3227941))) (node (node (lf 10671579283) (lf 116553870131240) (lf 10671579283) (lf 10671579283)) (node (lf 128106595147913) (lf 14966816780) (lf 128106595147913) (lf 128106595147913)) (node (lf 16175145189) (lf 1071944681774759950) (lf 16175145189) (lf 16175145189)) (node (lf 3514795) (lf 936856487249707076) (lf 3514795) (lf 3514795))) (node (node (lf 57727649128457) (lf 918828890305691692) (lf 57727649128457) (lf 57727649128457)) (node (lf 5436465229) (lf 140753864745076) (lf 5436465229) (lf 5436465229)) (node (lf 62129856913457) (lf 1153035863748902932) (lf 62129856913457) (lf 62129856913457)) (lf 94568939094056))) (node (node (node (lf 1597587) (lf 1008919579315667022) (lf 1597587) (lf 1597587)) (node (lf 133603213598867) (lf 8265069188806141919290) (lf 133603213598867) (lf 133603213598867)) (node (lf 1827037) (lf 8781587002582412951560) (lf 1827037) (lf 1827037)) (node (lf 1711436586065690716) (lf 1153018272636338212) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 5435940877) (lf 927828389891932190) (lf 5435940877) (lf 5435940877)) (node (lf 21475369008) (lf 9371873843126332932172) (lf 21475369008) (lf 21475369008)) (node (lf 1990819) (lf 1044928579017981964) (lf 1990819) (lf 1990819)) (node (lf 3522869) (lf 1153051258388316202) (lf 3522869) (lf 3522869))) (node (node (lf 120958896783508) (lf 139646432968744) (lf 120958896783508) (lf 120958896783508)) (node (lf 15772278987) (lf 17181696160) (lf 15772278987) (lf 15772278987)) (node (lf 16846250155) (lf 1062952875682791438) (lf 16846250155) (lf 16846250155)) (node (lf 3211631) (lf 140753461805166) (lf 3211631) (lf 3211631))) (node (node (lf 24741897609229) (lf 1144008871808827436) (lf 24741897609229) (lf 24741897609229)) (node (lf 7584096337) (lf 6493893499862860808200) (lf 7584096337) (lf 7584096337)) (node (lf 141303419363505) (lf 936839992696242214) (lf 141303419363505) (lf 141303419363505)) (lf 954870334929666092))) (node (node (node (lf 13221666949) (lf 1144037463741677664) (lf 13221666949) (lf 13221666949)) (node (lf 11437512784544503578662) (lf 954873077803057216) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510321749) (lf 936826793187459084) (lf 6510321749) (lf 6510321749)) (node (lf 9445881521099733975230) (lf 8560226089090658467876) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 5704425491) (lf 918821193724297246) (lf 5704425491) (lf 5704425491)) (node (lf 125907571875973) (lf 9371954909019137376334) (lf 125907571875973) (lf 125907571875973)) (node (lf 16443613413) (lf 104466221613068) (lf 16443613413) (lf 16443613413)) (node (lf 3178821) (lf 1153025970023153712) (lf 3178821) (lf 3178821))) (node (node (lf 15100813471) (lf 94562295398444) (lf 15100813471) (lf 15100813471)) (node (lf 121510062301381) (lf 950356289807319082) (lf 121510062301381) (lf 121510062301381)) (node (lf 130307497500845) (lf 7231862348601457147924) (lf 130307497500845) (lf 130307497500845)) (node (lf 3441021) (lf 9003056057440805912656) (lf 3441021) (lf 3441021))) (node (node (lf 130304812916909) (lf 8322023478) (lf 130304812916909) (lf 130304812916909)) (node (lf 696403) (lf 936836692550746120) (lf 696403) (lf 696403)) (node (lf 9445818464106941382832) (lf 103366039699506) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 131954482479158))) (node (node (node (lf 1122313) (lf 86869740421150) (lf 1122313) (lf 1122313)) (node (lf 138001394393259) (lf 1008922871206674496) (lf 138001394393259) (lf 138001394393259)) (node (lf 1843423) (lf 90170691190796) (lf 1843423) (lf 1843423)) (node (lf 3178765) (lf 9002803832771928522790) (lf 3178765) (lf 3178765))) (node (node (lf 10134659209) (lf 1144001175227432990) (lf 10134659209) (lf 10134659209)) (node (lf 15503777927) (lf 950352988990685192) (lf 15503777927) (lf 15503777927)) (node (lf 16040911047) (lf 1044949469739221004) (lf 16040911047) (lf 16040911047)) (node (lf 3375445) (lf 1153052358302613552) (lf 3375445) (lf 3375445))) (node (node (lf 1026915284114751620) (lf 918828887084367916) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 100949364644899552838074382) (lf 140751649767472) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175194343) (lf 8707655917696434176020) (lf 16175194343) (lf 16175194343)) (lf 878304192522305566)) (node (node (lf 16040583345) (lf 113258019799094) (lf 16040583345) (lf 16040583345)) (node (lf 9003002017000365523092) (lf 846767998537875464) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023543) (lf 140750643003460) (lf 2023543) (lf 2023543)) (lf 1080971125435793466)))) (node (node (node (node (lf 1138821) (lf 954873083104755784) (lf 1138821) (lf 1138821)) (node (lf 4362477613) (lf 7600959380553625829434) (lf 4362477613) (lf 4362477613)) (node (lf 2023575) (lf 936852085713534984) (lf 2023575) (lf 2023575)) (node (lf 8523849851) (lf 846770199440212004) (lf 8523849851) (lf 8523849851))) (node (node (lf 2080497675) (lf 1080950779504148510) (lf 2080497675) (lf 2080497675)) (node (lf 69823216705567) (lf 8855392028460266979400) (lf 69823216705567) (lf 69823216705567)) (node (lf 1925349) (lf 1062939679260966924) (lf 1925349) (lf 1925349)) (node (lf 3211559) (lf 8707664936990316838954) (lf 3211559) (lf 3211559))) (node (node (lf 12550627467) (lf 139646432886824) (lf 12550627467) (lf 12550627467)) (node (lf 128107132035209) (lf 950356287928270862) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449976939) (lf 7674584203072756809742) (lf 7449976939) (lf 7449976939)) (node (lf 3228003) (lf 140750643232836) (lf 3228003) (lf 3228003))) (node (node (lf 10994736873683535806474) (lf 8855364991469339918380) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 62128917192783) (lf 738665108095467528) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129722499121) (lf 747687708834709540) (lf 62129722499121) (lf 62129722499121)) (lf 10939269160))) (node (node (node (lf 2483101701) (lf 1008922875703066708) (lf 2483101701) (lf 2483101701)) (node (lf 1089973376418857106) (lf 8265096210403906191418) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1810587) (lf 8781695088973470040072) (lf 1810587) (lf 1810587)) (node (lf 14093884496544902398014) (lf 1153019372147982372) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 3288440841) (lf 86869740617758) (lf 3288440841) (lf 3288440841)) (node (lf 1630403) (lf 9371900864724097204300) (lf 1630403) (lf 1630403)) (node (lf 7315726437) (lf 801737494051029004) (lf 7315726437) (lf 7315726437)) (node (lf 3359035) (lf 7674647272159237783600) (lf 3359035) (lf 3359035))) (node (node (lf 10551960982613777399830) (lf 954875276826345512) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 59928551710789) (lf 950356289404665892) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727060930637) (lf 8560226076996030562318) (lf 68727060930637) (lf 68727060930637)) (node (lf 3408241) (lf 8781587032269226901566) (lf 3408241) (lf 3408241))) (node (node (lf 59926672416805) (lf 927843783054671926) (lf 59926672416805) (lf 59926672416805)) (node (lf 123709085573321) (lf 1152999579059339272) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507057856689) (lf 801734202898137130) (lf 132507057856689) (lf 132507057856689)) (lf 102265520603190))) (node (node (node (lf 2617319431) (lf 1144046259834699888) (lf 2617319431) (lf 2617319431)) (node (lf 34638576115755) (lf 1144024264971190336) (lf 34638576115755) (lf 34638576115755)) (node (lf 8389369941) (lf 140747017928716) (lf 8389369941) (lf 8389369941)) (node (lf 17249067249) (lf 8707908128071660404772) (lf 17249067249) (lf 17249067249))) (node (node (lf 1220741) (lf 8855364983772758523934) (lf 1220741) (lf 1220741)) (node (lf 7822338331541218279556) (lf 8855446078252865290324) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443547813) (lf 129754989428748) (lf 16443547813) (lf 16443547813)) (node (lf 3342661) (lf 8560226095687728234544) (lf 3342661) (lf 3342661))) (node (node (lf 352291) (lf 954857684640120876) (lf 352291) (lf 352291)) (node (lf 8707854109071898132676) (lf 122608164356138) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1080994218401956012) (lf 6494001592850987663380) (lf 1080994218401956012) (lf 1080994218401956012)) (node (lf 3359103) (lf 9003083079038570184784) (lf 3359103) (lf 3359103))) (node (node (lf 1062946280693907620) (lf 1008916274136809526) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1728659) (lf 6272631650169745866760) (lf 1728659) (lf 1728659)) (node (lf 16846332147) (lf 1098976176351641650) (lf 16846332147) (lf 16846332147)) (lf 139651063988278))) (node (node (node (lf 13490004101) (lf 774706001621647390) (lf 13490004101) (lf 13490004101)) (node (lf 9224227824150620029098) (lf 1080987063388209216) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1843297) (lf 12617777164) (lf 1843297) (lf 1843297)) (node (lf 3211535) (lf 936852087726800934) (lf 3211535) (lf 3211535))) (node (node (lf 1237129) (lf 918828887084204072) (lf 1237129) (lf 1237129)) (node (lf 44535120437257) (lf 1044957718224109576) (lf 44535120437257) (lf 44535120437257)) (node (lf 9076870068535266164902) (lf 140751447654412) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490133) (lf 1098981675117740082) (lf 3490133) (lf 3490133))) (node (node (lf 10847144912192639614982) (lf 1080958476085624876) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 114912858267791) (lf 1062965522482430002) (lf 114912858267791) (lf 114912858267791)) (node (lf 140203773485263) (lf 7674647256766074994708) (lf 140203773485263) (lf 140203773485263)) (lf 918841536971112478)) (node (node (lf 16040419495) (lf 116556554731574) (lf 16040419495) (lf 16040419495)) (node (lf 729111) (lf 1153012773199069192) (lf 729111) (lf 729111)) (node (lf 2023667) (lf 1062977066146562152) (lf 2023667) (lf 2023667)) (lf 1144021520219095098)))) (node (node (node (node (lf 1138823) (lf 1008918479804039244) (lf 1138823) (lf 1138823)) (node (lf 62126769446953) (lf 9371846811632964010042) (lf 62126769446953) (lf 62126769446953)) (node (lf 6510288969) (lf 1098981672299167752) (lf 6510288969) (lf 6510288969)) (node (lf 17114816747) (lf 9002776810074652622884) (lf 17114816747) (lf 17114816747))) (node (node (lf 113810124955787) (lf 7379535385880762466334) (lf 113810124955787) (lf 113810124955787)) (node (lf 140200551866527) (lf 1008916276016054344) (lf 140200551866527) (lf 140200551866527)) (node (lf 1925351) (lf 103365233393676) (lf 1925351) (lf 1925351)) (node (lf 3195179) (lf 1062952877561839658) (lf 3195179) (lf 3195179))) (node (node (lf 12684894357) (lf 1144016568389681192) (lf 12684894357) (lf 12684894357)) (node (lf 1044949476249747592) (lf 950363984912433172) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7181262891) (lf 7674611224670521081870) (lf 7181262891) (lf 7181262891)) (node (lf 3309929) (lf 1098992670905106512) (lf 3309929) (lf 3309929))) (node (node (lf 15772000427) (lf 8855392013067104190508) (lf 15772000427) (lf 15772000427)) (node (lf 62127843418185) (lf 103363219914760) (lf 62127843418185) (lf 62127843418185)) (node (lf 13577312604388730732592) (lf 103365100175396) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 139648916504616))) (node (node (node (lf 4630618117) (lf 116561319788628) (lf 4630618117) (lf 4630618117)) (node (lf 7852154901) (lf 8855446063959214129210) (lf 7852154901) (lf 7852154901)) (node (lf 1728715) (lf 1153055654153191432) (lf 1728715) (lf 1728715)) (node (lf 141304358985975) (lf 1062952877159186468) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 1225023082331226124) (lf 7822320294045380313118) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 97926681079912863791333380) (lf 1080976069077368908) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693637) (lf 1098975073886666764) (lf 7315693637) (lf 7315693637)) (node (lf 3350935) (lf 1153019372953288752) (lf 3350935) (lf 3350935))) (node (node (lf 88521357615247) (lf 113258019799080) (lf 88521357615247) (lf 88521357615247)) (node (lf 59928551661581) (lf 950373881590972452) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792233005) (lf 1153051256509267982) (lf 68726792233005) (lf 68726792233005)) (node (lf 3506545) (lf 1153051259730493502) (lf 3506545) (lf 3506545))) (node (node (lf 97318390292645) (lf 102262903357494) (lf 97318390292645) (lf 97318390292645)) (node (lf 132505178579145) (lf 846758102933078024) (lf 132505178579145) (lf 132505178579145)) (node (lf 141303419314385) (lf 801737501433020464) (lf 141303419314385) (lf 141303419314385)) (lf 112163272884278))) (node (node (node (lf 11208302727) (lf 86865042800670) (lf 11208302727) (lf 11208302727)) (node (lf 11585104751532957843482) (lf 1080976068271767616) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1843421) (lf 765693303332175884) (lf 1843421) (lf 1843421)) (node (lf 3187075) (lf 1153051257985663012) (lf 3187075) (lf 3187075))) (node (node (lf 1237015) (lf 8855392005370522796062) (lf 1237015) (lf 1237015)) (node (lf 1630279) (lf 9372026969911710318676) (lf 1630279) (lf 1630279)) (node (lf 7449944167) (lf 936853181466918924) (lf 7449944167) (lf 7449944167)) (node (lf 3391821) (lf 1153035865627951152) (lf 3391821) (lf 3391821))) (node (node (lf 1400995) (lf 1144008871808253996) (lf 1400995) (lf 1400995)) (node (lf 1062970472097464516) (lf 1098994318964588586) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 69826572574799) (lf 846770198366470164) (lf 69826572574799) (lf 69826572574799)) (node (lf 3473791) (lf 1153051262549065832) (lf 3473791) (lf 3473791))) (node (node (lf 11879669927) (lf 954875276826345526) (lf 11879669927) (lf 11879669927)) (node (lf 102762089264516544363790356) (lf 7674584199774221926408) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16846315699) (lf 129754989854828) (lf 16846315699) (lf 16846315699)) (lf 900827140340645946))) (node (node (node (lf 2885787659) (lf 7822194193255813709854) (lf 2885787659) (lf 2885787659)) (node (lf 9224227823600260169882) (lf 1144046255204073536) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1585320401457348688) (lf 129753110380556) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3522833) (lf 1153025969352065062) (lf 3522833) (lf 3522833))) (node (node (lf 1319049) (lf 1080958476085461032) (lf 1319049) (lf 1319049)) (node (lf 99135164195684672269221896) (lf 116009482878988) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 13282160193960349040680) (lf 140753326931980) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3359067) (lf 9002947954557074407474) (lf 3359067) (lf 3359067))) (node (node (lf 22542605918217) (lf 7600959372857044434988) (lf 22542605918217) (lf 22542605918217)) (node (lf 8191291231262545068174) (lf 1098994320306765886) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040911055) (lf 1062952876085444628) (lf 16040911055) (lf 16040911055)) (lf 1008895937332641822)) (node (node (lf 12819161231) (lf 1144037459110920246) (lf 12819161231) (lf 12819161231)) (node (lf 974919) (lf 6567833598545164107784) (lf 974919) (lf 974919)) (node (lf 17114783975) (lf 140753327358060) (lf 17114783975) (lf 17114783975)) (lf 113260637044800)))) (node (node (node (node (lf 1204363) (lf 1144026468625399884) (lf 1204363) (lf 1204363)) (node (lf 16174686381) (lf 8855355991966666555450) (lf 16174686381) (lf 16174686381)) (node (lf 1007691) (lf 7674728314962298044424) (lf 1007691) (lf 1007691)) (node (lf 1144052310303654074) (lf 7674638258362913259556) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 13892837519) (lf 837756400431480862) (lf 13892837519) (lf 13892837519)) (node (lf 175926223028272) (lf 1144024264971616328) (lf 175926223028272) (lf 175926223028272)) (node (lf 1990891) (lf 792726996127137804) (lf 1990891) (lf 1990891)) (node (lf 3391789) (lf 9002947950159027896362) (lf 3391789) (lf 3391789))) (node (node (lf 103364831690900) (lf 116553870213160) (lf 103364831690900) (lf 103364831690900)) (node (lf 99740291179273090748661770) (lf 116009886548010) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906726059) (lf 8707655914397899292686) (lf 15906726059) (lf 15906726059)) (node (lf 3244397) (lf 140753059151976) (lf 3244397) (lf 3244397))) (node (node (lf 1417261) (lf 1008900882853265452) (lf 1417261) (lf 1417261)) (node (lf 7583965261) (lf 1062924286097981448) (lf 7583965261) (lf 7583965261)) (node (lf 132507192107185) (lf 1062939682751217700) (lf 132507192107185) (lf 132507192107185)) (lf 107213926957100))) (node (node (node (lf 10000343173) (lf 1080987068958376032) (lf 10000343173) (lf 10000343173)) (node (lf 169332575715348) (lf 9372026955618059157562) (lf 169332575715348) (lf 169332575715348)) (node (lf 1663131) (lf 765690004797243404) (lf 1663131) (lf 1663131)) (node (lf 141304358887615) (lf 7674701308757696561188) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 12013723795) (lf 9371846796239801221150) (lf 12013723795) (lf 12013723795)) (node (lf 125907840344261) (lf 954876379022393422) (lf 125907840344261) (lf 125907840344261)) (node (lf 6778560549) (lf 936846584397053964) (lf 6778560549) (lf 6778560549)) (node (lf 3473729) (lf 1044938479454978096) (lf 3473729) (lf 3473729))) (node (node (lf 8191210140627843104910) (lf 1080987063388209192) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 100344827939109294114897932) (lf 140751649669156) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 130307900154029) (lf 140748226986004) (lf 130307900154029) (lf 130307900154029)) (node (lf 3219847) (lf 1153035866970128452) (lf 3219847) (lf 3219847))) (node (node (lf 130303739125925) (lf 113254932676662) (lf 130303739125925) (lf 130303739125925)) (node (lf 1080978823360118984) (lf 738678308946083848) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 9445818464107210014928) (lf 1062946279820984368) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 116561319460918))) (node (node (node (lf 13355835527) (lf 918821190502776862) (lf 13355835527) (lf 13355835527)) (node (lf 103916399648939) (lf 1008919572671742016) (lf 103916399648939) (lf 103916399648939)) (node (lf 794719) (lf 936830091722391564) (lf 794719) (lf 794719)) (node (lf 3514795) (lf 6567833615037838524454) (lf 3514795) (lf 3514795))) (node (node (lf 1237127) (lf 1008893186271871006) (lf 1237127) (lf 1237127)) (node (lf 15503794375) (lf 1144037459111149664) (lf 15503794375) (lf 15503794375)) (node (lf 16577798375) (lf 140750239547404) (lf 16577798375) (lf 16577798375)) (node (lf 3359055) (lf 1153049059767681072) (lf 3359055) (lf 3359055))) (node (node (lf 88255274378863047984037892) (lf 8855274919476792344620) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 100949364644900102929465414) (lf 122608164405296) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 140203907735787) (lf 6567833605142233874452) (lf 140203907735787) (lf 140203907735787)) (lf 878296495940796446)) (node (node (lf 12819243175) (lf 1144026463994478646) (lf 12819243175) (lf 12819243175)) (node (lf 1098999269653364932) (lf 9002749773083725561864) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8389566549) (lf 1062953976402378814) (lf 8389566549) (lf 8389566549)) (lf 954870335869190202))) (node (node (node (lf 11476787339) (lf 9371720695450234617886) (lf 11476787339) (lf 11476787339)) (node (lf 35738356244535) (lf 8855355999663247949896) (lf 35738356244535) (lf 35738356244535)) (node (lf 1013431976714698912) (lf 747687700647411724) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3490079) (lf 8707908129171172032550) (lf 3490079) (lf 3490079))) (node (node (lf 1302683) (lf 4295409704) (lf 1302683) (lf 1302683)) (node (lf 128106595147973) (lf 116010288283660) (lf 128106595147973) (lf 128106595147973)) (node (lf 13282160193960214593576) (lf 747685508603494414) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3408225) (lf 936853188714823742) (lf 3408225) (lf 3408225))) (node (node (lf 57727112241161) (lf 9371846803936382615596) (lf 57727112241161) (lf 57727112241161)) (node (lf 1712209) (lf 140753059438696) (lf 1712209) (lf 1712209)) (node (lf 62129856946281) (lf 1153025968144105492) (lf 62129856946281) (lf 62129856946281)) (lf 89620801880094)) (node (node (lf 1071961176731369638) (lf 900822184887844922) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1728711) (lf 8560081958509419560968) (lf 1728711) (lf 1728711)) (node (lf 2105591) (lf 846768000416923684) (lf 2105591) (lf 2105591)) (lf 123156241842240))))) (node (node (node (node (node (lf 90119) (lf 13087244352) (lf 90119) (lf 90119)) (node (lf 1450033) (lf 1080966172667019322) (lf 1450033) (lf 1450033)) (node (lf 1826967) (lf 9002812823478508863496) (lf 1826967) (lf 1826967)) (node (lf 2105577) (lf 1153012775078117412) (lf 2105577) (lf 2105577))) (node (node (lf 5167751181) (lf 927828389891850270) (lf 5167751181) (lf 5167751181)) (node (lf 69823350956063) (lf 927851482723237960) (lf 69823350956063) (lf 69823350956063)) (node (lf 876647) (lf 882795691481792524) (lf 876647) (lf 876647)) (node (lf 3309861) (lf 8707655929791062081578) (lf 3309861) (lf 3309861))) (node (node (lf 10671579275) (lf 123151745204264) (lf 10671579275) (lf 10671579275)) (node (lf 128107132035269) (lf 129757338238988) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241481) (lf 140748226936846) (lf 15638241481) (lf 15638241481)) (node (lf 3539297) (lf 1044942878306795588) (lf 3539297) (lf 3539297))) (node (node (lf 1400875) (lf 9371864818334892130348) (lf 1400875) (lf 1400875)) (node (lf 53331750412361) (lf 639585914816921608) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856716849) (lf 1153049057888632852) (lf 62129856716849) (lf 62129856716849)) (lf 107213926793256))) (node (node (node (lf 7158066364012550996100) (lf 113260637421646) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 102266595197074) (lf 8855364999165921312826) (lf 102266595197074) (lf 102266595197074)) (node (lf 1810643) (lf 9002947931467330224136) (lf 1810643) (lf 1810643)) (node (lf 1711436585663037532) (lf 846774597486788644) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 3288457225) (lf 954849988058808350) (lf 3288457225) (lf 3288457225)) (node (lf 565315) (lf 8265096220299510841420) (lf 565315) (lf 565315)) (node (lf 1597603) (lf 1062942977795899404) (lf 1597603) (lf 1597603)) (node (lf 3359031) (lf 1153052357899960362) (lf 3359031) (lf 3359031))) (node (node (lf 120958896832660) (lf 918844280247222312) (lf 120958896832660) (lf 120958896832660)) (node (lf 13893197963) (lf 1004393987374891044) (lf 13893197963) (lf 13893197963)) (node (lf 15772246187) (lf 140750105985038) (lf 15772246187) (lf 15772246187)) (node (lf 3244399) (lf 140753864458356) (lf 3244399) (lf 3244399))) (node (node (lf 59926403964965) (lf 102258876825654) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912858317001) (lf 846754804398145544) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507191877809) (lf 1044926383753330726) (lf 132507191877809) (lf 132507191877809)) (lf 1008913530458210348))) (node (node (node (lf 13221798021) (lf 131952335093872) (lf 13221798021) (lf 13221798021)) (node (lf 11437512784544503578646) (lf 1008916274136809536) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510321741) (lf 1062927584632881164) (lf 6510321741) (lf 6510321741)) (node (lf 9445881521099197104318) (lf 8781587017975575740452) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1220755) (lf 9371864810638310735902) (lf 1220755) (lf 1220755)) (node (lf 125908377247941) (lf 1080977168588996686) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676933) (lf 107764756545548) (lf 15906676933) (lf 15906676933)) (node (lf 3195205) (lf 7674728336952530599984) (lf 3195205) (lf 3195205))) (node (node (lf 1843361) (lf 900814488306368556) (lf 1843361) (lf 1843361)) (node (lf 130306155323589) (lf 1004399485335765034) (lf 130306155323589) (lf 130306155323589)) (node (lf 1080994218402152652) (lf 7674584206371291693076) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3473789) (lf 1153049061915164752) (lf 3473789) (lf 3473789))) (node (node (lf 130304812884133) (lf 139646432968758) (lf 130304812884133) (lf 130304812884133)) (node (lf 1745107) (lf 1044923083607834632) (lf 1745107) (lf 1745107)) (node (lf 9445818463007429755056) (lf 855781796473192498) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 10939760694))) (node (node (node (lf 4899282953) (lf 1144001175226744862) (lf 4899282953) (lf 4899282953)) (node (lf 105015911276715) (lf 1080980466318344256) (lf 105015911276715) (lf 105015911276715)) (node (lf 1827023) (lf 91270202834956) (lf 1827023) (lf 1827023)) (node (lf 3244301) (lf 1153018272770555942) (lf 3244301) (lf 3244301))) (node (node (lf 1237141) (lf 94561624227880) (lf 1237141) (lf 1237141)) (node (lf 8486430125394151096454) (lf 1004399483054063624) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911015) (lf 1062963868517138444) (lf 16040911015) (lf 16040911015)) (node (lf 3391829) (lf 1153055656837546032) (lf 3391829) (lf 3391829))) (node (node (lf 10846928731713944436742) (lf 927836086473326636) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 131405666967755) (lf 140752455073840) (lf 131405666967755) (lf 131405666967755)) (node (lf 140203907735759) (lf 9002803822876323872788) (lf 140203907735759) (lf 140203907735759)) (lf 89620801388574)) (node (node (lf 16040468623) (lf 1144027563506122806) (lf 16040468623) (lf 16040468623)) (node (lf 729171) (lf 7674593206973476683784) (lf 729171) (lf 729171)) (node (lf 8523800691) (lf 1044949473497514064) (lf 8523800691) (lf 8523800691)) (lf 102265521143866)))) (node (node (node (node (lf 1204357) (lf 109962102538312) (lf 1204357) (lf 1204357)) (node (lf 62126769446957) (lf 8265042167208377647162) (lf 62126769446957) (lf 62126769446957)) (node (lf 1108007568218308758) (lf 1044938476770623496) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 8389615675) (lf 7674611236765148987428) (lf 8389615675) (lf 8389615675))) (node (node (lf 5301854223) (lf 86869740535838) (lf 5301854223) (lf 5301854223)) (node (lf 69823216672799) (lf 954873080487510088) (lf 69823216672799) (lf 69823216672799)) (node (lf 1990885) (lf 1098968476816801804) (lf 1990885) (lf 1990885)) (node (lf 3227943) (lf 1153019372550635562) (lf 3227943) (lf 3227943))) (node (node (lf 10805797013) (lf 102258876825640) (lf 10805797013) (lf 10805797013)) (node (lf 1044949476249747652) (lf 116009215361044) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7315742795) (lf 1153011674090078222) (lf 7315742795) (lf 7315742795)) (node (lf 3178857) (lf 1044949475376562256) (lf 3178857) (lf 3178857))) (node (node (lf 10994736881380117200906) (lf 927836089560449068) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 6510223439) (lf 765686706262343688) (lf 6510223439) (lf 6510223439)) (node (lf 62129454063665) (lf 765702107344224292) (lf 62129454063665) (lf 62129454063665)) (lf 116559171977256))) (node (node (node (lf 4630585349) (lf 1008922877850550356) (lf 4630585349) (lf 4630585349)) (node (lf 1089973376418857106) (lf 8855392020763685584954) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1827019) (lf 1153049057083326472) (lf 1827019) (lf 1827019)) (node (lf 14093884496544365527102) (lf 855787294299766820) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 5435924489) (lf 1144001175226941470) (lf 5435924489) (lf 5435924489)) (node (lf 1663171) (lf 8855446073854818779212) (lf 1663171) (lf 1663171)) (node (lf 7852597349) (lf 103365904564236) (lf 7852597349) (lf 7852597349)) (node (lf 3391803) (lf 8560090987698906873904) (lf 3391803) (lf 3391803))) (node (node (lf 10551960982613777399822) (lf 1008918473160097832) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 59928820162629) (lf 1004399484933111844) (lf 59928820162629) (lf 59928820162629)) (node (lf 68727060930605) (lf 8707800029585975410702) (lf 68727060930605) (lf 68727060930605)) (node (lf 3441009) (lf 9002947961154144174142) (lf 3441009) (lf 3441009))) (node (node (lf 59926672416781) (lf 954865381221548086) (lf 59926672416781) (lf 59926672416781)) (node (lf 132505178595529) (lf 6051198663690790535176) (lf 132505178595529) (lf 132505178595529)) (node (lf 141303419347153) (lf 103365502828586) (lf 141303419347153) (lf 141303419347153)) (lf 107214866432054))) (node (node (node (lf 2617368583) (lf 139648916504700) (lf 2617368583) (lf 2617368583)) (node (lf 11584834533905444192282) (lf 927853678659469376) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 8389369933) (lf 87970862497804) (lf 8389369933) (lf 8389369933)) (node (lf 17249067233) (lf 8781695104366632828964) (lf 17249067233) (lf 17249067233))) (node (node (lf 1745045) (lf 927828392979054622) (lf 1745045) (lf 1745045)) (node (lf 8412634141899923931268) (lf 1008922873085821012) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15369543845) (lf 130854501072908) (lf 15369543845) (lf 15369543845)) (node (lf 3424585) (lf 8707800048277673082928) (lf 3424585) (lf 3424585))) (node (node (lf 417827) (lf 1008900880973873196) (lf 417827) (lf 417827)) (node (lf 990906280989769924) (lf 950367284923760682) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1067481769849749676) (lf 7674593213570546450452) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 3383707) (lf 1153052360450097232) (lf 3383707) (lf 3383707))) (node (node (lf 1062952877965025450) (lf 1080973869248479286) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 1744981) (lf 6493992579054663139336) (lf 1744981) (lf 1744981)) (node (lf 16443662515) (lf 140749435043890) (lf 16443662515) (lf 16443662515)) (lf 102265520652346))) (node (node (node (lf 109960357789828) (lf 7379472335485979164702) (lf 109960357789828) (lf 109960357789828)) (node (lf 9224227824150620029082) (lf 123153624596544) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12986944728738600517712) (lf 104464342564876) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3293455) (lf 1044938478783889446) (lf 3293455) (lf 3293455))) (node (node (lf 10805747849) (lf 927836086473162792) (lf 10805747849) (lf 10805747849)) (node (lf 57729259970569) (lf 140751649439752) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908841) (lf 1099005860212703244) (lf 1908841) (lf 1908841)) (node (lf 3539285) (lf 140750106279986) (lf 3539285) (lf 3539285))) (node (node (lf 15503515783) (lf 94566322012204) (lf 15503515783) (lf 15503515783)) (node (lf 131405666967695) (lf 140751649783858) (lf 131405666967695) (lf 131405666967695)) (node (lf 17114718443) (lf 1153019371074240532) (lf 17114718443) (lf 17114718443)) (lf 927848736225869854)) (node (node (lf 12819193999) (lf 1144030862041055286) (lf 12819193999) (lf 12819193999)) (node (lf 680007) (lf 846770197561163784) (lf 680007) (lf 680007)) (node (lf 2089207) (lf 1071984265401319528) (lf 2089207) (lf 2089207)) (lf 109962102112320)))) (node (node (node (node (lf 1204359) (lf 1080976073842098252) (lf 1204359) (lf 1204359)) (node (lf 7583703081) (lf 7600977394952135344186) (lf 7583703081) (lf 7583703081)) (node (lf 761931) (lf 140750105935880) (lf 761931) (lf 761931)) (node (lf 17114816699) (lf 1153014974101405732) (lf 17114816699) (lf 17114816699))) (node (node (lf 13892706443) (lf 7822257243650597011486) (lf 13892706443) (lf 13892706443)) (node (lf 17114325151) (lf 9371954905720602493000) (lf 17114325151) (lf 17114325151)) (node (lf 1990887) (lf 936839987327189004) (lf 1990887) (lf 1990887)) (node (lf 3244331) (lf 1098981674580869162) (lf 3244331) (lf 3244331))) (node (node (lf 14832378005) (lf 109955995140136) (lf 14832378005) (lf 14832378005)) (node (lf 1044949476249731208) (lf 950367283447365652) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16040960235) (lf 1153014972625010702) (lf 16040960235) (lf 16040960235)) (node (lf 3342697) (lf 140751448539216) (lf 3342697) (lf 3342697))) (node (node (lf 12550758539) (lf 954857687324721196) (lf 12550758539) (lf 12550758539)) (node (lf 5436448841) (lf 855758700151930888) (lf 5436448841) (lf 5436448841)) (node (lf 132507192107241) (lf 855774099891798052) (lf 132507192107241) (lf 132507192107241)) (lf 139651063988264))) (node (node (node (lf 2483200005) (lf 1144030864524427348) (lf 2483200005) (lf 2483200005)) (node (lf 7852040213) (lf 1008908579434659898) (lf 7852040213) (lf 7852040213)) (node (lf 2056403) (lf 87970459795468) (lf 2056403) (lf 2056403)) (node (lf 141304358985967) (lf 1071960076413943844) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 1225023082331226120) (lf 8265042151815214858270) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 97926681115941660810297348) (lf 9372026965513663807564) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693605) (lf 140749299908620) (lf 7315693605) (lf 7315693605)) (node (lf 3375425) (lf 855787295105073200) (lf 3375425) (lf 3375425))) (node (node (lf 88521357582479) (lf 1080980466318344232) (lf 88521357582479) (lf 88521357582479)) (node (lf 100344827939109294114947140) (lf 1004417077119418404) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 110016382146554406048989228) (lf 765699907515662356) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3252619) (lf 1153052359242137662) (lf 3252619) (lf 3252619))) (node (node (lf 103915728511147) (lf 1144016568389681206) (lf 103915728511147) (lf 103915728511147)) (node (lf 132506252353741) (lf 7674512142180183867400) (lf 132506252353741) (lf 132506252353741)) (node (lf 141303419314353) (lf 103365905481776) (lf 141303419314353) (lf 141303419314353)) (lf 113260637044790))) (node (node (node (lf 13355786375) (lf 837756396002148382) (lf 13355786375) (lf 13355786375)) (node (lf 105016045559987) (lf 112158508154944) (lf 105016045559987) (lf 105016045559987)) (node (lf 14832804045) (lf 792714901499052044) (lf 14832804045) (lf 14832804045)) (node (lf 3195139) (lf 1153052357497307172) (lf 3195139) (lf 3195139))) (node (node (lf 3691241495) (lf 954849990743326750) (lf 3691241495) (lf 3691241495)) (node (lf 5302198343) (lf 1144030862041382996) (lf 5302198343) (lf 5302198343)) (node (lf 7047274535) (lf 1044939574134423564) (lf 7047274535) (lf 7047274535)) (node (lf 3457357) (lf 8707908134668730171440) (lf 3457357) (lf 3457357))) (node (node (lf 1466531) (lf 837764092986343468) (lf 1466531) (lf 1466531)) (node (lf 1062970472298815684) (lf 140751649718314) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 13503584177088541573222) (lf 7674611227969055965204) (lf 13503584177088541573222) (lf 13503584177088541573222)) (node (lf 3506559) (lf 1153052362060709992) (lf 3506559) (lf 3506559))) (node (node (lf 12819243179) (lf 1008918473160097846) (lf 12819243179) (lf 12819243179)) (node (lf 102762974726248130400632852) (lf 8560027915313891016712) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9224480056519836713138) (lf 134153036365940) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 918836589504331834))) (node (node (node (lf 2885804043) (lf 8264916051025648255006) (lf 2885804043) (lf 2885804043)) (node (lf 12685107373) (lf 139646433460288) (lf 12685107373) (lf 12685107373)) (node (lf 1585320401457315920) (lf 130852622024716) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3359007) (lf 8560226090190170095654) (lf 3359007) (lf 3359007))) (node (node (lf 87970997764232) (lf 94566321848360) (lf 87970997764232) (lf 87970997764232)) (node (lf 99135754527527676485877768) (lf 122606552645644) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 108807456308923179341512744) (lf 140753461166092) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3391835) (lf 1153035865762168882) (lf 3391835) (lf 3391835))) (node (node (lf 57727112241189) (lf 7822320301741961707564) (lf 57727112241189) (lf 57727112241189)) (node (lf 8781650092566125297806) (lf 1098994320709419076) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17114718415) (lf 1098981673104474132) (lf 17114718415) (lf 17114718415)) (lf 1008913529518686238)) (node (node (lf 16040386703) (lf 131949717749814) (lf 16040386703) (lf 16040386703)) (node (lf 581655) (lf 846773496096096264) (lf 581655) (lf 581655)) (node (lf 17249001717) (lf 140753864228980) (lf 17249001717) (lf 17249001717)) (lf 113262784528448)))) (node (node (node (node (lf 1335435) (lf 954876381639639118) (lf 1335435) (lf 1335435)) (node (lf 16107577516) (lf 918836586887086138) (lf 16107577516) (lf 16107577516)) (node (lf 614427) (lf 1153029265873731592) (lf 614427) (lf 614427)) (node (lf 14020088513050675347548) (lf 8560081973902582349860) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 927828394254614662) (lf 9371783745845017919518) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 21475369022) (lf 8265069198701746569292) (lf 21475369022) (lf 21475369022)) (node (lf 1925315) (lf 801734195516096524) (lf 1925315) (lf 1925315)) (node (lf 3326257) (lf 1153035865225297962) (lf 3326257) (lf 3326257))) (node (node (lf 120957017735316) (lf 123151745286184) (lf 120957017735316) (lf 120957017735316)) (node (lf 13893214411) (lf 116011228725310) (lf 13893214411) (lf 13893214411)) (node (lf 16846282987) (lf 9002803819577788989454) (lf 16846282987) (lf 16846282987)) (node (lf 3309933) (lf 1071986466303623276) (lf 3309933) (lf 3309933))) (node (node (lf 26941055131685) (lf 9371954890327439704108) (lf 26941055131685) (lf 26941055131685)) (node (lf 62128917192777) (lf 1098953083653816328) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192074449) (lf 1098968479770247204) (lf 132507192074449) (lf 132507192074449)) (lf 918841537910636588))) (node (node (node (lf 11074084997) (lf 123156242071648) (lf 11074084997) (lf 11074084997)) (node (lf 169332575600660) (lf 1144016568390221882) (lf 169332575600660) (lf 169332575600660)) (node (lf 2056347) (lf 792711602964119564) (lf 2056347) (lf 2056347)) (node (lf 140204578824383) (lf 1153025969217847332) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 12013756563) (lf 7822338308443889827870) (lf 12013756563) (lf 12013756563)) (node (lf 112713432342661) (lf 9371900865823608832078) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906709733) (lf 1044932977064558604) (lf 15906709733) (lf 15906709733)) (node (lf 3506497) (lf 1062952877964492848) (lf 3506497) (lf 3506497))) (node (node (lf 8191210140077751713934) (lf 123153624596520) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 114912724082885) (lf 140752454975524) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507057823949) (lf 6272631656766815633428) (lf 132507057823949) (lf 132507057823949)) (node (lf 3375485) (lf 1153051260133146692) (lf 3375485) (lf 3375485))) (node (node (lf 130304812884139) (lf 116553870213174) (lf 130304812884139) (lf 130304812884139)) (node (lf 1080987069898670284) (lf 747685508200841224) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 9445818464107210014896) (lf 1071953479075741744) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 123156241842230))) (node (node (node (lf 11208417415) (lf 954849988058611742) (lf 11208417415) (lf 11208417415)) (node (lf 103916399648923) (lf 1080977167783411776) (lf 103916399648923) (lf 103916399648923)) (node (lf 778319) (lf 1044916484389896204) (lf 778319) (lf 778319)) (node (lf 3211529) (lf 846773498109362214) (lf 3211529) (lf 3211529))) (node (node (lf 10671546515) (lf 9371954882630858309662) (lf 10671546515) (lf 10671546515)) (node (lf 13490512007) (lf 1144046255204171888) (lf 13490512007) (lf 13490512007)) (node (lf 15638257863) (lf 1062957271447273484) (lf 15638257863) (lf 15638257863)) (node (lf 3457359) (lf 8781713125362212110384) (lf 3457359) (lf 3457359))) (node (node (lf 94569074278532) (lf 837764097012875308) (lf 94569074278532) (lf 94569074278532)) (node (lf 100948774286038799349235726) (lf 1044957720908464176) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507192090831) (lf 7231916391796985692180) (lf 132507192090831) (lf 132507192090831)) (lf 89620801306654)) (node (node (lf 11879637135) (lf 954876376337989686) (lf 11879637135) (lf 11879637135)) (node (lf 990909030104334484) (lf 1153011673687425032) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16443662549) (lf 1071961175657136190) (lf 16443662549) (lf 16443662549)) (lf 1008908582051905594))) (node (node (node (lf 13624270987) (lf 837756396002263070) (lf 13624270987) (lf 13624270987)) (node (lf 35738356244511) (lf 9371864833728054919240) (lf 35738356244511) (lf 35738356244511)) (node (lf 1153045214564941984) (lf 765702099425329164) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3522847) (lf 8781695105466144456742) (lf 3522847) (lf 3522847))) (node (node (lf 1269907) (lf 109955995058216) (lf 1269907) (lf 1269907)) (node (lf 110514274869385) (lf 122607358050316) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175145191) (lf 792721504877281294) (lf 16175145191) (lf 16175145191)) (node (lf 3440993) (lf 1062953978281427006) (lf 3440993) (lf 3440993))) (node (node (lf 26940786647049) (lf 7600977387255553949740) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535523156041) (lf 1099008065611399276) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856946257) (lf 7674728321559367811092) (lf 62129856946257) (lf 62129856946257)) (lf 107212987924510)) (node (node (lf 1071953479747289230) (lf 918836583665762362) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 2023635) (lf 9002803816279254106120) (lf 2023635) (lf 2023635)) (node (lf 2023657) (lf 7674593222366639472676) (lf 2023657) (lf 2023657)) (lf 123158389325888))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 139648916504640) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 35737416605737) (lf 102262903406650) (lf 35737416605737) (lf 35737416605737)) (node (lf 2023623) (lf 855787292420718600) (lf 2023623) (lf 2023623)) (node (lf 140753999134952) (lf 6494019616045590200356) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 9887797121270128132100) (lf 954849988058726430) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 34638576148511) (lf 9371873840927309676616) (lf 34638576148511) (lf 34638576148511)) (node (lf 106994141370981130044981282) (lf 936838887815544844) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326245) (lf 9002803834970951778346) (lf 3326245) (lf 3326245))) (node (node (lf 12550660251) (lf 131948911968296) (lf 12550660251) (lf 12550660251)) (node (lf 114912455598217) (lf 134154579509260) (lf 114912455598217) (lf 114912455598217)) (node (lf 16175145161) (lf 6493992582353198022670) (lf 16175145161) (lf 16175145161)) (node (lf 3162467) (lf 1062957276816310340) (lf 3162467) (lf 3162467))) (node (node (lf 10994520700901422022666) (lf 7822347323339725979692) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 62127843434569) (lf 666607512983797768) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129722695761) (lf 1153051256911921172) (lf 62129722695761) (lf 62129722695761)) (lf 3624206371))) (node (node (node (lf 1089541) (lf 113262784905294) (lf 1089541) (lf 1089541)) (node (lf 133053390676130) (lf 927843786141843514) (lf 133053390676130) (lf 133053390676130)) (node (lf 1810635) (lf 1153035862943596552) (lf 1810635) (lf 1810635)) (node (lf 2089087) (lf 7674647265562168016932) (lf 2089087) (lf 2089087))) (node (node (lf 5435940873) (lf 1008893184392560670) (lf 5435940873) (lf 5435940873)) (node (lf 614467) (lf 8855392030659290234956) (lf 614467) (lf 614467)) (node (lf 8929278100447367282850) (lf 1098971775351734284) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3424567) (lf 1153055656434892842) (lf 3424567) (lf 3424567))) (node (node (lf 1302559) (lf 1008916274136809512) (lf 1302559) (lf 1302559)) (node (lf 8634004080183119200394) (lf 950352990869733412) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9224444023324234301610) (lf 7674701296663068655630) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3342703) (lf 7674728344649111994430) (lf 3342703) (lf 3342703))) (node (node (lf 59926403964941) (lf 900822184887795766) (lf 59926403964941) (lf 59926403964941)) (node (lf 123709085573325) (lf 7010402333927667777544) (lf 123709085573325) (lf 123709085573325)) (node (lf 141303419347177) (lf 140748629737510) (lf 141303419347177) (lf 141303419347177)) (lf 1080971124496269356))) (node (node (node (lf 882795696851320965) (lf 131954482577520) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 11437512784544503480342) (lf 1080973869248479296) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 8389402717) (lf 1071934784021839884) (lf 8389402717) (lf 8389402717)) (node (lf 9445881518900173848766) (lf 9002947946860493013028) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 14295408787) (lf 7822347315643144585246) (lf 14295408787) (lf 14295408787)) (node (lf 117111747289221) (lf 9372026966613175435342) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676901) (lf 114361826410508) (lf 15906676901) (lf 15906676901)) (node (lf 3227973) (lf 8560172052492199690288) (lf 3227973) (lf 3227973))) (node (node (lf 303139) (lf 918828887084285996) (lf 303139) (lf 303139)) (node (lf 130306960662733) (lf 950357389318963242) (lf 130306960662733) (lf 130306960662733)) (node (lf 1080994218402152620) (lf 8707601874500905631764) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3506557) (lf 8781713142954398154832) (lf 3506557) (lf 3506557))) (node (node (lf 846773498580123812) (lf 927851479636181046) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1728707) (lf 140748226887688) (lf 1728707) (lf 1728707)) (node (lf 7852679219) (lf 936846589766008882) (lf 7852679219) (lf 7852679219)) (lf 13087244342))) (node (node (node (lf 9740205152082650513412) (lf 774706000950558750) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 138001260109995) (lf 116556554731584) (lf 138001260109995) (lf 138001260109995)) (node (lf 2089183) (lf 93469226123276) (lf 2089183) (lf 2089183)) (node (lf 3293453) (lf 8560090982201348735014) (lf 3293453) (lf 3293453))) (node (node (lf 10805764233) (lf 837764092583575592) (lf 10805764233) (lf 10805764233)) (node (lf 1646665) (lf 950373879711924232) (lf 1646665) (lf 1646665)) (node (lf 16577781927) (lf 1071971067906097164) (lf 16577781927) (lf 16577781927)) (node (lf 3424597) (lf 855787295239290930) (lf 3424597) (lf 3424597))) (node (node (lf 10847144912192706764834) (lf 954857684640202796) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 114912858300559) (lf 950363986925699122) (lf 114912858300559) (lf 114912858300559)) (node (lf 17114734831) (lf 1153018271562596372) (lf 17114734831) (lf 17114734831)) (lf 107212987432990)) (node (node (lf 12819194023) (lf 1008922871206674486) (lf 12819194023) (lf 12819194023)) (node (lf 729159) (lf 8560036922513145774088) (lf 729159) (lf 729159)) (node (lf 8523800679) (lf 1098992669026058320) (lf 8523800679) (lf 8523800679)) (lf 107214866972730)))) (node (node (node (node (lf 1335429) (lf 109964250021960) (lf 1335429) (lf 1335429)) (node (lf 7583703085) (lf 8855337977568157040698) (lf 7583703085) (lf 7583703085)) (node (lf 6510288981) (lf 1062952875280138248) (lf 6510288981) (lf 6510288981)) (node (lf 8523833403) (lf 8560054952304818077732) (lf 8523833403) (lf 8523833403))) (node (node (lf 9961593097067773902854) (lf 1144001175226859550) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 12819325087) (lf 9371900862525073948744) (lf 12819325087) (lf 12819325087)) (node (lf 1876163) (lf 140748494503948) (lf 1876163) (lf 1876163)) (node (lf 3326247) (lf 855787294702420010) (lf 3326247) (lf 3326247))) (node (node (lf 12684894363) (lf 927843783054671912) (lf 12684894363) (lf 12684894363)) (node (lf 936859236700815496) (lf 122606285127700) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7315742763) (lf 7674593210272011567118) (lf 7315742763) (lf 7315742763)) (node (lf 3211625) (lf 1062963873886077008) (lf 3211625) (lf 3211625))) (node (node (lf 12550774955) (lf 9371873825534146887724) (lf 12550774955) (lf 12550774955)) (node (lf 7583965263) (lf 792708304429219848) (lf 7583965263) (lf 7583965263)) (node (lf 13577312605488510795824) (lf 792723705108496420) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 123158389325864))) (node (node (node (lf 1409392645) (lf 1080980469741125716) (lf 1409392645) (lf 1409392645)) (node (lf 3422855189) (lf 954865383906115642) (lf 3422855189) (lf 3422855189)) (node (lf 2056415) (lf 1153051256106614792) (lf 2056415) (lf 2056415)) (node (lf 14093884494345342271550) (lf 936852087592583204) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 5436219405) (lf 7527172388865490616350) (lf 5436219405) (lf 5436219405)) (node (lf 1613893) (lf 1008918475039309900) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 936845484885409804) (lf 7047258181) (lf 7047258181)) (node (lf 3506491) (lf 8707664940288851722288) (lf 3506491) (lf 3506491))) (node (node (lf 10551960982613777367054) (lf 1144026463994478632) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 44535388872717) (lf 116011094540324) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129722466349) (lf 8781587005880947834894) (lf 62129722466349) (lf 62129722466349)) (node (lf 3457393) (lf 1153035866567475262) (lf 3457393) (lf 3457393))) (node (node (lf 59926403915789) (lf 1008908577555300406) (lf 59926403915789) (lf 59926403915789)) (node (lf 132506252353743) (lf 6124985639985762959368) (lf 132506252353743) (lf 132506252353743)) (node (lf 141303419347121) (lf 1062942981286101034) (lf 141303419347121) (lf 141303419347121)) (lf 10939269174))) (node (node (node (lf 9597689991) (lf 139651063988348) (lf 9597689991) (lf 9597689991)) (node (lf 11585104751532957909034) (lf 954875276826345536) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15101305045) (lf 738671705165299724) (lf 15101305045) (lf 15101305045)) (node (lf 17248952545) (lf 1153049058962374692) (lf 17248952545) (lf 17248952545))) (node (node (lf 14295408773) (lf 9371873817837565493278) (lf 14295408773) (lf 14295408773)) (node (lf 8412670170696942895236) (lf 9371954912317672259668) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9003074085041038983332) (lf 134153036005388) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3342667) (lf 8781587024572645507120) (lf 3342667) (lf 3342667))) (node (node (lf 1351843) (lf 1080958476085542956) (lf 1351843) (lf 1351843)) (node (lf 1062963875027697860) (lf 1044951123436044330) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1080994217999302828) (lf 8560036929110215540756) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 3408255) (lf 1153055658985029712) (lf 3408255) (lf 3408255))) (node (node (lf 1062952877763674276) (lf 109959484866614) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 64327135043605) (lf 846766899026231304) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846348531) (lf 104466222415934) (lf 16846348531) (lf 16846348531)) (lf 107214866481210))) (node (node (node (lf 1138699) (lf 7527046288075924013086) (lf 1138699) (lf 1138699)) (node (lf 9224227824150619963546) (lf 1144037459110920256) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12986944728738600517712) (lf 107762877497356) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3375377) (lf 1062952877293404198) (lf 3375377) (lf 3375377))) (node (node (lf 1319061) (lf 954857684640038952) (lf 1319061) (lf 1319061)) (node (lf 57729796874249) (lf 140752454746120) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129453998121) (lf 140753058463756) (lf 62129453998121) (lf 62129453998121)) (node (lf 3359063) (lf 9002866889763781591090) (lf 3359063) (lf 3359063))) (node (node (lf 126455045701766) (lf 1144008871808335916) (lf 126455045701766) (lf 126455045701766)) (node (lf 131405532717199) (lf 140752455090226) (lf 131405532717199) (lf 131405532717199)) (node (lf 140203773452495) (lf 855787293226024980) (lf 140203773452495) (lf 140203773452495)) (lf 954852741804097566)) (node (node (lf 16040583339) (lf 1080987063388209206) (lf 16040583339) (lf 16040583339)) (node (lf 679959) (lf 7674611221371986198536) (lf 679959) (lf 679959)) (node (lf 2023655) (lf 140753058922600) (lf 2023655) (lf 2023655)) (lf 112161125400640)))) (node (node (node (node (lf 1335431) (lf 112161125793868) (lf 1335431) (lf 1335431)) (node (lf 7583834161) (lf 7822338323837052616762) (lf 7583834161) (lf 7583834161)) (node (lf 1007709) (lf 7674701293364533772296) (lf 1007709) (lf 1007709)) (node (lf 16846315707) (lf 6567833613938326896676) (lf 16846315707) (lf 16846315707))) (node (node (lf 10671480967) (lf 8264979101420431556638) (lf 10671480967) (lf 10671480967)) (node (lf 139650796044446) (lf 1080973870054113352) (lf 139650796044446) (lf 139650796044446)) (node (lf 1892547) (lf 1098969576328445964) (lf 1892547) (lf 1892547)) (node (lf 3309867) (lf 140750106214442) (lf 3309867) (lf 3309867))) (node (node (lf 14832607393) (lf 112155286831144) (lf 14832607393) (lf 14832607393)) (node (lf 1663051) (lf 1062965520469164052) (lf 1663051) (lf 1663051)) (node (lf 16846266603) (lf 846773496498749454) (lf 16846266603) (lf 16846266603)) (node (lf 3178861) (lf 1062977068025610344) (lf 3178861) (lf 3178861))) (node (node (lf 15772115115) (lf 9371900847131911159852) (lf 15772115115) (lf 15772115115)) (node (lf 62128917192781) (lf 882780298318807048) (lf 62128917192781) (lf 62128917192781)) (node (lf 141303419363565) (lf 936838893184614436) (lf 141303419363565) (lf 141303419363565)) (lf 107213926875180))) (node (node (node (lf 4630683653) (lf 1144030866671910996) (lf 4630683653) (lf 4630683653)) (node (lf 169328146415636) (lf 9371954898024021098554) (lf 169328146415636) (lf 169328146415636)) (node (lf 1728667) (lf 738668406630367244) (lf 1728667) (lf 1728667)) (node (lf 141304358985919) (lf 1098981674178215972) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 10134659219) (lf 8855337962174994251806) (lf 10134659219) (lf 10134659219)) (node (lf 97926681115943859833552900) (lf 1144026463994871884) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564549) (lf 103366038798348) (lf 7852564549) (lf 7852564549)) (node (lf 3408193) (lf 882808892869345328) (lf 3408193) (lf 3408193))) (node (node (lf 8191075032088930599054) (lf 116556554731560) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 100344827885064449117683724) (lf 1044957720103157796) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132507057873101) (lf 103364831641620) (lf 132507057873101) (lf 132507057873101)) (node (lf 3449251) (lf 1153055657777070142) (lf 3449251) (lf 3449251))) (node (node (lf 130304007577771) (lf 109955995140150) (lf 130304007577771) (lf 130304007577771)) (node (lf 132506252353737) (lf 9002677715489687502856) (lf 132506252353737) (lf 132506252353737)) (node (lf 132506789224625) (lf 855780696961564720) (lf 132506789224625) (lf 132506789224625)) (lf 113262784528438))) (node (node (node (lf 10134610055) (lf 86865713889310) (lf 10134610055) (lf 10134610055)) (node (lf 105016045559979) (lf 1144026463994478656) (lf 105016045559979) (lf 105016045559979)) (node (lf 1810645) (lf 103364025286668) (lf 1810645) (lf 1810645)) (node (lf 3252619) (lf 1153055656032239652) (lf 3252619) (lf 3252619))) (node (node (lf 1237139) (lf 9371900839435329765406) (lf 1237139) (lf 1237139)) (node (lf 6912811079) (lf 1080987064193646688) (lf 6912811079) (lf 6912811079)) (node (lf 7449927719) (lf 1062953972912341004) (lf 7449927719) (lf 7449927719)) (node (lf 3490125) (lf 8781695110963702595632) (lf 3490125) (lf 3490125))) (node (node (lf 1351717) (lf 7600896322462261133356) (lf 1351717) (lf 1351717)) (node (lf 1695823) (lf 140752455024682) (lf 1695823) (lf 1695823)) (node (lf 13503521126143666995278) (lf 8707628896098669903892) (lf 13503521126143666995278) (lf 13503521126143666995278)) (node (lf 3539327) (lf 1153055660864077932) (lf 3539327) (lf 3539327))) (node (node (lf 11879669903) (lf 1080976068271767606) (lf 11879669903) (lf 11879669903)) (node (lf 102762974726246480931749908) (lf 8707601867903835865096) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2007157) (lf 17181409440) (lf 2007157) (lf 2007157)) (lf 918841538850160698))) (node (node (node (lf 5033517067) (lf 8855211861385427648542) (lf 5033517067) (lf 5033517067)) (node (lf 12685099180) (lf 7822338331533634011208) (lf 12685099180) (lf 12685099180)) (node (lf 141302345375905) (lf 134151156957196) (lf 141302345375905) (lf 141302345375905)) (node (lf 3408159) (lf 9002947947960004640806) (lf 3408159) (lf 3408159))) (node (node (lf 1269787) (lf 1144008871808172072) (lf 1269787) (lf 1269787)) (node (lf 99135754527527676485861384) (lf 116009885581324) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 13282128667113555558440) (lf 140753863868428) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3318163) (lf 1153051258925187122) (lf 3318163) (lf 3318163))) (node (node (lf 26940786663433) (lf 8855337969871575646252) (lf 26940786663433) (lf 26940786663433)) (node (lf 8781650092566125265038) (lf 140752455237700) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9372026984762366017742) (lf 140750106034196) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 1080953531370700830)) (node (node (lf 16040583311) (lf 1144046255204073526) (lf 16040583311) (lf 16040583311)) (node (lf 974871) (lf 7231916385199915925512) (lf 974871) (lf 974871)) (node (lf 2023669) (lf 6272640672762163413028) (lf 2023669) (lf 2023669)) (lf 116559171977280)))) (node (node (node (node (lf 1597579) (lf 954876383787122766) (lf 1597579) (lf 1597579)) (node (lf 1466419) (lf 9371864826031473524794) (lf 1466419) (lf 1466419)) (node (lf 1007643) (lf 8560226073697495678984) (lf 1007643) (lf 1007643)) (node (lf 1711436586065756268) (lf 8707655926492527198244) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1006739465) (lf 900806791725056030) (lf 1006739465) (lf 1006739465)) (node (lf 175926223028272) (lf 8855365009061525962828) (lf 175926223028272) (lf 175926223028272)) (node (lf 1925283) (lf 103365501861900) (lf 1925283) (lf 1925283)) (node (lf 3391797) (lf 1153049059365027882) (lf 3391797) (lf 3391797))) (node (node (lf 990895282853200020) (lf 131948912050216) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 15772262603) (lf 122608298491966) (lf 15772262603) (lf 15772262603)) (node (lf 16040943819) (lf 1153018271159943182) (lf 16040943819) (lf 16040943819)) (node (lf 3342701) (lf 1099008064067895404) (lf 3342701) (lf 3342701))) (node (node (lf 26941055131661) (lf 1080958476891324460) (lf 26941055131661) (lf 26941055131661)) (node (lf 6510223433) (lf 140746615259144) (lf 6510223433) (lf 6510223433)) (node (lf 132507192074417) (lf 140748495519780) (lf 132507192074417) (lf 132507192074417)) (lf 927848737165393964))) (node (node (node (lf 13221568645) (lf 123158389555296) (lf 13221568645) (lf 13221568645)) (node (lf 34638307680295) (lf 918844280247222336) (lf 34638307680295) (lf 34638307680295)) (node (lf 9224371956932425629850) (lf 103363622584332) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 140204310388927) (lf 7674728330355460833316) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 7748434236364146507923) (lf 8265060166213724373022) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 125908377215173) (lf 8855446074954330406990) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638241477) (lf 1062947375842476044) (lf 15638241477) (lf 15638241477)) (node (lf 3522881) (lf 1071960077219250224) (lf 3522881) (lf 3522881))) (node (node (lf 1319071) (lf 1144037459110920232) (lf 1319071) (lf 1319071)) (node (lf 130306155323595) (lf 1004399485067329574) (lf 130306155323595) (lf 130306155323595)) (node (lf 132507057823917) (lf 6493992585651732906004) (lf 132507057823917) (lf 132507057823917)) (node (lf 3391869) (lf 8707908152260916215888) (lf 3391869) (lf 3391869))) (node (node (lf 103915728511141) (lf 123151745286198) (lf 103915728511141) (lf 103915728511141)) (node (lf 1080987069898670280) (lf 792721504474628104) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 8892402629997261095088) (lf 1098975076840013872) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 123158389325878))) (node (node (node (lf 13356032135) (lf 1008893184392364062) (lf 13356032135) (lf 13356032135)) (node (lf 138001394393267) (lf 113258019799104) (lf 138001394393267) (lf 138001394393267)) (node (lf 1040479) (lf 1062930883167813644) (lf 1040479) (lf 1040479)) (node (lf 3293449) (lf 7674638259462424887334) (lf 3293449) (lf 3293449))) (node (node (lf 10671546503) (lf 1080950780309930014) (lf 10671546503) (lf 10671546503)) (node (lf 15503843527) (lf 1004392885984198664) (lf 15503843527) (lf 15503843527)) (node (lf 15638257831) (lf 1098986069003108364) (lf 15638257831) (lf 15638257831)) (node (lf 3490127) (lf 9003074054247129382960) (lf 3490127) (lf 3490127))) (node (node (lf 125355869642914) (lf 9371783753541599313964) (lf 125355869642914) (lf 125355869642914)) (node (lf 100949364644900102929465358) (lf 1062965522348212272) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194347) (lf 7674638249566820237332) (lf 16175194347) (lf 16175194347)) (lf 107212987351070)) (node (node (lf 16040468647) (lf 1008919572671742006) (lf 16040468647) (lf 16040468647)) (node (lf 1098999269653364884) (lf 6494001586253917896712) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16443547861) (lf 1098982773421408318) (lf 16443547861) (lf 16443547861)) (lf 1008913531397734458))) (node (node (node (lf 11476885643) (lf 86865714003998) (lf 11476885643) (lf 11476885643)) (node (lf 69823350956091) (lf 7822347338732888768584) (lf 69823350956091) (lf 69823350956091)) (node (lf 1153045214564843680) (lf 792723697592205324) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3178789) (lf 1153049059096592422) (lf 3178789) (lf 3178789))) (node (node (lf 1269899) (lf 112155286749224) (lf 1269899) (lf 1269899)) (node (lf 128107132035271) (lf 116010422517772) (lf 128107132035271) (lf 128107132035271)) (node (lf 132506789404873) (lf 801728704132038670) (lf 132506789404873) (lf 132506789404873)) (node (lf 3473761) (lf 1098982775300456510) (lf 3473761) (lf 3473761))) (node (node (lf 57727649128485) (lf 8265060173910305767468) (lf 57727649128485) (lf 57727649128485)) (node (lf 53331750412365) (lf 140753462091886) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856946225) (lf 8560226080294565445652) (lf 62129856946225) (lf 62129856946225)) (lf 1144003926154002462)) (node (node (lf 1071961176731369614) (lf 927843783054721082) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 1728663) (lf 1153018270757289992) (lf 1728663) (lf 1728663)) (node (lf 17248985321) (lf 8560036937906308562980) (lf 17248985321) (lf 17248985321)) (lf 131952334995520))))) (node (node (node (node (node (lf 1106053) (lf 139651063988288) (lf 1106053) (lf 1106053)) (node (lf 3288703017) (lf 1144016568389730362) (lf 3288703017) (lf 3288703017)) (node (lf 1630359) (lf 882808890184990728) (lf 1630359) (lf 1630359)) (node (lf 2056315) (lf 6567806592340562624548) (lf 2056315) (lf 2056315))) (node (node (lf 1171471) (lf 1008893184392478750) (lf 1171471) (lf 1171471)) (node (lf 69823216705591) (lf 8265096218100487585864) (lf 69823216705591) (lf 69823216705591)) (node (lf 1892581) (lf 1044925280483049484) (lf 1892581) (lf 1892581)) (node (lf 3162407) (lf 1153018273038991402) (lf 3162407) (lf 3162407))) (node (node (lf 12550627475) (lf 8321941544) (lf 12550627475) (lf 12550627475)) (node (lf 128106595131529) (lf 17181696012) (lf 128106595131529) (lf 128106595131529)) (node (lf 1080992019110461640) (lf 846766899428884494) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3195235) (lf 1098986073835339844) (lf 3195235) (lf 3195235))) (node (node (lf 10994736881380184383522) (lf 8265069181109560524844) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 5436465225) (lf 87970057125896) (lf 5436465225) (lf 5436465225)) (node (lf 62129722695729) (lf 1153055654958497812) (lf 62129722695729) (lf 62129722695729)) (lf 4496736296))) (node (node (node (lf 872488965) (lf 1144027568137027662) (lf 872488965) (lf 872488965)) (node (lf 133052920774802) (lf 9371873833230728282170) (lf 133052920774802) (lf 133052920774802)) (node (lf 2056413) (lf 8707908112678497615880) (lf 2056413) (lf 2056413)) (node (lf 14093884496544902529118) (lf 8707664933691781955620) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 5436219407) (lf 1080950779504230430) (lf 5436219407) (lf 5436219407)) (node (lf 1614019) (lf 954875279510765644) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 140748897206284) (lf 1876069) (lf 1876069)) (node (lf 3506487) (lf 7231925414389403238448) (lf 3506487) (lf 3506487))) (node (node (lf 10551960965571011592206) (lf 927853678659469352) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1679437) (lf 1004396186398179364) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 1153025967741452302) (lf 1941613) (lf 1941613)) (node (lf 3375473) (lf 8707800055974254477374) (lf 3375473) (lf 3375473))) (node (node (lf 26941055082509) (lf 918836583665713206) (lf 26941055082509) (lf 26941055082509)) (node (lf 132505178595533) (lf 7674485120582419595272) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507057856721) (lf 792727003643379754) (lf 132507057856721) (lf 132507057856721)) (lf 1144021519279570988))) (node (node (node (lf 1006706695) (lf 1144046257687216240) (lf 1006706695) (lf 1006706695)) (node (lf 1531963) (lf 109959484866624) (lf 1531963) (lf 1531963)) (node (lf 6241820749) (lf 1098956382188716044) (lf 6241820749) (lf 6241820749)) (node (lf 9408965512754617893054) (lf 1153035864822644772) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 14295408787) (lf 8265069173412979130398) (lf 14295408787) (lf 14295408787)) (node (lf 8412670172896167502018) (lf 1144027563506499662) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443547845) (lf 127555966140428) (lf 16443547845) (lf 16443547845)) (node (lf 3293509) (lf 9002893910262034235440) (lf 3293509) (lf 3293509))) (node (node (lf 319523) (lf 927836086473244716) (lf 319523) (lf 319523)) (node (lf 130306960629957) (lf 116011094589482) (lf 130306960629957) (lf 130306960629957)) (node (lf 8855504637150434525356) (lf 1153011674492731412) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3539325) (lf 1153051260938453072) (lf 3539325) (lf 3539325))) (node (node (lf 8707709976289488486564) (lf 954873077803057206) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1990867) (lf 6125057697579801018376) (lf 1990867) (lf 1990867)) (node (lf 16577896691) (lf 1044932980823097394) (lf 16577896691) (lf 16577896691)) (lf 139648916504630))) (node (node (node (lf 13490004103) (lf 6862963501421172195358) (lf 13490004103) (lf 13490004103)) (node (lf 7010609527555859234970) (lf 1144030862041055296) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1826975) (lf 96767761055756) (lf 1826975) (lf 1826975)) (node (lf 3326221) (lf 1153019372282200102) (lf 3326221) (lf 3326221))) (node (node (lf 1319063) (lf 94562295316520) (lf 1319063) (lf 1319063)) (node (lf 57729796874309) (lf 1004417075240370184) (lf 57729796874309) (lf 57729796874309)) (node (lf 15503777959) (lf 1098992666072973324) (lf 15503777959) (lf 15503777959)) (node (lf 3473749) (lf 936852088532107314) (lf 3473749) (lf 3473749))) (node (node (lf 10847144904496058220550) (lf 1008900880973955116) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 131405666967751) (lf 950367285460631602) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175194319) (lf 846774596413046804) (lf 16175194319) (lf 16175194319)) (lf 900827138461597726)) (node (node (lf 11476983951) (lf 1080980466318344246) (lf 11476983951) (lf 11476983951)) (node (lf 974937) (lf 8781397851398063046664) (lf 974937) (lf 974937)) (node (lf 8523800631) (lf 140751448309840) (lf 8523800631) (lf 8523800631)) (lf 1144016570873266234)))) (node (node (node (node (lf 1597573) (lf 1008918477656555596) (lf 1597573) (lf 1597573)) (node (lf 4362477609) (lf 900822188377571386) (lf 4362477609) (lf 4362477609)) (node (lf 5973385289) (lf 1071960074534895624) (lf 5973385289) (lf 5973385289)) (node (lf 17114816755) (lf 8707628904894762926116) (lf 17114816755) (lf 17114816755))) (node (node (lf 10671480971) (lf 837756396404949022) (lf 10671480971) (lf 10671480971)) (node (lf 17114325179) (lf 8855446071655795523656) (lf 17114325179) (lf 17114325179)) (node (lf 1876131) (lf 801731996492808204) (lf 1876131) (lf 1876131)) (node (lf 3162411) (lf 936852087995236394) (lf 3162411) (lf 3162411))) (node (node (lf 12684845205) (lf 1008908577555300392) (lf 12684845205) (lf 12684845205)) (node (lf 1044945627757707400) (lf 950352989795991572) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7449960491) (lf 846770197963816974) (lf 7449960491) (lf 7449960491)) (node (lf 3228009) (lf 1071971073140834384) (lf 3228009) (lf 3228009))) (node (node (lf 11611234443) (lf 8265096202707324796972) (lf 11611234443) (lf 11611234443)) (node (lf 53331750395977) (lf 801715503818178568) (lf 53331750395977) (lf 53331750395977)) (node (lf 13577312605488242360368) (lf 801730904363253796) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 13087244328))) (node (node (node (lf 2483134469) (lf 116559172304980) (lf 2483134469) (lf 2483134469)) (node (lf 7852154917) (lf 9371900854828492554298) (lf 7852154917) (lf 7852154917)) (node (lf 1826971) (lf 1153052355618258952) (lf 1826971) (lf 1826971)) (node (lf 115457101795695841518534718) (lf 1044938478649671716) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 5436219401) (lf 7600959365160463040542) (lf 5436219401) (lf 5436219401)) (node (lf 46734412161093) (lf 9371954907919625748556) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258149) (lf 1062946276330831884) (lf 7047258149) (lf 7047258149)) (node (lf 3522875) (lf 9002812845468741419056) (lf 3522875) (lf 3522875))) (node (node (lf 86441664369572064459407374) (lf 1008919572671741992) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 59928820162573) (lf 122608164306980) (lf 59928820162573) (lf 59928820162573)) (node (lf 68726792429645) (lf 1153035863346249742) (lf 68726792429645) (lf 68726792429645)) (node (lf 3482023) (lf 1153049060707205182) (lf 3482023) (lf 3482023))) (node (node (lf 11068532859376786292772) (lf 1080966172666970166) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 123709085556937) (lf 6493920521460625080328) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507057660081) (lf 1098971778305130538) (lf 132507057660081) (lf 132507057660081)) (lf 13086752822))) (node (node (node (lf 10134560903) (lf 774706000279437342) (lf 10134560903) (lf 10134560903)) (node (lf 11585104751532957909018) (lf 1008918473160097856) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101305037) (lf 747678904554258444) (lf 15101305037) (lf 15101305037)) (node (lf 141304291786976) (lf 9003074047650059616292) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 14295408773) (lf 8265096195010743402526) (lf 14295408773) (lf 14295408773)) (node (lf 8412670172895966150788) (lf 1080980467123880020) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892455) (lf 17181409292) (lf 1892455) (lf 1892455)) (node (lf 3375437) (lf 9002947953457562779696) (lf 3375437) (lf 3375437))) (node (node (lf 1368227) (lf 94566321930284) (lf 1368227) (lf 1368227)) (node (lf 1062970472298815690) (lf 1062972119015325738) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1957999) (lf 6494019607249497178132) (lf 1957999) (lf 1957999)) (node (lf 3441023) (lf 8781713156148537688168) (lf 3441023) (lf 3441023))) (node (node (lf 1062952877965025444) (lf 1144024264971190326) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 102762974726248130400632900) (lf 7231862342004387381256) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577880243) (lf 114361827065936) (lf 16577880243) (lf 16577880243)) (lf 900822190994817082))) (node (node (node (lf 1006739467) (lf 7600833264370896437278) (lf 1006739467) (lf 1006739467)) (node (lf 9224218816401005428890) (lf 131949717749824) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1585320401457348696) (lf 127554087092236) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3457297) (lf 140750106181670) (lf 3457297) (lf 3457297))) (node (node (lf 1220745) (lf 1008900880973791272) (lf 1220745) (lf 1220745)) (node (lf 99135754527527676485877828) (lf 116008409006092) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 13282160193960349040712) (lf 1099008059235991564) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3424599) (lf 1153025970157371442) (lf 3424599) (lf 3424599))) (node (node (lf 26940786663461) (lf 7527172396562072010796) (lf 26940786663461) (lf 26940786663461)) (node (lf 8781650092566125297862) (lf 116012436914256) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17114718439) (lf 936852086518841364) (lf 17114718439) (lf 17114718439)) (lf 954870333990141982)) (node (node (lf 16040419471) (lf 123153624596534) (lf 16040419471) (lf 16040419471)) (node (lf 778263) (lf 1153014972222357512) (lf 778263) (lf 778263)) (node (lf 17114783987) (lf 1071986464424575084) (lf 17114783987) (lf 17114783987)) (lf 112163272884288)))) (node (node (node (node (lf 1597575) (lf 112163273277516) (lf 1597575) (lf 1597575)) (node (lf 11216124835161333661736) (lf 8265060181606887161914) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 761883) (lf 1153025967338799112) (lf 761883) (lf 761883)) (node (lf 16846250171) (lf 846773497975144484) (lf 16846250171) (lf 16846250171))) (node (node (lf 13892706439) (lf 8855274911780210950174) (lf 13892706439) (lf 13892706439)) (node (lf 175926223028272) (lf 9372026963314640552008) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892515) (lf 140748628738060) (lf 1892515) (lf 1892515)) (node (lf 3326251) (lf 1153029268155433002) (lf 3326251) (lf 3326251))) (node (node (lf 14832607381) (lf 113254932676648) (lf 14832607381) (lf 14832607381)) (node (lf 5302231115) (lf 140752454844436) (lf 5302231115) (lf 5302231115)) (node (lf 15906726091) (lf 7674638246268285353998) (lf 15906726091) (lf 15906726091)) (node (lf 3195245) (lf 1071984267280367720) (lf 3195245) (lf 3195245))) (node (node (lf 8633913990596238000266) (lf 8855446056262632734764) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 6510223437) (lf 936823494652559368) (lf 6510223437) (lf 6510223437)) (node (lf 132507192107217) (lf 1044925284241702948) (lf 132507192107217) (lf 132507192107217)) (lf 94568939257900))) (node (node (node (lf 4630814725) (lf 1080987066810892384) (lf 4630814725) (lf 4630814725)) (node (lf 169332575715364) (lf 1080966173472718906) (lf 169332575715364) (lf 169332575715364)) (node (lf 2056395) (lf 747675606019325964) (lf 2056395) (lf 2056395)) (node (lf 141304358953151) (lf 140750106165284) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 12013707411) (lf 900806795214782494) (lf 12013707411) (lf 12013707411)) (node (lf 117111747322053) (lf 8855392031758801862734) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852564517) (lf 882803388063301644) (lf 7852564517) (lf 7852564517)) (node (lf 3440961) (lf 936852088397889584) (lf 3440961) (lf 3440961))) (node (node (lf 8191210140627843104918) (lf 1144030862041055272) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 100344827939109294114947084) (lf 1062972118612672548) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507057873069) (lf 936836693356052500) (lf 132507057873069) (lf 132507057873069)) (node (lf 3187075) (lf 9002947964452679057476) (lf 3187075) (lf 3187075))) (node (node (lf 103915460059301) (lf 112155286831158) (lf 103915460059301) (lf 103915460059301)) (node (lf 1008921229322191048) (lf 1153002877594271752) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 141303419117745) (lf 1044931881311469616) (lf 141303419117745) (lf 141303419117745)) (lf 116559171977270))) (node (node (node (lf 11208351879) (lf 900806791724859422) (lf 11208351879) (lf 11208351879)) (node (lf 138001528627387) (lf 954876376337989696) (lf 138001528627387) (lf 138001528627387)) (node (lf 1810637) (lf 882786895388639244) (lf 1810637) (lf 1810637)) (node (lf 3350935) (lf 1153014974235623462) (lf 3350935) (lf 3350935))) (node (node (lf 1302679) (lf 8855446048566051340318) (lf 1302679) (lf 1302679)) (node (lf 13893181639) (lf 9372026976508780085344) (lf 13893181639) (lf 13893181639)) (node (lf 16040927463) (lf 1071961172301299724) (lf 16040927463) (lf 16040927463)) (node (lf 3539277) (lf 9003056039848619868208) (lf 3539277) (lf 3539277))) (node (node (lf 3020234789) (lf 8264979109117012951084) (lf 3020234789) (lf 3020234789)) (node (lf 61028331806735) (lf 116011094638640) (lf 61028331806735) (lf 61028331806735)) (node (lf 13503584176538450182222) (lf 1153014973027663892) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 774708756708950046)) (node (node (lf 16040468651) (lf 112158508154934) (lf 16040468651) (lf 16040468651)) (node (lf 134704470204565) (lf 8781388844198808289288) (lf 134704470204565) (lf 134704470204565)) (node (lf 7852679253) (lf 1044939577892864062) (lf 7852679253) (lf 7852679253)) (lf 954865386523361338))) (node (node (node (lf 10403045515) (lf 774706005648179230) (lf 10403045515) (lf 10403045515)) (node (lf 1564735) (lf 8265060189303468556360) (lf 1564735) (lf 1564735)) (node (lf 1153045214564942032) (lf 17181179916) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3473695) (lf 1153035864956862502) (lf 3473695) (lf 3473695))) (node (node (lf 3959676955) (lf 102258474139688) (lf 3959676955) (lf 3959676955)) (node (lf 114912455614661) (lf 122606955347980) (lf 114912455614661) (lf 114912455614661)) (node (lf 13282160193960348811304) (lf 738678309348737038) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3375457) (lf 1153055656971763762) (lf 3375457) (lf 3375457))) (node (node (lf 57727649128487) (lf 900814491796176940) (lf 57727649128487) (lf 57727649128487)) (node (lf 8781650092016033906830) (lf 140752455336016) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1974385) (lf 7674701299961603538964) (lf 1974385) (lf 1974385)) (lf 1080971123556745246)) (node (node (lf 855780697633505422) (lf 139646433460278) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 103367511432038938879508502) (lf 7674638242969750470664) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 17249001705) (lf 6494001601647080685604) (lf 17249001705) (lf 17249001705)) (lf 116561319460928)))) (node (node (node (node (lf 1335443) (lf 1008919577168183374) (lf 1335443) (lf 1335443)) (node (lf 3959873587) (lf 7822347331036307374138) (lf 3959873587) (lf 3959873587)) (node (lf 104576584825608356753915930) (lf 8707800026287440527368) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1711436586065756252) (lf 9002803831672416895012) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 3288457229) (lf 918821190502973470) (lf 3288457229) (lf 3288457229)) (node (lf 175926223028272) (lf 927853681746493516) (lf 175926223028272) (lf 175926223028272)) (node (lf 1990851) (lf 936842186350477324) (lf 1990851) (lf 1990851)) (node (lf 3424565) (lf 9003074050948594499626) (lf 3424565) (lf 3424565))) (node (node (lf 120958896832666) (lf 8322023464) (lf 120958896832666) (lf 120958896832666)) (node (lf 13758980235) (lf 17181597856) (lf 13758980235) (lf 13758980235)) (node (lf 16040943787) (lf 936852086116188174) (lf 16040943787) (lf 16040943787)) (node (lf 3162479) (lf 140753327587436) (lf 3162479) (lf 3162479))) (node (node (lf 59926672416811) (lf 9372026947921477763116) (lf 59926672416811) (lf 59926672416811)) (node (lf 7583965257) (lf 720654014831771656) (lf 7583965257) (lf 7583965257)) (node (lf 141303419363537) (lf 801732003874881574) (lf 141303419363537) (lf 141303419363537)) (lf 954857689941966892))) (node (node (node (lf 11074183301) (lf 1144037461594194016) (lf 11074183301) (lf 11074183301)) (node (lf 11437260579116744491030) (lf 927851479636181056) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1810525) (lf 855761998686830604) (lf 1810525) (lf 1810525)) (node (lf 9445881521099734106334) (lf 1153029267752779812) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1220629) (lf 8855355976573503766558) (lf 1220629) (lf 1220629)) (node (lf 117111478853765) (lf 1008919574550937678) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241445) (lf 140749434142732) (lf 15638241445) (lf 15638241445)) (node (lf 3547567) (lf 140750106263600) (lf 3547567) (lf 3547567))) (node (node (lf 15100813471) (lf 837764092583657516) (lf 15100813471) (lf 15100813471)) (node (lf 130305886871749) (lf 1044957720237375526) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057627309) (lf 846766899831537684) (lf 132507057627309) (lf 132507057627309)) (node (lf 3416479) (lf 8781695128555888640080) (lf 3416479) (lf 3416479))) (node (node (lf 130304007577765) (lf 131948912050230) (lf 130304007577765) (lf 130304007577765)) (node (lf 1080987069898653896) (lf 855771899257929736) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 9445818464107209818288) (lf 140749300826160) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 131952334995510))) (node (node (node (lf 7305658333200028598407) (lf 1080950779504033822) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 103916399583387) (lf 1144027563506122816) (lf 103916399583387) (lf 103916399583387)) (node (lf 778271) (lf 140747420631052) (lf 778271) (lf 778271)) (node (lf 3326217) (lf 8560081975002093977638) (lf 3326217) (lf 3326217))) (node (node (lf 10805764245) (lf 9372026940224896368670) (lf 10805764245) (lf 10805764245)) (node (lf 13893165191) (lf 1004393985495842824) (lf 13893165191) (lf 13893165191)) (node (lf 16577847527) (lf 140750642249740) (lf 16577847527) (lf 16577847527)) (node (lf 3539279) (lf 1153051258790969392) (lf 3539279) (lf 3539279))) (node (node (lf 125355399856260) (lf 900814488306450476) (lf 125355399856260) (lf 125355399856260)) (node (lf 100949364644900102929432590) (lf 1098994319367241776) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507192058063) (lf 8560081965106489327636) (lf 132507192058063) (lf 132507192058063)) (lf 837759151492251678)) (node (node (lf 12819243151) (lf 1080977167783411766) (lf 12819243151) (lf 12819243151)) (node (lf 1098995421161226388) (lf 6567788562548890320904) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 134706416615636) (lf 140750240350270) (lf 134706416615636) (lf 134706416615636)) (lf 1080966176089964602))) (node (node (node (lf 13624500363) (lf 900806791724974110) (lf 13624500363) (lf 13624500363)) (node (lf 35738356211743) (lf 8265069196502723313736) (lf 35738356211743) (lf 35738356211743)) (node (lf 843877) (lf 801730896981164044) (lf 843877) (lf 843877)) (node (lf 3195173) (lf 6567833617236861780010) (lf 3195173) (lf 3195173))) (node (node (lf 1532059) (lf 113254932594728) (lf 1532059) (lf 1532059)) (node (lf 114912455614601) (lf 14161510412) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257865) (lf 855771899660582926) (lf 15638257865) (lf 15638257865)) (node (lf 3490145) (lf 140750240579646) (lf 3490145) (lf 3490145))) (node (node (lf 57727112224777) (lf 8855355984270085161004) (lf 57727112224777) (lf 57727112224777)) (node (lf 62127843434573) (lf 140753864646772) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856913489) (lf 9002947938064399990804) (lf 62129856913489) (lf 62129856913489)) (lf 1144021518340046878)) (node (node (lf 1071961176731336846) (lf 954865381221597242) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 1827015) (lf 7674647250169005228040) (lf 1827015) (lf 1827015)) (node (lf 2105589) (lf 8707610890496253411364) (lf 2105589) (lf 2105589)) (lf 131954482479168))))))
set_option maxRecDepth 524288 in
private def p29819 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cf439f874c9fab04a41fa86289fa70a3c32046dd8dba1cf22acc5eb08ca13ec25286110ab218fa7e2c84f1f8a239a7e8c08b01653f3e1e185dd0a3612927e5c2fb08153f2622285d51f8f09fc14d845f0d661ad43a5873f0ce61cf47b0841d0c3d3f1622f88e304fe0a6c35986b50d761d2c39f87010ce61cf437f8f611eba105c20e88ed0786032c22a83dd11e63efe2ea861e9f7b1c0433c4fbb85363e463398f8d8e961aca7bec6090c3d308e06b8f668a9b11842a64159806e0562610c45507b5307e22982b707b52ffe27384e508152e9e0a784e71f890176604805d17fe052c5e8822d174d2fb6260854a80fb01f421e4be3893215125e0c50f172d2ece02a840a972f01cc0c44ae788aa047a02ec14b17a201743998c2304663efc5d94ae586a619f2399c1530b96089a363c1530ba2089a340c6f50d8d08860b0867c8177054c245822680bb3ef40a58bd100ba302412c8b9680bb30240a58bd1016e2ecc0198fbd044202ec123805d028a2b945738f8d04b209745f6823318462f0460f8fbb0d261ccc34081590c0230747be817317c52f060e084c10bbe11541ed843d068e145c2a54ba7976604445e04b9797da06845cb468f85b6008a343c071010912de15183cd056501765fb814b17a212dc0b78be302a605f460e84dd02da016c02e801315ca2b9c7e38226896f2fdc0a986871f7a091c7c88bed096e05b40a58bd10926138c26e8c21183a12bc7e444b7848e015c3478ba70b9612dc6114f919f223ef27e4c15302962f440a2819b0a1e061c34987330d0205640198f5717651a3e0a98013044d12de0a58bd1096e05140cd8073030a1a4c39986810d1d3ef60a9814b17a2089411185cb016e308c1198bb28d0f2fdc0a58bd1028a1a1c39b867d1f7a1a3c7c6c14b17a212dc7c68c229f7b052c5e881a7172d3e360a58bd1095e3e32347c159005e2e5a343cbe317ee054c0a58bd11f92088c7e8814b17a2091c0a28fbd0d1e1a1c0c381850906000c0b34fc98d1e2fdc0a9814b17a202dc5d98fcb1f92052c5e88fcf1fa3066c7de4fcf848e052c5e88145030e3ef27e5c14b17a21a3c3438be317ee0514241816700063f2c1238fbd1f9b05140cd81849f97052c5e880b71766054c7e4c2250b9608cc6114fc78b9e102a7c0cf810a0d3f1602e816c9efb053c2e585f5044e004c05c816d09ce102a387c0411ef9194e399870e8213144c2a241078212041c01140058ca600127e1c4c50a893f06268858109e112d615184b5079a0ad21a3c347067e10f27cdc437069d057e0a684bf02bd1c762628657829a057a328c05908150b3e15382ce8b8b14340a4865083e713240aec14d02b9052e0a685c502be2e5c01281f3033223a460c814b181206dc0e18bed183e3f0403883311f3606222e2cb9703e606642628fc517da17145fb84bf183a307c2c38fc1094e23a460c814b0ca301c4198865083e717145fb814d02ba131460f8fc303e5194629987150ca21a3c0c442298cae1c720b0c7370d0d052e0a48bed0452052c5ff814902c22fb27e2c22903e53f0e0d58b969f1b180460e48e9829a010c265815e83e7307c2e28bf7029a3dec0ae8c19097e30745cb834d0b0e0cc44bf8f8d11d207cc2de4fc1983e17145fb85090a1a30845f681ef1f193ece19380848d173ecc34346558caa1a2a7dfc0ed17813ef67c88bec9f7714340c34fb98a863ede28a851708793ed608b843c845306dc6044161829a0584244848b181209641148019032d05860a681610012002c7c882290932065a7d9c6510e1613c27d1c071033a06122e2cfa30b893ec634486918e721a427d7c0ff04d53eb60a681609f570d4c3304fa9854e010c26582ca9f4f0a9c02184cb059905960a381649f4b053425f815c86a71cdc347434d86a610941a64fa3837a30227d0c2db06213e7e7bb81208ccb1bd43324f9d88aa0f727cdc68f0ca23e3a7ccc6630d8b1ccc36247058b9608a22e2c14d1ef630640ad815d007e2ecc5cb802500160a8c0a6848b094e12fc26284c9183a307c6118331079a0ad436086c50ca2195438286630b8a2fb403881a5010917160eb81d118422f8c28484d1028e12142e2822717fd056e0a6815a9ef705340218f7a9f2f1c647cac7330d013e4e291807f032d3e4612c8c0891d32f8c0bb88e89f1f198404247098caa1c242424f8d972e027c5d3454d889a11e22a4c549091215327c5c1490096059a7c4c74b0ce53e1e02484d302cd2f661e1840a97a705dc0b78bd2976b1184326847a97572eac5da822d17b12eae118822f17553e1607c81349f07118c7b94f8185f2102a7bfc26f0c2b185c30a84a49ed33da409d810300453df615383d7098e0b3a7bdc4cb02c1146e28e851b08793de6190843d0a360dda7bbc0fb01fa008a27cc6f909ef1cfc371447f89f211fc27b46dd8e7e1be2318c465081618c421e46598cb21b721f7c3f507de18a27bac46305ae0c6c1d183709ee70b5c1ba4f718c26190a7b7c31b06913db631482698cf21c043a9425f84be01f40cb426784d210ec1334f6b89a2143c2aa4f6981b6040409d4f67820a04da7b2c279043e090a11cc21f04713d8e09e8f5a9ec309fc7ac4f5f8afe15ec78a4f5d88b21034220846e9eb703e409b4f5981a604a27abc0b7044d2f3e0a28158972b2f3c017802917292f3e6418027179d) (ReplayFast.packedGroup 6 0x18fa321c4650c852f460a58bd08457054c115422782a6089a111c153044508960a982249eaf054c7ab4f5b88ce3d6a09ac467026904de23381368273119c09c464188ca1902322c4650c89411e2f790469f2705447c9509380463fb406a80f287b325ac4b48ecf0bb225941ec89610a9214a4765413b88ce04ea848c2d90815423e22b811aa11b0e542948f46a103049c20d835a8ddb0c5c19946e38df21cfc37186f70e961bb41e083cf07ee17542f390810c09422e18d834ea1131414302508788c60b5c2054fd388ca17ac7e950858602102a841c461089e0ebc23c50818c9225b2395c64b12d91b2e39586ca8e031d1436ac7010da941fe3748744909f1184427507d897e141a83dc5eb0c9241e62328fd38c263f4a83bc0d711dd11be22c846ea0eb1cd43654f738ace3dca3a4c74b08ba1d24314501f88ca407a839c60d08ba0a1c2f38628a02b4054838c3e907ce3db27b9c46701323dca1e8c3c107a140ae22f902aa0df10c4205506d85a60bca395c7350e5541ae04589628423084414f506980c2084c059504b9eea258a7acc45f05163d625f3c2d720951ba638086e88ce31afc3384bd798522f5c0b98be68db31d2c36c4c2388c2050461150678c0a411c2ac43d987860f6260fc3c3183d1cb6397872ca0cb17b427d8604a0c7102c302850505c54186359829ea0bf0eac7c1505388be414a7c8c29b1f223f8a82ecfe70d69416e1448f6d88ba3db2800c45d2001415618d843c91e31164222860911e13db67b68128a07b14a46ec502ba01a04a2804cf6305393ffe7bb811a8d571cfc3554fd587820abc1e746a38e961a8a2b5c56b1f7717bc2f884a49f3b09fc7b3cfbb20792c861e18f9c91eb10747e246bd8d7e1af2479c7510db71cbc36d426988be0a2c13448f18c52402423748ef88ce0a447b348ed88ae047a235c411073611aa473c3c7087923962308451028611ea471c6091f89213e22783b308ed09a630482691eb11bfe208839d08d919ce35986bb0e961c0433986ff205604a233dc6bf0cf51a9639a86a48f0317b42f484a48cf3239c472884f0cf2238c3c088f5050623b4477864d11e623c410a8609053e3d8c7e248ed8f0223d45908fff11da3f1233cc8e711ca213c33c88e291d70a6c30680f70d661d2c7ea46798f0223d4141845d01a623cc30490551f8a23bc3a4875308c211443a5870108ee1acc33c829f025a085404588eaa0b3183481e826984d23f1282bc0cf011e02540638022a0ab1e0447a8b210c124014476d00911d9414e7dd81288e7b1cfc39e8620a0a31acc35d874b0e0219cc37f8129082e11ba7ffc78111ea1174590841d1eb2405c4764f8d85023ffc8024f639f1a1d22472c8e70f0223d4233845d01ae3d8c47182770bce413c472860d2001413e23380d7051a3d8a826c46718470a3461147818f02239a825c56306dd405e80b8672a093184430784a4a08f0f1c30785d2a01b19e4806829ca08b119430982910c8d0f761e183dca0870b4420543dd88a60f72820c3c307b90f6615b83d891db3d7447690358786115481a503f86360d2a81ec0d31fc540ee25d8544a0730f0c1ec50378e021bfa81ac0cb07b940ce05b8222a0631114814c21508b240a23c0c78111e6192447882150c9623bc1d08ffb88b211147fd478384ee0a723c0c781109e17ac3c1902d88ca0a4c2b286448f07086c2f58781109e1e0c75f902d205f184c13a502d88ca0a4c320478388ca1e0c14986448ab314042ac47818f0223ca3c1c2150aca23c23c0c45f0f0223c410d82150f06192c477844520530e847fdc4711f931bfc38086bb05411e0e5908dbf1dc603b44718d6504fe08c475f8ec11d62094c13a47818bd6119459087810f06192430285010ab2183c80f4b21a052213c47388f31642238c7e48ffaa0570fa42375029827a2c82813c215053d40962ed85dd204715ac2b784a4a04303fc090501f8aca18fa80ec6070c3d2c8659085ff1ba9406e305861ea033087c772501588ba405280bc74b0ded3f5622e8fd4a02b11bc37b874b1fab19cc3a48fd49fef11747fb50139eba404614d900f8dfe403638086baa01718247ae8fc520131bdc803c74b0e91401622e85e7050218a2801c6f71eb93f1622e85e7051618a2590cb211f8a3fee0a188ee9fe3105c30f48eb91d60eb44784fc5964204f47e24b2191e61754590846708c2119442788ef11ea3fe44734b21964223b447984551fe2213c22f88e711c609fc7fd88ef08f6192c47a86090bce40063148fff8e921d2c7fec6b305353fee7e488f29ff30a0c22f8ff7888a3df47ec873d07ce1cfc37c846e9feb03dc305845f01a6087c142824f0d561cfc33a81289fe3035c7f84ff38bce0a047ec4ff19eb63fbe14682749fcb179c7ec4b219fca2c827f6c0c90186008a7f2c44911e52c867f285ff164223bc7f5c46108a211ea590c8f31fd61cfc39e85d51fca17fc7be8fc504ea2c8447a829118453fae7f288e70782175437c8f5d11de1184228847b0c9623cc13a88f501fe3df43a287010dd23fac1e983e71fb209dc1418c23109d3fae05f811a9fcb3f9409e884e9fd31b7430f4fe78e7e1cf27f2c12502863f144774fe388be09ec07b81289fc31ba438087450c3d3f7e30f86dd1eb91b9639a86e49fbb0f0420683d31fb713e47ae4fd988ba18247be86291faf)) (q (ReplayFast.packedGroup 6 0xf644af839b12ca1034220846d0df641d433c821b09da084c03182f5175e2ff45fc83cd0bfa2fea22cc4cb059d0f664b383d908b203bc4b383d90f3211644b2879712c20e5c03480670a0a378c1d582ff12c60c5c4a0896b081a43f4434846701ae04dc13b90c30816108c87550fd881a110423686f70db23e2487c900b01a6022c4b6812d06ba192413b854f0c89378e4b083970cf2378c1858f7b059e121c0b68da09bc70e5c33c8ba702b636866f18da102e636523ccc0f108b11e5e3cb879900d2019c7bb845701e2046a87dc46512d943e62f590c312820a2c4b650bd8db61bf27d0c3f306b51b8e1be8fdc88b32594220840d12d642f47d0896108b2437427b86f90dc60de423646e392c22594220840d0a0a0c4416b896306fa11b222cc441081a116407980d710d243e41bc86e2a1f303cc20390fa9f4325944b590bd0f2e1e641d8845721ee141406180c906220c4c7d080231eee0fe41ff82d905720c7c08f843d0c2a09d285ec441081a116409e886921f225841cb86e38dc611b2835c2d720d642f2371c6f909ee1bdc36c85050dc60eac4b1808b0bb242f41e782ad061d43e61d890f90716258c16b90fb8a0a0c4287cc13d10d20ec4220840d08b211b4371c50506220c4c20282d1055a250406986e296bf0a1407b909687b325941ec896712d20e84220840d12d611b437c84f71fce43745af90f788ae43aa87ac0d921250f661ec8964a1e71544878c35f06ba0fcc834c41b024d0f664b3896907421034220846d0df23f9c4b583d916bf25842948b5f0c45412e16b83ba96bf17644b543d992ce25a41d0840d088211b43818671027a21a482583d920d219e21ecc13d10d2412c5af896307460f625afc96712d225ac1d0840d088211b437c84f70dee1b647c485d9079e0ab4821896d16be18044a0830f01a60b4439c5043a00e1b6430485510c4e0fc41af4b5f92ce25a44b583a1081a110423686f70db23e242f5846512d2039c33c821b1282084c06985d916be410c39c43d992ce04f4434904b08ae10342208969074211b437c84f712d60f6469785d9079e0ab418690c105b60b5c04d43d98bfe259c4b483a10cf2086c10983d8a1bb02fc86e50ef88a22ed2876c45521d7046c09180ff04e943a6228811ea18b0eac86250e7876a427a872d07505e5438e21b8350a1c3091c13a50df8bba0af481c50dd8bb20f4a84ec0f72139436e0458738a1b30a4c86bc6130c8143561ae90d38db619da868c4190c4d433e20e86289eb33e2480388f591ea3d62825c0870116412a866c4a50ab70c842ad836ea197041409d50c98ae60dca85ac28b216a3f12863c2ad06990db628d836d0649431616b8370a18717842f590c2a17b0b4416b90bca18723c44b650c1863e0d2a85fc2d306b542f684d8962a17700f4164495385260a344b6894120e6254a85cc4c10a8942de18e843c88fb193423e50b58ea63ef409650b38c9a11da858c56706e513e627c83cea15f13dc37c846e87a30abc1e88333215b1b4437350ab87a213dc37c846c8cb319643984fff88a23ffa854c0db0045429e3048628a14b14a42c650a3898e0b2a850c31b06dd427e2288478a13b18341428f6ca1370c5c1ad509988360d6a840c4af179d02f606d80bca0a317fc8204fdf897a0b2a7eec31706b13f3e02082ca9f470cf421e4f87866610643104f7985ae0c2a7b4c039007a0f6a5f3c05308152f4e1619038972f13042618605080a0c2a3a5c03f07bd1b3e36c86ce8e7f176c7e7473988b6420239bc4451fbd1cd622c90508ce71164339472f88ce3da22acc6490ab11c962208fdc8b8b06942e2471f88c63de238bc3ab17cd1bfe22c86fe82b312e40ac4713828e2e5a383c1c104e91bd60ba8bd28d7f05e47c3414982923e8a095c45f0255058e0a3816288e711642394167828e059a0b4c14702d106260a48188830b05240c241878292061a0c5c14903150ac615182b085670a8c15942b585460ad21adc45b06b50f4e1e083d2879f0f041e743d587820f52238c45908e118a622e8628825f117c097412788be049a096c45f025918ae22e862a8c4f1174313462f88ba18ba1b0c45b06c10d7e22d835e86b3116c1ac435d88b60d72357c6bf0d5d1a8635f86a0890b1ce424240058e720012361c7390d8519fe39c867e8da71ce438b46d18e5e1b4a337c72f0cdd0fde39a83f68d3f1cd434f46cd8e7e1b32358c73f0da11a7639f869c8d331cfc34c441f8e96107a354c74b0d510c6635883188de71ac439246f18d621c4a364c6b10d9119ae37a866a8cbb1bd432e46ef8e6e1c7a242c7070909107e378841e8d9b1bcc20f43f78dde0fda18cc6cd0631416e30680f720b511ae22c846aa12f034c094c45f025111b622c846ca12b172c05c8226826f03e409e80d7026d18b622e862c9ec3117c7b04f7387563dca819c153206530861e18c20896b00d425a4bc182922f027c2c4671f091c160a987049ee311947b842c7854e0b1a166c2a70599174e1e385d284bf054412f40bd879202f20b6c14f02d911ee230847a88f3118423c447788c211da1f0c3c307c10f6e1e183da87bf0f0c1ef432585560c92164c2a705910b2e15382ca86e3118c1b8447d88c211f2171c2a905c5065e0a8819686e7118c1b9436f88c60dba1bac46306e90dde23183768c8f1194323463f88ca) (ReplayFast.packedGroup 6 0x365a5efcc0102fe05cc5ef4c019cca05c46004d8f9b1e367c0b98dc6a36b46b471b51a9a36a46a464e81a3190146a60d291a8a36b332471881a11d2146ce0d28f0c99833bec74681a5198146c600a80171f7500ce0198037005e315a8d7c6710e0546b666781a11d2946ae7168cc5034e3ada8d4c1ad1c11393e7088e4f033e387a8d3cc8b1c9e06ac70f51a5845e361a8d1ce21191a06ac7284df782f237da703ce0723463ab40cd8e26a347067c0d18e149c0f3a2473f81a91c0d46868d08c7f033632a28d0c1a1033a38528cfcc9b1cfe069c703519d898a05728cdc35d2333104c23646438c8619142f89048a32f110c23651958b860dac2dd5193807e010c1ed519188aa40e28c7d11108dd44c689886f8a31b11142364f718ae63dc28c5c0ff023d462620c8358a30f08942e885cf0c814616213842904d9460e1918022824711540678122a30303e408f517f9eee2b9a8becfbb0c8945ee22a917981f2046a08cc1190852048a8bbd0490ad719042b58642a2eb0eec6f351738c36020c8815171891608928b7c0f9211d45b6279916b8de21a128b4c60d0e9104e60828138a2cf12bc5e7822102cd34d66e08d35045a36428b2c5d90e49458e2b682b0817b040405e4f5b81b63d6a8b0c0f90239197632e8710a2bf0dac1dd515d86fa456e18b835ca2b3063413350a98aa218b206ec0dd2151455e2b285baa2ab14a43058620a2a70c9421e515181f6088a88bd117025d453e07d811c92a7111c15789529fc33f841e9514d99620684742514b9e9a3bcc1178e46a2933e5433151478dca1d0480d51458a62188289fd13f228e451474051478336069c64e5145834232aa89fce17227e38228a1c19b03523a428a0c1a31d7544fe0ce8c80a27b066c0d38ca4a27700fc89cc4c91f5944de02082cea26b105423742fd85fa102a26cc4db09b2102a899c44107a544c6358833699f733ec6e9512f8bce1d263a4846ca25b27a4469828b15a541fe83f8f7c830b01cc0c24cfb9b8208bc6c84c33831a09b25cfcc33173e02a467d512b85ae0eac1885129874211c2893c27f01a61cd414d486981fe21a2892c2bf019e3082891c2290a651d263a486f6a24302647ba511f8a0a0c2a88ecfe70c3d446e03c8022a2331a5c0c44fc38a323f0a88bd0d306bd44565af895ca2273d74888cf590ded443e1d38372a2170aac21e50eb8aca191284ec5651ee141a603180b2a08711042364fef8ac60dba7f5c5d9203525b626b904892d7412431f49699eba0a144b2c0f70dee3e2484b46a78d4e1a947de874f11e9258e07b82890c1a40524b0c5731315257e22b812090d3184c135472b811641a41ae46e18116049a367c457087915b636486848ad315b42b484a487b3130c16543b38766032c7f743d185c6102a1d9d10b07b20ecc7f543b581a642721d9c3b510d2035c4b5896507662584223910b07b2114407c8f8508f2021c1bc811b017e17641e883d5055e257c87383a90c9625a44b1896d0a52410a1e8c3b50e5621a21dac96b076625844b28fef017e111c88583d908a211e42ec8379076a258c1d483ad12be25a4207852907a60f4437284190e82186a1dad10b07b2114423c83790bb2111c37083d507a60abc1f2895f0d9e0ed4198864b12d225b404590438c12410c856c73b0c351b8618b910b07b2114423c83790dc21b64856852912d20ed44af90dd811642fa856c6e50e82188a7f7d10b07b211448754953879e42b419c46cf862e0de41ec83b512d2022c294835b0d9e0cda4a0c60b083d0ece88583d92106257c4b2840f12d611244a080bf076621a42ec83d30e571b8480389528207040c0478134876725044b2896b07b2442c2278479074a258c04584492106257c1d98969081e0de486e86e120861caa4a0c96512d6442c1ec908312be113c23c83a512c60b4c22d840f07822504434813701f23fbc08e494187b2192c4a0896d07ef034c47185e707ee1d3a886c2ad06a1442e0a183d8a2133e8409346af849e1abc3a350ed863e0d424b3d03708dd0f661ec80cb12ce43b2883c6710e8d43ee309864692cf259c4b5506b819611547df904092cf259c22283d90cf2032c22a83db055a41ac4af8411073a1bfc03186f70df6401c83a82f105a243ea835c3d90196307c4b0813d10d2259c1cb844508e21bdc36c906b200e43ee09e886908aa032c82083c301ce17d44a0840b11c643ea882c2d706dd440e20c833685eb13b403182f4a20317a42e950ff881203ca87ec439069d43e6045812aa15f0b4c7ee43d992ce0f64857896aa1b71104206838f055e42aa857c0bf12ca110420690db215e0f4a87bc2cd09860d3a86dc5d912c91e5e047809500450f661ec895f12ce2594220840d12d61e5c4b0838f055e11b437c84f721f91e5e3cb90f6a163021c7b7c3a7063642c2575c3a71edd1e5e4b5896712ca0f644af8797073a3d7437c84f70dee1b647c48441081a03c407386791282018c09e85d910d20f3c87c80d320160abc4b6896108ca19246128aeb074e102c4b182d121b5430e2f5863e92a7254c09b479792ce0f644af89690f2e25ac4b2844108d61be427b840d21fa0abc8618960a1fb17641e750c3a1ba43da6f1c5e7214d1e5e4b383d912be25a41cd8965081a110423686f909ee1e5c86e896a8f2f03c43cb479986360dda3cbc96712d2))) (q (q (ReplayFast.packedGroup 6 0x4aae9558a01050628d2955c27b051229b26c3ce551b0e08b477b52a988760482357c6af20354a9e2188376a54b2ffc0b6528d890e4a3270dc49f09360aac70d52a386ee167c1b852a1836a152258bcb3b162e08b45b644598086116294fc2df00454a76353828b04854a6e01f927ca5330b7c2055297860a3da416552958a32065a19cc14d02a2071219ac33508260ce27efc3031fbd4a4e07f861304d94a4626185170a854a3e28c8542a51b12442a1528b8b921862944c08b06b54a1e0df8548a15b182c3048a389283182c4a090aca50b182c3048a34a507130426183e0a503122c24c85429283117c4a0527f86fa465a93ec4c51f5949ee26486568477055c11d527985be0dda93bc455087949d623182d717b149ce0c681f8a4e3025c011526f8dba406a912c3ab244949b629b84a4a4d714c40418336a45b0eac91652698f7e1f04011504b861e412c18944f9898644da1c7c38f055e13e4236526786e60ddc16b83bea4cb14c430e51739fce1ac4225853122e5498e46892618baa40d292fc0ff04e6047a8f7c27f04f626ca8f2d1ef23ca226a92ec29920ba187292dd05d0539496610782090cf112162428720a4af0c5c045812721a60d6a92ad24d1dbd494e10482a0a4a30a0c829841d2001493e07b827b205549366dc84751d95440e20a9102a497031c0678022a49314a430e52479b663afc23a8eb6a48b0cc47615243851e184c619c0ff04e630ca920c0fd023d48fe0cb84891f5948f615483c5081548ee296858ca147365c85190349c9f393c91d81a903363a7a91dcedd03463a1291cc0d900bd48de213843b023548d607e8323010148ce62e8c4d0352314a8f2c27b23c948c63a686ab049d48be1e084470d9948b62b39104928303dc4a0522b8eb61d7401152298ef21dec01152278196046a09cc28d027148962b38f82a4470ea423c5221892e053c0a8849d0aea07e28f2c27904fa22327cbc1ad1f2d45562259154a16b034c85a4b9789762e5a39bc5d90e6d370628c8dc096b7053c5ad51c7850247928a0c19d238d0c660cd9140854b0a9418c514788ca451a126c4c70499487e3049004a43300ec0ad50c188ae430238bc4650e2d05660a28158a157103422090aaa31315448c4862a8d5b093c35686ab1f7a1d3490c521da01a04aa8c1c37506e60b7c8c1521b81f204f408e441f88d60e6c37e872d0b210db67c4845f0c163f8c07b83ed083d01ee21e807b06d946de02982fb05c5451e1e282a91fc317ac2054f3f8c1a46da79ec5d91fc139ee220840d0bb2451c1e946238896188a725c45706a1365e22a8d969c033f9c7be444d889a40e23cec79d0f4e15443d24be58106254a5ebcbe517ae05e40bf8e009c37186421e4dfd854e0aac1a84c299e7a3b242be8f3e97cb30a473d81711c952f1e22087488deb2f1c70d86f51bfa05ec5f2521981ee485e14492158c5204a61fa8128a1f30a2487c511f88260d7272fc0f90879386e5e38bf91c3605c472f506d854e0aa488f4cfd811633f26e0c1b50a8d1b2e10f8dc0870b0e1483686cb0b21484e32490c2a14b157c2a185150c7d3de61cc90a487af0eac7bc424d87ae0b32125c24d083a092a908c20d241d187630e84150c45483e295858ca41b248442a828b11f1482e1c98a428abb15842ae84a495c7444c3fb46bf8a4a12920a3c1470d7d2b7656e8ae2969f45ac2784b03969e2bdc0d18b02969f06840d68b4e966f2bcc59381a5166d2d565aa81a1160d48260f5826e830f143c0c34b2f96022cbc0d38b5882c708840b1520780763eb28f5c6ef0e152cd6217842d18652ba60c8818f16b647ac0b64add95ba2ba40bd8b3495bb05f456e520583ee138c2ba520389c605b2900c3170c1246da8ffc7af100e200c3fb87fb20161d925adc49502d6008a571cb2b15c605fc5ad51fd80a201340fd51fb91460abc44e51f9a3c222aa8fbc2891345171625885c4967b1374591c05102d92b760c08adc95bf2b7c59e8ae302e22caa56fcadf02de05d456e4adf95be05ec59151f58a1214ca7b5c3571ed547ce01c806a967f47cc8fa8b2302fa2cfa8fac17702de2cd28f9cb2b16b605cc59e43b58bce0ed28f8c411148147be141828104fa21ea8f6c411231d47ae00b84a4a02b182480a51e9851224828f3c27d10c547961458287111d478e02491d8a3c30a1450351df8a1e06228eec58109a213ca8edc04b23b124461418910a3b313540b351d78aee157a8eac5390949474e02584d302cd4746238847308260f941ad5043881a410a80bd0170259473e0b384f30de21a32572c04d013509065728188847f09041fa823ea39b00a45e74f978966472c7cb8532a2db1344257916d239700bc5e751c9860a3ea28e3c0710311157e28985428693157c16e836e8587114c18d83a70a760b0c1a451c585a2470e2a78376a3830c1c25e803d0599439e0a190e6a37f101c18080f292a7103c4a951bd8976130430251bb882246328dcc41108e546de1c485511cca189c1f383f108da42f41ac4e658ea21d4c36d903706b20f942364df7819637be22a811a9bd732ac70b81ad1d75371e01e84bd060e0b2a6d1cdef1b76161c6f54d9f837246726cbc0cb07b52f7639686fc978f2f740be817703022f1a5eecd9702fe05cc5ee4c0198023afa6cbcdf71795300671b81a7199d2f0e5e18da302e2) (ReplayFast.packedGroup 6 0x4e9639b89eaa7474e849eb93d0a7430d549ef4ff9888a03fc22b90351b2e032c2ea82a727aa4e847fc8fc70f8e0b0c4f153a181fe115c9d093a3088a03fc22b8f590e764e929d0c7ad058626e297cd3a125f14f669ec8a56a5f3111407f845725f24f5c9ef93d127ca278c55d85d91f8d4f9630493bd0e6e276a9e8d3e527ce3d742ec93d0a7cf27ac4ca8209071609fc9f1829ca7cb18249de82830e6e25241c5930127c7426435953df888a4f7c37b86f91fce4f842ec93d11efa297a9f0ca671eb226ea9efcf5d26ea11c29eec9e3131a09fc98053db8822103453e53d9a01626e28f6c9bb23da29029ebc53f031a086413981caa743365c15390350baa4bec065844501fe115c97c93d527421d1481b92f1082228fc9cd8a84a7430f2c9d28fc727414f5622293d127a70e2c23853d1888a1bdc37c8fe726a6187a97cc56725f14f3e2b88376a79b202c40682c2a3330e2c04584110dfe0b4c37b91990db21ce29e5c6ff139d4f2614790faa41f0e2490753c7a0a60a6c88ec41d223a1ad29e2c56524254f0e7c490070c5618b420e8128a7830a0c89a829aa77f13242ef513585061acc35d8735200e40dc89a83eea77b18247c653bb9eba17649d5441f89da107a9dcc1cb0e3a0712640c1ab19014ede81b9128a76b176497e53b3888a103479e53b185164ebe045838b216a426420a93ad8dee11c29d5ce010df14ea626085dea15f123424d82ab215d4e9e3048620a74b0f742ea8f7d274720141618a5e9a2f31040548d16a743278c4ed83dd273f17547be539d87920f1c11351898c5a0fc48c4539b87ba4e662ea8ff8a72f0c6c93c53958bce3db284cc6d91f12022c096812b07e6426297cc46306360e9c97c90a0a7230e849c85393873a28f29c8d00f08e54e3e4ff8b5f13754e364b189a2a717027460b538998660eca19bc531066d4e1e18f8080a2170f148855385888a18829c1c3a108e54e061d08a94a6ff0e2c51f537d94ca0e749bdcd97056e291a9bcc39d074229129bbc3a114dd4dd61c58a56a6e70d441a6831b07794dc67098e51034a32329b7c4451ef94db62638350a6d70c6c1b953698a9e484296bc0ff25ad4cc6978933113994d9e305844525e24d9636e8620a6c711041e7536186364be41bb535fa06a26ea9aec52b0c41253610a820912994d6e1d0838b13bd4d6618d83a7069d4d5e043808b1ede27829aac9c114ca25a4502510f9002291c161838314b90d2618d910e85870f0c231831b074e0d24161505588c641529a9c38b0116442636c8f89083a1064884522d863648b2575c46306360e9c1a48aeb0a7614d4473535187620c4a879c08b21e549c60499270a21b115c21c8350a157115c05f910d21554d36202805e8e574d341c5872aa69f022c878534d87e60d7a9a5c20d0b214d262b99344a68f018c179534586360e8c8825343851e15aa8ccc6771f121b6c37b919906b5495e231834911cd156e85e835c85870b0c92b42b9874e0c6c1a4846305ae156c473853b05722baa473c4a50c2a239a9a0c41708d94cfe18b933d811644228cdc6771f121b6c37b919a9fdf0c6c1d38feea55f4abc1a54c1d983a39040b88e72a6770b74205533989860b3a8f0d1f723c2270a99bcd9d02de3692126c04104994cd6105829ca66719cc14e5331873611ca997c6f723714cb6379868c922309ec48846e385a646e437b86d90dc54cae4b386baa65300fc0ad5327978a36740b88da4a64b034c13f812ca3df403c7ae4bdd850647ba2c7cbdd0b1d4c8e9258b20a643021c7ba531f82a60544133531d807e49ea864c08721914c6e0fe931980ae05b298bc4c3098240e298ac6df0cf6049a989c4c30a894c460bf8d9ca61f12442a2530d8872047a5d9c49d0a89016602c8bb2a61716b42a450f7a1ee0d2a984c27f01a640aa983c48d00454b1e96386f88c473f9c31153058d7a0a72981c5310a52253287cc0f721f14c06104829ca5ff0854045827b243942be153854506a10b1616290aea5fb14ac30e50af9ed2464c022437b86f642ba97dc2b71b2d4be61fc843c90d30a3c43452f78892496e305925b0c3d11e62278478a5eb0854045921c88f30e9423c4525863a065429252f38a7e0d3a978c44508dd19662c7865906bd483e105920ea5df0d9c20552ed850623c2975c5310106440c8a24f8788963e1a974c72d0e854b9e6df8bc502f63672972c18d0391426e1be909aa5c7490c10d52e1842a3de28fbc28b23ed4b7e2a7828f0c8d4b7618b92c0a5b7115406581209a3b32cc5fe809d1a394b66107890e9273083c49c52d784e604828a2c44b22894b56225901aa5a70a547778d79045a38ea966c31701164b3291dc20b24751b5e1cc80830dae4b02968d01b20ba0a6a291c5230649495e30a843c87db022c18b844b08be03dc13d860b0256495c33a83ed0d994b3e2a790faa59b0e041ad52cb87260c5c86e509d851e4272964c09b03ed1a3e154868ea58f3f9c30e52c584160a8236bc0b10ce21b5a680cd2d08ea3402961c08319e119be10a8a94816719bc05952c18732020c2968336a4af117c18b808b0702495c09383eb0d9a19d295fc19b1c6d4af6304860b140d4aee06992b4a45f0c5c91752b9850609fc4f852b7841e24f2954c42725514ad6225853125670a6c82992b18d6a107439e52af88720482956c2e109d1)) (q (ReplayFast.packedGroup 6 0x1ce406989a28a170d243d98bdd0a16410c512907115764bec563911f150941c607b860d20e211ca87cca5725f6297488f8a3e944b287c97d93df1411142e1a487b317ba1bdc37c87031fce1af451290f91f1242ac07b812b01120c9c9808ac706db03dc35484450c160db431082510a160a961529118a1f342ac52f4a2586921ecc51390f914494b7e8038f89275d43e61a489fd0c1243e439b8a1ea1f3032c9cd4bdd97ba0a2413d8a5e97bb27f41418a268f6743e45ee87b3051209ec14289c297bb43e41a48bdd0f654a46096812b07d24d0287cc6f71f1242649488b5f21f209ec4e152918dee42641a48bdca4df1b647c4934e97bb2f748fb8a06a33719dc8cd92178db60f941af473588e211cc2098734a413111423850f181163e2436c909904ee19142a790f0a3cb0e2c8dcd0990dee1eca5e9c5dd17a545fe5ee91e4a26710348995063881a4d8a19fc33f25213e3e832906295d3053c574445d80623e3a091c12322fd0fde22e83f6a25b0e841ce8a80a2534c4c1a5511f888a1bfa888c5c1068616ea887c3f10c5d4356222926f25e1434e2e585dea1630e2c1ce8a08a15703dc8038f890c1a485a80ec0d327293fe613f828313d51ece045838b1ff211cc20b841307ca04ac869928884d74824135473587d243522adc41708e10d262ad894d0691156e1a487b30e6a156c80e854f0bd6184c8558215074242c489484731eba105c20983e9202e4356045931506b942c61d0854f0bd61bdc38186d90d7a42c44f0827f053d42c6045911f0e5542ae4f98ac301a609fc045838b0e5604b420990d4a03b17ac9e45017a7ca4bec55c455b8e6a0d243d980ff08ae156c52e85730c2641541e18a65088217ac4e080d3202d156e9bb85eb0c26022c80e854f0e5646e4209855aa03b17ac87d827723724be437b50178c26119487d8277159d3db62939372959f41541fc93612142021c1bc90168e6b0d2439a894d8bd61cfe2b993c88e6b0d2430987b30bd611144a6872b08ae0a3c323854f159e09fc9cc827f01a6184c2f584450e5603fc232910b248615bc4c4873f26022adc2068734959f11149ad89df08e21bf439692432422251a4a6c3490f6617ac4a68acf08ae03fc2328613088a034c7b68573268a4d849bc8087202f405c2384acf8c26111439592df159d3db61a486130f6617ac222872b04ee191c2a78573159f111452d83a1248611c41d986fd0e5a48424a6c3490c261ecc2f584450e5603fc22b89b9137e1eb482a83c313764f2422283a108e21bf4396845701fe184c82a83c706361194885854f0ad248441d993d10a8242aa395c08b07163fe423882770dee191c7c486d90a9e1caa3d9d07b06911cfe81a85d50e7e3f1c3d94349869225345678a7315b608544fb80d304fe3db4569840d0e6a0a7a7b6d2fb27462a62567c349129a2b3a7b0cf5d0dee3e247b0841d0e6d2b3e5678f6d203a111485886f90e063f9c35e910f27a202fc888827f204e45945685111a2ca27aa887d10f04fe0a6a887c9f513d64ed44a850b19eba44a4568501d888a03fc22b83c3206a032c97d85d527a240747e393caa03b1be43818fe70d7a187c9ee860720a93db6858844507163fe4238827f0dee4d4c9d24acf94e211141d084710df23f9c07f910f14be2b3c53385d922ca4bf405f93d107652b3e22b83c3206a41542ea901c929b44b4990932f129a0a0c7b68f590d661bdc7ae9027159d3db614189f313d2085420691350539253607f84570786032c97d93d1222241543038283129a4cc406985e71eda105c23886ff27014cc64f989cd08224cc24a6c2830dee1c0c7ac86bd129a0a72888c9e122224f92997d1b90dee3d644e051b99eba46e497d8a64a6434e849ab86090e6e1824222932f275a44a437f89e715124c8485a53ad8506182437b90070c520f9c9e0532f888a2adc99789daa7434e8422293bb14c64f841d093aca743182422280cb25f64f449bc83b308e21bdc37c8f591fce4d744df5399842a44a4982d3050e054d5e9cc9034a65f0e848f6cf59275944b68f693cd225a1bdc97d91b905064cba8dcd3772372291a8f6c44523da443e9d090b1a06a17549ea4349869203fc22b910f26ae29cc56989f708823d74069827f0dee3fe47c48ac7216204b29abd12d26ae1bdc7ae882f10622ae415c93df15154d5e7c490071eb227049ab8283275f04ac096841d07dd44b609293cd0dee3d744f4912d275d4f367ac89c107160a0c84c510f81fe115c6cb92fb054e4f5c88793d91eb21bdc9f293df27994f9654193df873a46e29ecc7c3058627829ebca73153227dc9d1c411224d443e887828325f21bdc997cff9082a022c1c590b52372273297cc38b2131443e4e08a47221e3d6499752ed840a0a828f6c2831ff30e2c23890990ded0d2607f845725f2181c21b86171ff24e8c8f683490e6e4bb294fc2a9253d4bb607f8457106620d49ec8aba8693111422b82830692402c8c78f59216a104435986f7010e11c41bc92f325da43149808972a5db4c044c2434985064f7c2068f5d226a4bb437b83f51f12401c096862b010e153c1a493d72602251a9efc0ff08ae1ee43db93d913b547b68f68a5f100e20149ecc3a727bd47b622293d927ca402c3fa87f7057247b29f2c3a70f5a1ebc9efd2570a760d3a9d1cff927454f4607f827312bd) (ReplayFast.packedGroup 6 0x1f0406b868b011e02547f6811aa7f326fc13d93f913da44d447589f4a7f326fc30584450e6e279c81a85d527ef406c39d87451f1240dc7f183e925e14fd624384d70bbe18129f9c08318e14fc681a89e6a4bf115c92f4f8b88ae4c341a84f29a30a462a389c4d50a1e3ca2241c16106a63e2c2418712983b4fc46fd817918394fc60aa817f18391a2e09e8f8482cf1a2c0b34b9580562e529f7c4bb0a854fb69ab85b8a6c3118c22b9360a7d70a4c04c8647086e10ec1bb840702754fa68a38806a7cf3e4c28c807d032d4f96286938100e209029f0c50d00e202149eecfab03114f660a9815104e11c06069924e8dcf0f1c11542ef866615e41774337a4ca020c38083368d5f0a1435746e58896103c15783cf0dce1b9436887411f0d4f5e02891f2a7ab0ab46cb53cd8c7207ea9e5c897043e22229e0c0f70bb21aba9ddd259076636c6103820d123936366de8db1045e36325decc67013a2ef29d7c09b03f54eb6225926aa74b09ec13f88f69f333e6404253a381f21d943b18f7697cf03645f353a182da03a45ff4da79b4e3632702c1a51c094c3e243930e9b4f369c0d08c66a7370bfc02982e2a287146c1b183249ebf450c7af8f0b0af23c328a1cf0f1e2e161478d4319a736450c18c8e80a737385c718819f1c11445e16983870116445a937c38d24dd4e56073840aa71f06f490c5381896606b48e5537d8aa20e343048f790e4e4dee36c90071fba0fc43135377872a11c28cbc6dd232d1ab630680f705121ab2918c60d050e087c9189072a6574cac14e496787ce259a859c3ad216541e62f5864b20f14dd685b84a4a6c719349adc45108f704fc23d53578ab2183c90946af8c16087c35751358c962392867c293026d41c60ef81f50b813d8e35991350ce6401c1f390ce9dd33d8c8394e35a0e242ac37b453b8a7612926cdc5eb0c891afe1e283c7086210cc35f4b1d845a08c46cd4b1b963a2c6c2054d399a723672711c1bd02b9016e5d3816d00b6102a6b9ca43070e29626b3c011001201aa69fcd671a7e38d41188e229acf3ba46b3822f1ae53ba6119822d1dd1340e6df8d03013e31da9aac57d23e94d3e2bd91f4a683013409b809a8d1b1a3434b8f2982ce000c0c44ddb9e52376c23a8f32a67b09f43154101820204d288ec41722394a762f3929c9cc705c40bd8e629a7334e41168dcaa097412c1df53319c6e35d41168eeaa65f304c1758f08a6430b64187432186420dda989c00926254c561119033017203ca87cc55121f14c4e03c93b8a60f1be4238530591d2195c25f830ea2630c5c1be8529226211c28d7d1af01614bce38e81cb02b54b7e3a2903720854a460a693070cad3b669488ed90afe3b42948c5830b023d0a93ac5cb044904be07b80d3050a04ba91fc45706360e9c979519b895a051c15886c30d1137ae1c59208990337ac64045218a42065a896c38b2259447e23380f9221544669ce8b6aa1f31b64803835ca1e3114423b50d187b6177a858c1b704b22b3c1158019247d405e01d815e9a8305f48e540338066350462680351905350601680311a8137ae80b8deb034e332280bc1ad035232aa640ce31190237aa122c5e704891cd636c8f89267911ce221839708e10d6639387310db240dc238847308260f941ac455b8786156a317d08724ea156e1e385de86bb0d7c1ae83f121a10d861c5926f0dee156c39a412b825a04ac1f983f5083610741b088f30c5d400e1c592f923361bdc9484bdd8c2618fa567c00b001209640db8197093208aa50fc02709520cc417582b08e7306e493e46aba6f2290c1cf8a688a230a0422fd009243d0db6325847a86b7176479e83e71fb10a9607b827b0255049e14192de811302241a493df1eba049c1528963088a3d749be835a854b292497d8a66824f27e497d89fe81131bdc7c4808916be1be47f383491382111409390351fd64e3a128c097272d049e2ea901a81130d2450284450692115c03a80890bd61be47f386f71f12268c2b981270c0e111430f85d5206a17644ff412781a6118c3238277212e03d456740898692281c37b8f59134501d61a4808907160e74093836d0e720c9c7ae901704f603dc22f84450c164bc433983e907c64c047f186750d561b3412880750a220a92486d2fb15751ce61c590b125f63d7450f436d81120e2c1ce812706da09ec37b8f8901ee04ac053930486db0d24044838b21624bec50f840d073a049c89389a8824f0d244fe8a3f25f64dd448690028113049c04492092086405a044c73917ba049c19386f71f122d7c4f080f704f61bdc7c4812b01121c0c35e86f91fce4c041b64bdd8e72049c48686f7208643e2486cf890f672d7c4dc473986921ce438186bd0f660d2409389fd121a2896107829c8f670d2409389fd04fe26a2285c20f0541049e093850b04f646e2285d1b90692142c39cd04308e24f7c2228a0f25f628b2285c12704fe0d244d88349024e1bdc9a986f91fce142c39b827f1355142e13f90350baa26c4222861e824f46e4093835ba08611c49ef844526f62992093c50b050a03dc04586f70df23e2436c93531fce049c1f9835b08261ce44dd83491fd64d5239cd0350baa187c4e0450b8692142c82189ff25f6281488f89f88a170d24045850b0bd6115c37b8f890db2426493790f104ee153c3238433086e10ec073863105a2)))) (q (q (q (ReplayFast.packedGroup 6 0x9ec7c848278d9a40b4222860b08ce035c91e90cd0dee1be48038fe7104e41cc5c38feb106943367ae82a71b2e1ee49de8834a05b091c24d849f109a18643e290730ea640dc816843f223d40b69e9876a8d9b035c8a343838ed60e0c1bc906d10190fae22d86cd07d64a22427c64d109d3d8630685510c55209e2f087c904fa18a2412c09d182520862f5864920592076325935a8fe7118422880ff22151ed607f82948ed71ed43b588270fe64ef4412476b8ed644d4410476b854e365c40e87f3104a4334413914701ae1ed47b0876aa19b20941538d97103a406630487369b77118491e4b87854e365a4f3c433085a102a4d0c8df01162b124cec1bd03e511de2278476933314f493649938de61a5a4c6cfb72075262e0d89206931314348a045578a1e155a4c0c09f1a4525ee22292df1fd525c604f8b8692b740dc90449598bb244ca4a7d2f107ce429a32bd1710cad21de826895c8d4f02641dc4139929e1a9c09c89991eba25c44d086f7200e41cc4ad8959209e21da4bbc13d20ed25c64ac90cf10ed2566353813913323d7437b8f89129e3d645af89a112b60a3c1d993250116262c2b9886f8bd643ea353c139133225c443b897b130211cc37b8f890d4e262c04583b3264a253a353c139133225c443b897b130211cc37b86a712b22682353c139133225ec4c084730dee3e2422189930d4e25dc1e1886f0bd6421a4bdc9930d4e4bec4bb497186da264a4b0c13d22f51a9e09c899927be1c0c35e836d10ee1a9c1d9494388aa0482353c679129e0fb613f8a2486db11540658c6c848b034c35382448273050c09c412b871a04aa110c22123c504e61d9813921de267209cc21508a204e41b6887713420fb44ac9060827311445da899d06da268409c83ed928609f44ad4139842a15dc09f845106da2684830899d200e25544c5895910ee04fc04c813907d925667ac894e92ab401c36c8551071a46224a1c27713ce26841d98281129d21be20480d7129e21dc5af895b0c264f24395896087db256c839894e86bb0d74841913508a2488c4b883b310de260c4c6895d12860fb44d04943a26a11444a1887890df0d741d9897108a2488c873908312aa2564437894310e921be1d984512446250c4378877042a4df24acc3b312fe25ec43682150aa2035c09b8f8503be07d46dd4955a7f60de44aa897f025625ea4aad3fb06f225544ac898907da26724aac21502564d5c4aa4971a1ce44d44b8899f076626744bad3bd0f7d25c61d9897127f611449119083042a0de44ba904d025621dc9be886c82570a0c0954975928e4ef44c54971a7f60de4873913511ca420c4c183b3042a152480c89a0928703e413a811e8f07035c345412b8aa204aa1aed13511ca4fec4bc864d07660de44ba90cd074a25c42a8878310d60a0c095c35d011604aa3c1c977226a25e41d988e50c9a25d44a186b3042a1e0c09b4943a00e487c4a150cd876623943268975042a4fec1bc897712de152480cc52904364932804d0090c55088611091cc9b5f464c89c4d33880a17a48664c758892103c1e9496d8bd6366c4b6864098e701041644c6f81de1c3c1874c6d827a45e2161c4530585312e13c90188cbf094c11245478a2616642a340358cbe312c01a8d33034a362c6364c6789a213cca02870a806b197c62580351a6606946378c6383323e92625cd33034a3182360c6ef0aa900d66d78d33034a067c32f803505d63184633938f170d00d669981a5033e319c6998daf280612c40d281990cb6056c9c78c75007e2e1c62580350d821a040b08711028e318c0ee8c730af2134427754039a66069432f8c60896f1a0425b406582f2134c175802b096201926d7c527280536a60cc815a896f1c442774035806a12da6c5c1991ef534ce32f8d8b03324ca432f8d8b033234cc0ad800b03e605746d7848b0462089c6d45341833248628e7c1df268131960b984d30096473a32fc1a3035a319232dc19903e5019602480650cb6197c36186f1056214b42795403a80631a29ffd3ff09dd503e11091e282cf134c0b3540d8932130413a85df08aa03fc7db540b880a1812a04c605280f17a4113465d8cba0192a02c161028d500e6e881a51b555006a008c6503363182a00c1a7033a362a9ffc6530d254ff67bd83dea7870a0c9e150a3a1460b229fdc143213d0d7633d87550cee1b6c045855106b90fbe3a686750c1a0fbc7f1456d8ada05629f8c0dd08154d5e14190ab20c14cfe0418531066949ae169838706bd489e31091af9fae18aa833c31724d53cf62f5906693eb17ac32493570c09095e07c8467078a447c12b8e1a93e704f406b80991f0927b613f82851405279e32589df8bd6435a4eac087051a432a4e5c381267d1d261ce8748937f46bc23849af81ae1a2c0ef8136920b035c34580c901861e5a3dfc7bf13e52226224840f1e791efe3df89048a3b147419247bf937e083c44489ed08a21efc4d780ff137e050c89a89f50c120a8435a8fe71396187c224922713cd272e2ea85d927e122264df820f0f7e26bc22289cb0e061af414e8277026e222414189f50c2617ac323872b0ae6277a4e5c4451eba11cc37f89e713aa4bec4e553f98bfe40d23dfc7bf13da182c39b89e7088a4fe444493fb24c2406a9fdc9bf0e8e1af414d87c184ee04da3dfd3f9111204fc22880f90f7e) (ReplayFast.packedGroup 6 0x1ddc3b28551071a08549be876908a242bc139925f1e4211d47874753a5d24e9a07ac0f50ea61d6434588068eb3189407a823d0bc21dac24d801d092a005c3ac864d0ffe15d42a8809b01160e34680475991ca08f23a9c0f5025e1f3207ac23d025e1dac0078021003a005c07a87ab104e49a4345812b0f911a2e83c823c81eb08f4097868b226a1f943f4827f08c20f1490f87531f7a114470d80f5212d1a2e11e90790d162134394c5e701a64942345c27f047a4ef43f98607054e23946cb868b106a11242ec861f0da31d1c35e90268cef1124877423d847a04bc3ee86d110820a3c11e812f0fba1b4442087fb0bd61dac4ef90fb0c92153c41c883d0c26119415583c501fe19dc619843d10221e8c22a837f105648ec3948fe70bb24992368c23d0ff608f43de93bd1079178611e812f0bc2413c3ee46cd8106338a2f0c13f209a38d21f5c37d08860f9c1f8846d217a3f7211ec23d025e1dac00e80170bc2026c1f586d10d9a153c3ac83610ec11d662a7876b07161d642f5864921ae09dc80187690ef6456c85e8dea8eb3153c3b5838b06c21da43bd877f0c121b8a366c38b0d9a1dec3f28767109a200c14191b88d9b1b343ac87610efe1d9e2f5864917b91d663b384450716479490486f90d621d623b3c7d520f620623acd0670eb209fc3d5907b0f911d663e683b32486201a366c4450da20e2c30486cd2372482485a82770df21ac43d88759043207f40c687aa8eb3419c3ca46cd893612343b487610d9a1d642a585310106310a368c38b01161da43b0877b20f6110c3bf86090dc6153c366875920ce1b443a191448d9b086436646e388860c5c732937b0c4e1bdc1f3846c8d9b06340078021003a005c0fe922b04ee378c3a990371bd50fae23483bb002e007404d876b071604bc24d848d0a861b341f585eb0c261b8c69587670eee204c221872a8ecf0e2c3b391b906c209dc96747678ed214a43bd46e38716022c3b487770ef61d949e482150a9e0d647bc43eb891a126c2a184690776005c00e809b0ed60e2c3b383eb0c9e4234697808b0eed1b36246849b0a861f543f287610fc2022c2948d2a8bc308f42f08803047a1b342f0876b0716213440b844308e21c0c35e87c5050228943c743eb909a193c1f588448bc304bc3b586e30f361f543f085e10d9a1fa23cdc79b0dc611143b587ef0ffe178489888070106184c14993888f37126c371846907761dac1c584951bd61be437e86b11fce1cb43cd92eb0f4a15d43278f4b0f3a09cc78947a58bd64114921854f25c21e923cdc8130ece17ac82292430a9e48443cd47679026193c1f588188dc71dac09786e30d9e11141c58495002e11c437b86f9200e1ac43d387af0fde201c6f190670c124dec13b83b30a9e1d9a3d3c76b025e1b8c222838b0d9e11c437b86d90df21ac480387d120ce1b3c3b5838b092a005c06b89d522b6153c14687a7243e1d9c3ca47d19032487c3d847a7892a005c3d38767831a08640b681f88dc71f343fb86f7200e1eac90f88210fd1178622192008b1b1c9c908423d847a0d2411e87d10cee1dac3bf86e30eee15443b5838b0eee0d6415382ab0eca085422b85e10b191b8e0078021003a005c91586e30ece10442f38765050223c43bd47d1a09e08f63b5812f0fa21f841c589410dee127c24a8021003a005c5e387e90d9a026c3b0822b0f5605b404592f900ea33f411e8cf8978f1b647c490f312aa1f043b04b878aa2179c3134941a4121f923e8c12f0ed61f3422b86e30fa210441c58b870fb211044a087610d9a04dc88f87e904ee181c89787aa92831fdc37b808b2332049c06891470fd11fde6f587e48dc70ec483643db88a60f6a367c5eb0c92436233bc61308ca0aac1e280ff0d9d0bbe1c490430df641d437c86b1088210441698317055e0bbc37146759ca233c40d08ea08bc3149c1a8438f881a0e3a1f5c76b093612542bb85510aea0eec7a54269821e3ed2097c3eb025e09a43b582a70ff60e2c2f0876501ae4fa430685e7050e365c3fb840d178d17863fd838b050a46e21f5c2690f5d0e0e2ea894086bf0784320412f84d21dac123838310061ebc045812f0cee1b6c33a80f70c160d7c3f783170702112c1f5435f8c161ebc045812f109e1ffc1c6835f226a201a1c1ce350ec90d7e33d87550cee1b6c2a88289221e0d7a134c38304d21f121c1c269070617846ed9135076a2132134c3830bc2376c3b5826901ee09ec472864d25ea1efa134c3830bc2376c07b876b11ca3d94134868a9ecb03dc97f468b8c9619344244383870617846ed80f704f61ef406990528bc30e0c3b58fe308ce433412386cd078a03e42f0881108ae386a2f0d0cd01ae1a2c23386cd0f7a021c420860d247a178418b83810c521d3c3a886a50db63e847b250ef8bb23fca866c2471c693f8e13e82790d9a1f2271ac467078a114407c935b0c96386a6edc76b07061dcc4138777002e00740078021245609e4123849b092a4fec89a83790efe15d414a85511bb5209e32688e487071dac41390cd0ef61dac41390cd070621348a380d11fc63e2437b8f5d054e365c418438384f61dac41390cd1c6a0e241c18844a19b111486690e784f603dc339829aa19b43340078021003a005c6f5877f0dee401c839922aa19b451c068800f0042007400b902d245609e48088deaa05b)) (q (ReplayFast.packedGroup 6 0x43be93383baa1cb15fc75c50a9a5d248423eec5510fb93a06222860b1d012d4613c821f16a20a6282dd0290536105c20a8b509f8b42ac37b938307d20f9c82d4b5196a2093a554c2ff07792a9e2138437069520d641a883300452a961c585e70502255485485510dee1d4490b9382937f08344df453b87162ada29ac5350a752a8e1bb80f492b7256c3a24a4d8a7e16ea50ac5eb0c8d22ee45d8a4c925308547e448bb942a2aa449490cf1175274609e8dd492532854554892913a128564e893bd154d24a613f9135154624a43d38aa4925309fc494820f154e1f4483d8a148e7b18247e2873d0e993d861448f6080ff01fc21e4ddba326376c93d8b208283050406b80f28adb15b415a4d51844e34fa62acc551ae206946a850d9982638dc0bf8f18a1af333c78f81a51d294336214826e9947328c7164e2784663aba63fcc7f1c2a06ac71350bb81964cc285ad1a1233d42be67782311979429e0ce81a51d5a08c476e4fa1884a10a40404d418aba07e2651ce8f03363ada5acce95257e3afa5a4c2a905560dbc07a4447888e35022aec56701ea157222dc45b245d2c065ac8b49033a2c0264ecca3193a3e840ce8cc89f433a4464ec1ab033e3272742d0a71a7936b699b8dbe866b0abc19a4c99806a36b263dcc7b193132967428ca503563a7a743ce87033a06946b04e8798a6067c62e4daf9b5e40e2708c36b1f4138160cd81a7194d32be7438e20993332bc64c81ad1c09326663e81a31931322e645819d1c21429e836819f1a893a1e74381a119653b7e76f81ad1965425e6468e21033a384a844c2250446126400c8196a0f3068c6b0506d9aaa353c0d48d3aa0cf080c05780a31a2d414610191a30352069c6784bbb81fe09b22f8c56f0be24f225dccbb902e62eea67fc09d19fd41161d08590a04f123c25085de8d8f099c363826ca00717ac320463b886e18ec1bb445388a640e27f5c2cb07bd3f8e15690629d07035c09e80f29c3b184c1384caf98f6387474181a1195d253e8039037129d3f762f58649211111f61fd851b0f010eb61d6847c9fab15e48fa4fc3896200c41584fbd895e05fc5e74fb580e205c40d08bdc98e300d46388dad034236627d8c60921693e8607a91770ae93bae3078611204645f2124ceff04923baa7c7c14f02a207e2124c2491d293d961ca919722a93d4610f8f509ec73fd43df4f51844a3baa5a6cb4d17c13cee2948a689d034d942364e7381da34fa72ed0e50df5388e005806a969b2d347354df981da41426dec03f02bd36de894854896a31aa43594b4d82fe37e2373c3c90dcd2d2e13c925a86bb0d742ff88e4968f03fc0a1845102350d760a1867906ba018c5a69259169604e42289135104e40d410d8b5104ea2fcc077921b168d2d4682688790cee21c25a6d259169604e413f829f0d663d640a19135104e40d410d89950bb236f25a5c14324b219e45a5882704352d2e1ae8dbf0c9a1efc27686031b6d04a609490a6968f4ef443c4b45842a21d24b3c60d04fa0a6c80089670d752d0618290ba964b12c42bec57d0a120cc42994b1982ee474a587c5970abd2bd626a816495c3143c8ef858109a21a5c379855283e72c6459281f3078e0f244b98b5101de2c3c1188227168925ce1e383c3277d07ce57a8ae103e602a45a041f396322c945a38b19164a07cc5a8897316324ca4592497396322c9421a842312e62d3453ac4bf1c4604824b9cb0f16322c947bd8b4b079a397457083f909d60bac1878af5078625cc2188423010629d41a583510b5e086a72ecb19164a486458c8b25168f06f45a34e558b56150a728c03d26712d4e257817309a613ca27ac4d109e92c665a9823316311e6e175879a96a72d4c5a84e35886a108c0904b538bfe2d4a58ccb19168d386e0908dfb81d6047a58ccb0f02222c626f4c457069d327e26a91db265a155261ccc39014a327a651cebb195606947404c7b98f6069c0d5819d1c1d31ee63d8c890336328a63dc19f035231ea6edcfa9263a40e26dcc5b7077d369e260855a9b470e741d08a789a8f0f0c93b4d41881e3f52680c399074229da31ec4050c7a0dba195c32b19be3ce41978f3a86570cac7a3832d19e10cae195833119d130661c98c1899fb0e4c9d64cf9948e0abc53240118022006c00e8f9e98870b941ec4bdd8a1e478c7d8818897a750046d34bc7817e436a5cac5a322bd277e1418f6293ab102402d49418c264d0a3cdc02b233500de01b879a91e706dc0ad45e188961782478c1a71a810e3e221838e856b12e415a483983723f0a409c1c126151fde0308b948a4700ec93d407f80fe148a3f9c45317a51fbe07a8f8e8daf083436b47e981a64a723f2c4491fd51f8614191f6856b00dc15a47dd8c4e23cc93547d5842a40ac14e83e927211f4607b844526651e9e10a9309053e105c9db86ba8f4b353c0d08c528f47115c22a82ce8f3b07cc9fe479b8972458c0ac47959ea239440bf8c2c8f1f12cc5e7477b845a08c472a42c588a60b123b5c76b0ef638640bb8e408ef705cc0b78ec88ed739cc72e817d1bf51d8628c8bec8eb346946a3415b82ba056c2448009032d1a2e25991cc8bc30e0483344959b4612542be85811bd112566dc85791b6d0d662b993ea847b0e241ac920e825f0f1470d40f581ea17840978761047a1dac24d88270d1612542ba877f0ef6) (ReplayFast.packedGroup 6 0x38dc6098331035a00dc0b88ffd9cde1b0604e84b783b6348a16ad1eb1ffa47ac25b8ebf199e1b0416a5195833249f216ad2b70aee0b5466791eb096e3afc71b8c01097225bc34286f1015a3c4c2d385971e323c840be84d109e125be71b815911e205bc78c8b3d1cdd0b5666791eb096e0b5475f86c1930200ec2bec04d00d50b5695b929d199e12dc8f58061011a073c78f83311d7e06ac4b784110aee3c4c2588469076e027c9ef83551a461bec1b5919520ea3c8427585090afa0bcc38a82d50d814ade94e8f13011a11a41df507d89ae41f2955c5d902714a7666784b724db02b475f525181523afa8f5c4b721473afc9368cce896f287c25b4ffd9e1200f48514a1f81e203bc08c44b7999e3ff425b8f1f182616bc7da44b78aee304c046846901563c4c2da85a31e4212dc1aa83b6896f142478c84d1182612dc7848fa91c6e43640d6868b0d8219f225bc4d109520bac25b8a1ea3c306642a449d180e201bc4e8509d8156304a7fecc13199e023423483bf1f6b02ac78949d19dd2348a197c32f06623c4c4bec3051e1124e60ed8e6e8e43076c7908fb51cdd1bce0f78d22811b23940464697846635d226ace37035a333a046c08d209e1c82122c2e5076d0236390808d09aa3afc34b909d0de6091448d872912051fa62f39250848b083c95f824513791bce95b8a6c8d2f135475f88a5041e217226ad09d0fd213543348efe89ab15dc12381df03c2074c0ec8d231e423a5473780730a1e13540c586970de6022c2aa47e9a13a229446d866b8406221c8b882990d66401c90f88d8830b158c3b3408d8e42023475f8169927229a4109891a811b25f40c692431ffa03fc0b48eff263e46140468093012e19a43b98fed024102364be8169186610dc0c68eff1d2a490c7fe83550332091c691926700e606140ee86951cde19ac025808d0cd34ae4536828b137905a64be818d1d2a3ff41aa819901fe091c0ef81e103b2348c79092671cde01cc0c284d5086e012c33486930d2e09bc04686550de608740b487e90aad1c864e8872089df47ac27746918ac618ec31f46698a1e19a434881892343066410d5163a65e3c627d0c18f1f4141e68b18a3504f227c27fec3bb1e263ff4555838115793ff61dd8f1307324a72390c72120f13d4684c8ffc8e43239439042c5858a478495547238baa4b42390cf51259e4b842f586250aee15948758f210e423afc8d092d9041e3fd4481472184ee080c0ef81d303b20a746918e951cde1acc02580730a1e13547c485530e461c8432a869102d22d7c0c552e1940226f47fa8a6a9ea34b3c2f5901f0c1e3d42967c2c523c2229295fc17702de05d478c922f1c6d478614a91e11dfd4aae455829510fa471c77f4f51912a3d444435079a5564b3c47288d920f24afa967d2ab11ca236c452889504fa4b82955d2ab11ca4b949678a6914623e743df52cfa59e4afc2948a33042a03dc98489eea59f4b3c53552e5949e285c555821501ee4c244e952ab91ca4aac970c2951dfd25f62a4897d1e3d4b3e29492bfa1e63c7a94ec3bb15360e34789527788964e9a936c0a9182547ee44f85291151442e74a81a5199d0a2653982890506281283cc8d70a5222f24bec97d15aa442c556506d83d63bfa7d5cfab23bd3cee79d8a4e82cf12a40b3497da4da265c294897c8a9b14ac2988ab2889b11341a1854c97c7122c5f14e859d0a41b40cd90789ec347ec44f445b8c1a116c3a68f609b23069c6c8526d8a5614c4555526ba62e3eda934c1751c0549367eb8de29b5f3dec6d74c89991208bc65e523ba47648f6295852d14a548ee537853114a108d60aa8234a03b0a2c80e522fa02e304a90bc5d914c5483e758822d1c41293610c8a4ca4032fcc04e8d14a307067463443d987b2073a3e8c27b0fa11b8e1be86e2848b0a2c1224f3d8c923cf2632c43118c9185e5a491828a4b185c2924fd589523f528a1c1a327c9004600480108f3b4ca43ce4f6b8afe3daa4eac3fd13a9041630981049f7b00a47de4fc386623f0a3b0c1bb0ec123c625788f0866f112c19b4c6782f2319a699c5ed1a653cf65a493ec993f192479e4c65884a450a60ec4af18c92e7e0308c1c87df0a241f74971973e2ef4051897086af0d5c64f51f7813e2ea22f7c5ef203d47d6149856aa3c7307402e51d584324b928e9c36908153fae37c92089dd708549ab4aa385520aac551456b9dd615aa6eec3dd1fd5370e6ee8d93045e370a8e6c25320651e9e13f87a6a263063489842c5852a45fc77f40cd819a0b128dec5db0bba46928dcc27f13ed469681193c886b317ac1ac51a1841e24ea8cfc5d51fed24e610a8938a337411c81151978ac6484a8c4d01108e5457630a9374a16f17b43c08615216d42f61be90bd22b945f682a86170c2a1e0499d517b87864c5c7dc50bda17a11c28bcc04306251d2e7bd874a9f6f3edc2a251778bda17a44cc517185020a0c4435163850209f44d6515b8a0a0f5a8a0c4090c09113e22781cd06a20d3c1d78fa69dd3075474a46b99dd20842059c0b30d7144e62a091d4a2634c6c9394105852204141384679a1b219e21e8c0f50c9217ac23285050c02156479e83c70446004c06a83d0a25f3fa497850238ae603d48115129a092430a88fc5bd08ea16ea887cff513d532ce6598c49014e33a2885c52d027143ce2f591bd2149))) (q (q (ReplayFast.packedGroup 6 0xbc41280a11e2637541a18f0905460ad400280c101d635d20bbce3700da05dc8d6422180da38dc16291ac80db38dc1108e951e42143c001806f064e01b2110ce3704423c642578f210006075469181771cde05cc8ed86890cfe472c66742219c6e3c84001806f064e0b14110406d999e274403642c58006009c2d48e37058a146481d42c5804e3c84001806f064e06640da8221999e3a544e8850f00db4f7416a4027804e01b40cc9219010901b60138f1f2216304c667806d1b81021626a8f1e80db075400140279e423c7c284800300de0c9c1108f1909a215e47ea87150e320d4c37786c5058a009c60980851d2a2f048ef85551a4601b41aa91ce810b262c0d884c909963c8c78484b5265235d2013cf2100de0c9c7ea871b0cca1c540b08027028e39ba013c00300de0c9c0e88e95199e01c40138084858b3c8403783271faa1c541a98161000638dc1628e951782348c0ed8e6f02e61c4a16ac02f0d0d0b1603783271faa1c647ca8e3702ee39bc0b99381199d088678f8221245e000c667806f064e009c16281b11f490b169f08e94844338dc78f82211826180407786971e45088671b84b31e42000c6678ffd02e208820bbc1d1000724e4851800302ee00ec8ca817700061314851814d00de333c1a18f0900620d1475f8327065e3c842cb82d51e3212b425b8e9500e2021436486630cc20b9432a83530292091c2a38e6f1632348c1b580f5077a11ec16281f50ad512de1978f21199e143475f432f82ee000c26290a3007601bc66783431e1200c419382291d2a06e47d6422980e23eac042400382ee01bc66783431e12428c75f8c010006198c7ca896e8007000c790817700de300466783431e1200c475f8327013e021469180710451000e0bb806f180238dc66783431e1200c48518ebf064e25bc33e868302c2199404f80851a46000c0388e9503ce39bc0b791d882ef3afc0bb8708845307bc74a41779e3e12e478c84a91d7e161c851806f064e333c0d582291e420cbc737817709a612dc74a850d83de2602197c051240508a678f806f21460cbc25c8ccf0a1a3afc0d58f190b0e0c9c28484d11faa1c54114816106a61bbc34d85471cde05dc58c871315ea154c10b8d231d2a0a04836454780760144035450da1463afc379897c89730cbc80b90a285ab0c2416a44b78a1a448c346432f9e3e3afc71b806f064e333c1978e6f096e3c642c3817d1f2e14242868f2103d23a52197c02f1d7e06a4259806f064e05bc3c7867d0d0a0d4c1148989065d12de59e90a2865f027c9aa84b885ab166c83e42418b6a0c241df408d872e368a037cccf05aa01bc784824109860cbc1828f13011a175c936408d80de3c241978dc71e320b541828f130482130c1728ccf1c6e02340cc8c010342151c74a8f2103aa15fc69181d1183a39ba046c06f1e120cbc6e38f19199e0b541828f130482394422a803d054e023493684af199e00bc4e884b70cc63e545e781731cde053c0288f771c3512de1cb8084865f333c609925100de3c241978241037e3dea197cccf182609049288e37199e304c19780ab0e423c4a197ce3724fa304a120c06f1e120b541728ccf1e3e09041828dc7065e23a478c8f1f1e2616146678e37035a1ce473784b7039e170c4bf44b7814212da39cc17316a645ac9c042419e3e01bc7848ccf05aa23a412042b3a13a333a120cc1324a238dc0d68c1305ca0234234909d1e260c0c78c90d9013a348c5ca8f210af245b2037c2d5199e3ba4120803b00de3afc3798f1f232a0b5477482e5048201bc6678ebf0de63c7c49c83091e3212b404684690e723a54038809f1a460acc790858109a24ffc8ef473980761ce249ccebf0e13333c0568f128de70b9419784b11f8606ac34080ad0d92027c38d8f1300e2348c8f58e9480df0904774806f1e3e199e26285d7837e481a037c2411dd20b541728ccf065e175c78983091e324d047e186810e3612c404684690d923f540378f21172a348a2ebc5d7034a3a540ea80a11a45175e7e186810e3612c4364934f00e201bc25ccf210de63a52120cee9199e0b54172808d08d238dc25c86671e3e090475f80ad1e260c2478c88f102fa1a14378809f23ba348c79082b38b2e457a120cccf05aa3ba43338f1f1c6e09040d08e9503aa348c0508f130b5e4a82120cccf05aa3ba43338f1f13a238dc25c82e5011a11a4364832d1e2616bc17f830907763c649508e951f323c8426882b3048205cc49c42418a1e09040ac42b39e42143c25c8145199e00c41518d2306ee2f0421284390d2604843628709017e0acc2eb87249f332e540ee8d231cde05cc241867d02b11b260188f990561199e71b803105ca0cbc7e181ad0d021b2438d8667010a01c40378e951a4647ac78980ad03aa3afa8f5c30903de3c647ea8f209dd3333c609925105aa47ac774929d0b5e4a1a94ec1bf25393ba68f58c13199e00c416a82e51e3e12c41988fc30d021b2438886671dd206640d28e9503a239bc7d28f1902f2134c04e84f31a4615e40f78f20a53b0ab47d283129dd302740428d2300e23ba28f5cc13199e0b541728e3723d63c7c0558f130e4249f60d08e9503aa370604e8d228e43274404684690e423c647de867d06a602746918b9503aa3c848ef8e948e4316bc04684690976370474a809d0776348c1b58720a3d7) (ReplayFast.packedGroup 6 0xfbc8fc89c28f23112439e46d1878649aa1f7c7e107dd17c662c822d19710fbe8e3887c86b717c41479130866f14ac10593352056105c95842579fce0fba0a0c33706b611443258141026e1e0c06480c30c06095c0ef879703e2053437a879088331ac47f38f86866f4fec1bc841902864fe489a884906b60cdc23c83af0da209cc98a917f052a254c44d888d11aa087c2ec85ff1dd9254e4a984490bb2085492d829d27c6289a368c6d110f2235445c852b276a1d0c396934b09da218a368c4130bb21ae41ae44139ff2265455d841326010cde89a833704e645fc36888c311aa085429485d924b91b46466852912a61764368861c92a7443c51748cd943a3fd44ec4337a7f60de40a1913508a226a443c88c311aa14ac04185d9066e254c18b88b9244623324d4d13513520d7448289eb1ff24aea4d4c983117624162ec86b88dc317644a9407f84c201fa35cd2c520ba4bf2209c08b071a1acc35a84131f1244247f383f30d721b82209c08b0d661ad436c91091fce104c944484986b6106432691351092211c4d488df120a05024d4c1430f7e4fec1bc913504fe26a455984791ea22b124d4c7bf01a609fc89a8ff5256a28e4139835c910303fc2288461074a0c6c845834b1b6e0a9c24e8b8286b70d6c61188808827104c9ae49758aa20e3490848838a5249da440c35b04e61064326897527f21e2c288820b06b91e2e9fd83790f160ea41d2821511020a0c441488190ca221443f88810a5625562ec8be49107182414e86b51fce0d748a293b511751e2e10a888305061e2a441c88310ca22142a890a927691e2e304829d20121ad42a88fe7128e4ed44ed46b9882e4d721adc4190d721894228846101f204bc0a081370f064fe405f80c90186180c13b8095011e077c0f8929106b6008c37a878a90273f5c3f246b98c4a10640a1829522fe4fe46098451102626a435c888512aa1f942ec922308f21d1443f88810dd2111a35cc6b90cee216a4aac883110a255439d87e4935321ec33b8892902726a423c8eeb1025307629486e4902708546da93bd102640f44d349a99dd604ac9de89a89827106432687bf27f230240a081370f060324061860303e2025404781df0cee24cc94886f4981319dc51583b511a10d6e224835a97830e3484c488b851e387220cc451226a193420c8141026e1e0c06480c304ae222c4258796911744d4228813704ae050406180c90f064fec1bc888b010e09dc10a82990d6643e4465c7970132208a445c141018603243c188430f2d106632693fb226a2e6420c88e113ee09fc44582730272082c14c86b30d6a1ac4105827f06f242649848ac7082e106c1d292c11569222e89a89f711c2034c13f8f91147510665e080ff04e604e419ac20b27f60cd4445828105321acc35a900712aa1ac480288cb082a10641d292c111810cd6105828305321acc35a86b11eb24fec1bc8143025627841d483a5139a37dc4eb89e9010614b419a4bc1a26a45fc5e0889911161ae44304bc185361acc8558f5913612e6689a88dd15b61ca43df4b8b871a43e25c4c19904e92e0e18d908b06962f8c9878db70986457428983f921411b361cc852d0d990d6e304835a96a7451482e9300969f112c7f94b4d889622ea59ec0a7015a2e0a596c0ab18752c665c48b9903462e2a57acaf5188a02ac6964af5814a0274672496b987202740558d108ca319444b549d180a24e824c5c381072e29624c4c5eb0c09260605c822292df19a4452496b9e1630241758f00904b25ac412896e92ff0674662497d88ae4aba080c5db0c09036e06d81008f6b03e43da496b92d630f24b7cd1501423ada4b5ccab014e331249cd321077924560058222904b02b404f8d1e8f1f2cb45ab81a715fd18f61b7863d05ba25aa151cfbb05451ce61cb891489670e64557406f80de385c5f9817f1d71120e0d1848284430884259472188124d3238dce8f23663312345c2e5077d120e241867d0d151c5602481668e2717ec074908503011c260318a468de714ac48f46c5884e3e6a1afc5eb06be430a361c42721c51b0621490fc8d2f0ef49cb83be8d1b07740ec8d9a8d0f0e7c68046838f060a5410046518ca23c0c1768c068ccf01c4364465185ce0ba460545d787260e5c49245479d1a38ac0d18efa89e3134c25784f122d6472a25cc4b9169914366908c3d035a341a25cc4b902e605e45e644d59a0e068c68744cb895e05fc5a78fbc897338bc60581711cd512de16c82dd076d12d67868e2d035a3312259d20119550396072840a88f7124c26f93f486d7124c9fa43579dce38b41168d6e85ab0b54021932100760b52197c46727e10b5693d906485971744112413b81ba04ea162c2311969051604d81450ca10ad61fd84330c7d0a8e274896a844308845c8809f1745088605180a9187906065f3806a82ef14241ab414580aa026a060c3530e2501be0378bcd030238ba037c17d02f6302a036c0f11ba1012e17282ca804f054430a8520800b068416a40038006287c6094003999e370400181e3000601bc1938027000a199c609804b1e3201b47378ccf0f363c241a18fb480db000c01380050cce304c3608cce8097000c0138005037e3e92002c0031c6e01b40028d2303aa46b2002ce3704423c640bb8e6f02e605140138f21000601bc193804b23b61a243618ccf13a2)) (q (ReplayFast.packedGroup 6 0x4dc61d81f503be1e5c247849d0ffa150c24a407f82824fec0d98b41028602cc139864d00fe0ea41698273076648ec1bc904d05120e14209808315761b8450e43858826295439e89b685a70ecc91d854914ca291c52982af0106336a144c89f113a228c4aa88a880ff02cc13983b30366193491d854901fe11440a084611b62086c90c8b5d00fd06ce325864d0366049414493fb0286032c6fb83a501fe2b9413a42898366193405993fb075e0e941e082d3070a02fc34182890c120fd444489ff076a26ea1fac9b5076a27e21c2c2d304ea19340d993fb074a04945724289940a291c52e82890c1a03dc04585510fba0fd488b42d3816619340d993fb075e0e941e0814100c209cc1d982d314e629245338a5f0a560834207838509da2482169d3fb074a0b4c29581250ffe295c3c889b885a74fec1d283af06f2291c52e820d01161544169865909da247a1e0ca6f14e229145318a5b081e0f0416983f70f7d06ce0598451028211840a181b3078640d47b48df70be62f9c9d141b381664fec1d283af0c9a06cc13a857d1152227445192bd111202fc572457da7f60ebc059845118da02fc2be868394e6292453392bd111115f605993fb075e0e943c1814108a231b401c80c30afa4af405f80f50c9a1e5c40488890fd515f607a88010f2d06ce059864d27f60e9413983b3184606cc454441388922d320d9c8a71156228c450852b08921d4c4ba40b38c9615f410a8683016615f42098143036645fc14a86a70e3e14a46da87071bb11c7e46688c28d4f238451d870113ed1a0e32680b30826050c23c8b288afb104c059864d0366237c51c8f6315b5133635387828827050422880ef18d902ce3268273016606cc209854927f60de410a857d06ba4fec1bc852b099915f610a854902722ad429684cd84364952209c64d04e602cc2a4814303662b6c4cf8ab30a9a4fca059c27306ba05040d9814327f60de43268c2304e622042668215016603fc6fb80610afa104c60983370116034c4f144138366050c3268c2301fe4fec6fb814106f209cc44084cd042a02cc2be806104fe085420989e3276a441c5de457d920a2352059c06111c22b1c04591b901651336030899f11be268410480b308fb09fc3df407f80fe31ea19ac52b0a6222fa100c18f246906ce19a862508a21184100810f025e05040a18c3915f2488c23c80cb18e6038401c8275052a45fc8f993d70afa0054029871f0e0e4e3c0d98683163617dc2f984cd08f91c7e0a0814308a22be4911820123e6014c01c93fb0afa359c61c864d066a118431280cb0f1611e408780e104ea0a548bf8b1107f617dc2f4881b0e3e18640e1843d18ca1252588c0531635206e0a0814308a22be4911820123e6014c00a803927f615f46b3833508c21894065810f025e11e4639827507f617dc2f985ed0bd21c7c30c84a5087a133463281bb23f91e2e6048b98840311840a08451028630e43128af9066a0a5413a811b086a4fec07485f913a2102c1b483670f1606cc100478b8282118422881431872189457c8335052a046c21a85f927f603a4205836706d227440ff433582862be423c864d187203fc1398df706ba0cd440d852b170e1cec803921f0f152be60a080ef15f24fec0a0864d188a0ee417f8625187211848bf829501d217e42ff840b16e21b9c588823116c93116312864d18722be45944c0998121efa594c14104ea03bc572c143210611440a0846102360a5421a843901fa2b946228b29206a3da42f98180988b1c1c1a8803d0bf20602594c451023610e484180f5028248845948351007a0b347ff8487091201442ba81fe965306ec29c920503f92be60a080ef168d20b657c81a11651206e3df82090a210cd619a8b989013021c3cb882d103620243db85e70fb930ee06b83c90bf2102a61cd3fb06f205040308c390c9a4ef43c18087026e09dc60987be9873308c3c18087026e09dc9fd8379028201843268c13146e18347c687be98270854059c0b305392f963038270977b0e347e84b8ba36e03925c1ca05170622a25c3c609228a2e1a22dc0f708b5287650e8a6695772aec5244b87a74e112445d4b83876a2702584c9fb076a26da55dc73d1369287645d89bb08961cf445149a98f5a1d8c1da87ca8fff18244ba8727200e2e2c5c3844d811621f20a0c64b135203e409f845102360504226864d0ffe180c50e49a98c9a26a455d827304352aee326844d0282229c5388a2794060ed43df49a99352050c326844d028229bc13980ff08a2046c2ff83b327f2485c48e93bb2652055c70f49a98282050c4d4444d889a308c22680f9027e114408d8603028211840978a1d826e1e0c06480c303be1e5c0f8814d0dea1e22372c5d90dc921262a88a4b114226e44248a5c889b050c22649a9852a1f84446cdb518d602a45df444d8282180c22682731119254e42a91e91215223614a87e10de6084c6da81bd1bae2efc0bf8d928de7215447c890b076a2482226c1410c9a180c2ff85f9028611441d9820d08c21bcc2938549261e113413a80ff02364a6c10d8bbd111a1bd498c8b0900b5223642a891f11f224643c889208de71bcc13a484988961cf2379c45101fe046c1d9820d08c20324071821b265236ec5de8c7b02a2064c84986f31a3230ec0d68d048de74ca41d981e700b21bd43798b5c8fc3) (q (ReplayFast.packedGroup 6 0x4e413a844501fe21e43ab813d1bdd21e613f93c68eaf40d46cb84c710d621e43ab888290cf21ac1699127127e1e7c7ae90130e0609dc35e81370542219c43c907b168924fe1698679224e21ac6cb9035098e175409c827525e215f407f87030c0e1af414d8277026e4f6443c88838bb621de2f591a4849f09e410f829b0d661aec3549037049e11ba43ac10f068d21b6065894290cb02fc4ac467990d60b4c33c80f902721114432813d130a2b9c37c879f1fce176480d887690cb433c33cc3b312ba0b4c441867910ce263c3cf844120f640a443a46798766220c432895d0bd611941698279043e416c809918910ea1e7c4368649078611546d7903525f603340c0867891070ecc1698979131e1e7c2068883224e24fa441c2d312ba0ecc4c7879f1eba1be47f3840d088217ac309872b1106115c09c85d9224e18744a38945232e4c0a441c2d3131e1e7c4419020931f11540659021019640d422a8daf24ea4cc46fc8d3492f30b4c4bc879f206a04e44c3c5d5130711149fb497984f60b4c220840d24b24caa4aec86b10f2261437c8fe712f2260c1d9895d05a61e7c206886b224e25424aec86b08aa40d406585d502724b54810895c92f3261437b8f8905a625e43cf8441130e21ac1698349011201d44ae827b054a4e640438f6f133d261e16989790f3e115c4c286f71f12220c435811d12a203fc88a497990d60b4c81a92fb0baa25e4208813921aa0d244ae498590d60b4c7ae847327be1e7c4c192fb12f1250e07f894292af1964141829a90d7263c4c289570f3e0b4c81a85d5027218244c3857d0e8a104481b886b08e64bec436498582720ecc169844512ae1e7c14186a71309263e4ab879f08aa413c13a8b86930f0b4c22289570f3e26169cf903492af0b4c80c8138929711049cc4813902641ca441c0bf25561c92169c2d307650d76228807f23150b4e1ae82d28cf3180433c487391062752169c2d3219e2612169c87312960b4c4ab8f9d076526164cd82d312ae252c1d9860d1f191abe07b86ae85a70ecc4a582d31322266a169c9850766413c43985eb20f61cfc4cb8987042a0b4a4c2d04f10e60ecc13f894a92931114873424f882e1054127479f8f3e263c1ae83b290e304fc228807f23011e7e3cf88710f0604dc0438277076625244c2838b05361acc35d86d9206e47424a4c79f13e621c23cfc3b30f3e26544a48991a77a04e23d0c34908e622ea3cfc3b3129204e4222827f01a61e843cf91270536414c1f386b30d6a10743518fe70486187c10e85d5193e1e9c4c84b3784062cdc2c44bb78c9e384a5ccce7319f52e1e065921a8aff30ac0b88e7c8af715fc2bd8e491cf205c46134b839db23b847a9858b1e95206e0788dac8b0b16147648ed30af63b522c2c81b0b0a15fc76d481b90363b2a2c4cc290b0616247a74b378b02162c7a24b0396062cda5aacb5516752dc618e834e85e7021c1794b659b3a37c40d68c7692b7256c9b74b5d8c1215f25a6c42526192d067d09240965313b4235839b1cb92c961cf8ed0951f464c0e74687882a4072046c08d0d0e2a3c1c98aaa915b0e5c1ce88ac9637032c08c4b119a3a0f061e080a301523122584c443088222ea48ad033229e088a440c3971101195e48a865695f336fc6d28dad02ea148c5e24ae5887210a41a54abb80ba277e73b81791e8527564ef89d51cc649a2559d39d01360514009940694733b0460b80a919b128766188c1b079a2eda4efc9d517b605bc5f449d597fa398c71049bf8686073a4bac97525ad26864af8975a77200fc0e249559c5608b4772494f83563ada482c0131c4522061d088be8b1f163c23742f38742084c03184ed1102471417948e1842641a2191c3a1137d0246282912b00d2019c011809106464312466c39d26fd22261c58a5a9107180c37a488188d60e6c276858e909300ec948481b8af23b32404c5ed21211ffe16b906f21890f667d483d881630dfc05844f182e613c2114c19d04511f8694b8b40890705c424147dd83562c92080c5e90201100e20189d48f67118c8be479787f642da1e8c4fb07a1113e03f844e8f23369ca06478b888642f23a9c07f248d1cd689e8c8a8e3f026407a87968e0f44fc94a8c808cdb0a0c336465985061962379c38b14951b968288edf23451b866578e05212d1b5e0ef81f50b791a9e39d894f0e891a0e65381ad1c2519b614e86598d66277c7c49007082e105490a464b881a47c22bec445225d154623986dd08e60e5c37c86b125d51526104932a899b0e741cb8a3c88b740d4514440fa06a29821fbc7b313f902c6106808301160c5c05886d70cda105c39a43f5851e3dc212bc2571ef90f3e33b87be870b112c1c243c1a3ee2e721d7cc1b173a0cc461643a582e62fa21c2c2af081e176483f83ce85a72f04830407f80fe2392144c21524b506ce04f80ad1a5d05068bf87e08167336479680ad1d8101fe32593f927f60de40d980b300fe19340a084cd0fc20e941698b8308260a245138529143a1b9455d4289913a228c45385d918390506326807f02864fec0d980b308a20504230806924460c2417f82890de61f841c283a594e6299c4e188ab140e104c9e0438585a61f841c292bd074a289c2948883109246ba1d2c8a1114e084c9be4385940a29bc5328a5d08b622a2169ca551612227a144c0f50f06) (ReplayFast.packedGroup 6 0x9dc3ba875b10421d7a3adc27910421d6a3aec67904ce25243b9875d0ed209dc13f87a90eeb05440a980ff1c391da6809829b0fae1aec81b87a08ebb1dd43b4875c8eeb05440a98277050620cc3f3873701fe2f923b9c77304ee0a0c13f87c7067219242f590ea8ee7099c33c844505361ad43398b211fce10747df47698cb20a6a33cc33904ce19e43f187730ef21dd43b487c301a6449c14d905308221aec32c8417101640dc42592fb08e2184c40a919706fa208a3bac0ff02a2054c13b82831c3a212a3b9c773026e258413b87688ee71d6433c87e30ee309cc09c83390942123c08880cb0bbe05440a68c7117a616b424f46798eb2091c13a833904ce19e43bc87c10ede462440a476f82a2053429f821903911da61339013105d1d962ef8649093d1d66250814d091e054c3ac80cb0bbe2e623acc14d02a60fb2365c445066e082c1f4932a86731b2c133844506721d6481487de8eb31b2c13380ff09461d6481888468ebb111400f800d0036005414d90130d6a19cc41a8fe7083a41aa3acc2670d96255c827844520521dd2365c33904ce1f8c07f904f0ef2128c4ab884a894705440a9888a8673003c133801f001a128c19c88430f06433c04388cb10962a943e143398946433c25182670f8211142348151029a053c0a9864f0d96087c19c8e8b1c52399c839874d0eaa3f9c35e93a7053232fc0b791428d97128c13387c1088a1b1e9cc87be8947099c25189490cf309ec7b387c28947128c13c875a8947099c3bc844527321dd224fc14d02a611e66ce8dcb045e37ca19cc847026e1f1c13b821f20b50a364949382850f05e45e44267850e099c14683390ee211e410a8821106d11e6143815302a2099c14683390ee204143ed883b0f7609e43058b510532105c35a8fe70fca406c9308828867305440a983390fb603fc445433990763fd43dd428d8ff20a1e89a8267850e0ce423c8267051a26bc4d480ff100201fc0a187ad15ce378c3fa874d0bb21124700449b8b5e0732143c33908f2099c146887100fe080c0a6815311ca050c24d849f01fe0a1a24fc7a908be1f8a24dc247052a3b94715822f0bfe3bf2146c47900fe054400f849b01f2127c3f3828d0d8d127e09f87c700fe054c365449b8f8e201403f815309361f9c14a8c4a893701fc0a6815301fe050c143cae7204e33ea133c47900fe05440a9827704ce0a1c40287e718961f1a143c15102a611e403f827704ce126c3e582870f59126e0a8815300fe09dc133828104fa1ea2246c77b0eb100860a8814d02a6008219cc33908f320fc41d87f9277a1eea1f6d3310bfe34fa19cc07f063305440a68339227e04e20e3c1c7063204e21e2cc3302710e9e228807f027e4582154c00f02a2446a153d19d128504be007807f055604640648f7681eb09cc09c40219d0a381c1188e4e803b11448594017a2920012007c3a7226a123424f82a71b2e04bc2ef8021044e003c00b87bd0f8a1ee439b85d922ca182c6e98dc9163a1eac1398fac802f0e9c89a848d093e0a9c6cb812f0bbe19e40078021003a005c07a876f0eca1dcc91484490bb240a46f986490eed03d61d385eb093e128c24680f510063fd48d287cc81eb0e9c89a82a71b2e04bc07a82a9078a20f441887a7108a456c7f79197101a205c5e39236878b0e9c2f5848d093e0a9c6cb84a31fea0f148d287d8878b451c06883ad8892176443c43a7891a127c1538d97025e177c33c800f0042007400b83ad100e1dfc42687c9106a09fc2ec83a700fe374a1d6c2a71b2e04bc33c80f507da01fc23c83ad27f60f1408c43ed87da1d7424d876515c61eba3aec00f0042007400b92290f8a444c418449ba0324ef43dc43ed8f7a20ac24d87fa874f003c010801d002e201c41a901310810aae03f90e8825f04f415381431b2e251409782ab23fd04be4a2848d093e0a9c6cb85df0042089c007801d002e1d7407a8463021a045409742ab81ea050c1538d97074e0aac154887707da193c2b392a31692021c1bc879f0f7a20ac420849b8cee20f21f6c143091a127c1538d970bbe21dc07a83a70042089c007801d002e0fb42b38b4915464a441bc80871ce609cc92c879f10cd0fb6153849b091a150c1f6832b0f621da445d8819222620421f6c37907d921de246849f094621da3c6d24302710e9e24682a701ea118c155849b08ae37f41a583a70a8a1e34139810d025e251607391468f2700c4114478d891a127c1538d970bbe0084113800f003a005c3aed2911ce50fb63c683b30dee401c1f6875d0ec90fb61d987030d7a1bdc58480f505560aa41f687af0f921e7c9e1808723851e363b987bd0ff621043348f590f190fb68f6880707da1e4a4a1cc9d0397072c09c493f852a193c0a08dde91070a540a08dc290d7385470f82311a79219e3de88410a2220f23cfc3b30dee3e24803875d024e4c943e4475d801e008400e80170eba48a490f877e8f1b1acc37b83b3144a1e323abc5d9071d19e6007802109461c7c3c143c581ea118c15383c50552038c077840b0bf217ec472904a87672c2423842d39b56460c6d941cd839a46a409cc3b30cf2438416981390f3e3d7438186bd24b20a8209cc1390cf209d4433828f0ead219e43589508eaf17ac30980ff1b2e0a9c81a90fb27b2409209cc2d310ce0fa4206879f206a1754065867905a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x493a096c7bf01a629a413f820901164034096432994d22b5c3df867715a908fe08e8a6902de193c53785eb0f7e11147fa8a030c261cac39f8a5a823b05bc03f845127f6050c89a87b106f208fc5388a6f14c6176422487bf144e0a2c6f1873d01fe1d343a8811d09ee1b6c05f83d507a631d41f28a4521060ea45288a5b06524a2211fc1430f621efc89a80d3047e1fa456d423f81a64ef41d68ad082df05bc11f83a7a19e193a11fc87102df229c1d3816f027a237489a813d11ae08fc3d6869f0a16217a34fc4450d6a1aec7f3903720363d74931423fa26a235c2f5873f2486232409c8deb046f1c0c35e925282df0e9c867885f226a23743db88d70bd605bc9fc88d082df23743df85d9081a1ecc44b93cb04f21f9439d87410e8e1a8c34f86bd047e08dc0b782988f671cfc07f9243119204e41028fc924fe1eca3dbd13511ae02fc065916511a11ece84788be879f3b3c6ae82331c310e9e1e788df108e1e0c32783a70f5f0324061871e879f189432788710f5e1ec41e788d08f6301fc58d43cf879e23723d7c6250286193a3d6c13d112d1eae5ce8cdf192e1e6c67647a998ae313c5c2879b18b500d601a8d9881830584060400f801e49c2048c00f01210a8e00782a28c7b003c31e4643801e190a013c00f004d0cbe007832e8277003c09d47a1801e44a23cfc00f22b91e5e00791f48f2b003c82b4791801e45da3c4c00f22711e0600787968eff003c3d94535801e14d23bec00f0f0115ae007856a8ef7003c4cc4779801e34ca3bbc00f12d91dd6007902481bb003c06e4773801e4c8a3b8c00f13e91dbe0078c9e8edb003c4a04769801e2baa15cc00f05711d9600788e68ec7003c92b42c3801e0b0a3afc00f21e91d76007924a820f003c0834123801e048a2b4c00f0ad11d6e00790928eb3003c7f64559801e156239ac00f1f751cbe00790488e47003c7cf46eb801e3dda30ac00f0c291b46007872e8d07003c7bf44a5801e1292011c00f004519d633a937103461a0a350c48f1765041608291a68cf32b7402d467180fe193a0c6c18d027118be3df89c10a5226da251c2e50a0d12866468e47093f02ac5ed439b87362bca24ec43d20aa11942ba449796762c1c0d38b6287bf4c5c36885450a322d521cdc19d16550ce67ad8253017909d60078499001a4ea49258274866b2bdc59381a716850bce69d819d1899086e19a821a84eb126461085de84cf3ab465e819d1d1108ee7438d54820b04140d68edd034e041211ccd45035648ca10dc8dd0a5a23020d4c1a9034e06b476e822f1d5906a60828c89045e06a4654410599de06a4658406b820a01ac1c0838b155504161c6839907422a6a035cabd072e2a72010c79117d9006e39a914d1c3d003600680210036200413382750f5a11143b18ff50f9641ec40291ed20160e5c1ce87f50fda307c3f5400d817e008400d880104ce01ac06587ed001a123c3fa82cf081a17641c789590fd613dc8ad86f924fe1fc2035c0ed017e006c3c487ad1002099c06587f50bb2256437586a104721f2c92f823b0271008600d82670042200405f80cb22ca1fd2010c26700361ff400f8801093a0034247802100d6086c3018601020a17643fa8c1f07be1fb42a18fdf2119086e133801b1002007c010806b0ffa1e2424e814d091e086c1d082f3183e1fb42a1852927f21e52179c26700362004250814d091e054c3fa85df12f634fc13987ca80d71ff41018789088a11a40a6814f092e123c3f5850708220e6c235841f23c61bec381852920ea19c43f683bd11c20c6c179402184ce006c0068015004201ac07880e90ffa1e240a6814f02a60e8424f85f90c06363c6d08b1d161a0bfc585840a804303a4133846900361ff440084a1093a123c2ff85f50bbe00843178c1f07761fb42a1908c8043003400a806a803f006c3c4826710021114250814d029e123c00f87fd10e6018407480210bea18042ef8b3f17b20b4419c87eb08222ca219cc2ff07421daa010c14f029a1e2443980ef0ffa00842ec90350fe900863c4814d02a6084c7578e1f045a358a00fc01b0f122004133814d001a053c24781530042180c3008505067220144ea860901de007c6ee87f48673006c01085050c021eb41338801067202fc06587f50bb2256437586a1047241ec3e5433980362004006848f1bba1fd42ec87eb0f1205340068153002a01ac0318bab18050086133801b0f5a053c0a687890dea03bc13a876310362004222814d02a619242ff83ed100a0ed439e87cb0a4e09cc010813884eb006c3d6880104ce12842478961026e1fd42ef82770bb204143248805249a4dba00dc27500361dc43ac4275803602fc33c826704ea1ea430593b301961eda13ac759003609d405f86790672099c250848f0946032c3b785df0fae1f4c33b90db0fce3f743e744a3817e182c13c93b32312032c3b788ba820b05340a98d86803f17649d9877b1ded006e33c801f001a006c00a875d020a128c13b8723277a04dc91541c9839204e2391c1370ef9128e08282670cf2128c1f3875b081a1c8c419475b8c124002391c1050eba25843be44a3888a404423741058eba099c33c844506721284247875b020a182c39b84a3027a25843b244a38eda1c8c59041058eba04143af80ff0945041613383390eba1d6c0a88153020a404c4b087d68eb7) (ReplayFast.packedGroup 6 0x343cb807f01a2095c14bc3a105130e3411e4257825a0e2c464423d80fe231c0688a58843701fc45e80d1149d06b603f864f1a71068e91d80d1043504a60948e0d035a3282094c1a3034a321a068c0d1025203dc13d833704ae0cdc11e80d10512255c4fb4289851204a41238337047a40d42ed85dd001a15745c480d10ab219243e289d70886439a144c23d01a204a413d8337202627a212bc7d50f7d08f606889490251034619b807f001a03440928129048e08f414a8829025a085481a89e504f627bc2a892f6847b0cdc03f80d1206a2794094827b048e00344f78551089208f412b8649230e1dba12bc33700fe034481a89e513de11242a8812904ae27c211ec9ef051204b2068c33700fe240c2ff85f50baa04a407b827b001a083c14b924f243a1ad435b80d107d20fcc043808b09ee3f9c83a89dd047a04b477589f10ae6430c32289ef086e18ec3f2926705ba27943f9872e847b118c7b787ff13a627241c98063088e0bc49ea89e483033f2c0c04129866e08f420e807f13de03d42a689f12572182419b855102524c022a8c07f0baa176481a89e48a9b10742f5873f066e01fc11e89dd0bd610744f780f520f64f24096854f0b1908f620e83370a9a184c11e93c50f7d08f62a8854d0bd6107430980f5066e003429586cb0e9609dc323854f047a25344ed8775206915462a685eb083a0cdc2a8873f13c115461b091e50a9e09dc437454d883a03d419b855113ee0a0c2a646739eba403c9764551866e19cc141841d01ea15441a489d88ce7111420e833701fe03d400686cb0f7e15342a891e50a9227644f1840d058627aa2a6c6592601107619b89b1083a0cdc47b441d8a9a111435183370a1640a435d90371eba26ac22286b51fce40d42ea861f083a181c339827710361efa351c3371366255c2a6c33700fe26b2094c6b30d6a3e248038fe71fe204a219bc82b1f3a20442a6833701ea034c13f800d224e404c829829b07ce104420b86b30d46090c10e882f0ea228b2417c27f01a6414c20b829b0d7640dc23890350baa21e450792fb072e286a415cf9d10220cdc07a80d304fe404c8298417105621e42ea882f206a28aa417c7a7102120ae9cc8a369023034c13f8f91102120a62b2877090230cdc07a80d304fe01fc5199053082e21e422dc5d50bb2116a2a6c33701ea01fc2a683b512ae4ef4519454d866e03d403f854d146a3fd456c454d866e03d4069827f1f22404c8298a3b145e105c9308878866f15345c4907b066d1d464088878866f0cdc104827f053e1acc2a69309082e4e6497c8b890bd6034c13f873f1586404c43c9261156d153619b827f04120a7c3598f89264a021c35d90372612107420b865901a64e6497c86ff10521d4454b8adb1eea15349594829950a2b1c2a88737121a2a823a8d2251ede11cc53d433790521d445c480d304fe01fc19b907b025920a63a880d304fe01fc19b93bd025a082414f93090d661ad420d8f890d624c94043808b15823dbc9128aaf19fa2a4a3a8c07f105204b4105872915b21d445c480ff04fe0a7c98486b30d6a105c20d8f8917821ac49609325157e2ab4043857326c120a6394807f15b2208e3a893c4903719248014769801a1da45c448198a5603d240bc27b11d51636937838d0b191c5e38b8437232d20562248f7c902317543b7480d8952134c0bc84f29017419c68b809d1959201e2628272900b13140844589994a3b740d28cb084cf39fc13381a5195116162c28b370b0e1622401c77d17b1200627484a48ffb01fc5278a6114d629b41c28a428ff732fc62f823119e91fd66b28eb104623b8a3f6c18f01011fae52e85d914ad1fa67058c85033a38623f3c2ad0fc73f6c83147df81f223b23a5cf5d0bb24b1a0ccc783011e02543ac8c6c8213066408446a183321a82153c199054d0f7e0cc874a80430664010420183320f7a09cc20102711f6e5a081388e0f066438347d9951e04e23ebd15902711f4e4ba81388f9f268409c47cd937e04e21ecc3d902711f2e8ea81388f930664987435b86b604e23e3c19917c5009e0cc80268f8b293409c444f889e04e23c8c79102711e263c481388f8706647db47bd833242223ddc19927cd1ee60cc903a8f6f06646db47b383324eea3cec1990f39056e0cc815a8f5b06644c6477b8ef604e23cac19926511d460cc902e8a4306642904741a47e04e239ed31302711b6e93981388d3f066485c454ba7a204e22a2d2d70271150657481388a7f2cd409c453d8332467229cc199227514de0cc8f9287cb14e409c41c3838604e20dfc1bf027107060e08138837b06f409c425f8332097a0ddc1bb027106e60dc8138836f06dc09c41b1836204e20dac1b5027106460c88138831f063c09c415d833205721eac5370271086610c813887a714fc09c43ad8332152a0cbc199032d073e0e781388653150409c429d8a7a04e20e2c1c5027109ce0cc8544823b0474472412d8f7e04b409c827315ae490c5188ad5053a09cc8678ad6853b3fd446b42738c4a193c001812d027229a41398a31053a04dc46b90590f7d0a763128837053a0ca43c18ac90f2a258214ec12d027209cc3128294825b0a7409688d714d204dc3c1816f03be082475f429d971204b482788d6825b04b455e87bf01a629a413f8209075a28c414e86b31eb2253456b43ad8412)) (q (ReplayFast.packedGroup 6 0x2cc6f385ff07010c9605981c30b4a391c2d280b3064a16941c1c0b30222379a1c0c1c3016604d41c081111b290e060e180b30a7509c61c08c851c1638647208e4300e22b820bec0b303860e0c138817d06c7180c300914a82fb09c41c180b3038607041b18671083a33a47688f431c8e13040be88f1095e157c3428f4b0de23f021b1c36304e20e0c05981bb03860704312846509be04d48a5854d166232147058e191c8201c45708e430c6609a22a6c0b3070609c426f81c30a7704d4088838089bf17fc879436384e20e0c05981c3084a10c421584391f72130420e836302691076338914a86c706ec1c1843911161094218842b1f721304138928d01b602cc0e181c1229617e48bd80ef00b609d637a848c84e30d8c9f78517097609c41c181c300fe0eec1df90ef012e024c1818603001a1d6413a823c87e7044423c436384e207040dd841d03f607f41c180db09be4a34006836309821e841f944dfa51a01fc338863708ca016c21890ee86c743cc1b1441d838601fc1df81c101b609c494680b30376003498c81f9083a19c42ff85f908ca0a3c81a848d0dea0bfc07480690776102c1e4800e891b111c24680d1123e24644bd890a891b218442d897b10a5107606d90f307e703d414a4363838619c407a8392847b123411e427184e2157c2608383038601fc07a84df06c6107424643638a264a3494083f30ce215d430c846306c62c7c13444df8abe1304289928d2502137c1f986710aea18645b68b6b06c609a21f9c07f07e5137e03f823d083b19c41f9c573077508f6714823d1ded09c61c181c30abe13041f985730ce209c4076848c87e701fc1dd439382820a5479a8e3b045e3bba1c4c4d709ba07e21c3c141065f3cd471d82331af1036e19780db07074a0407a822481b70cbc06d85a70b5603d493a82250b9e181206dc13d0166379c2d28577065e04f407a80b3038649d411190331eb6036c0f88d95070608cc6a58c5909e235f2197c0b3038600343c18095011e0cbc86787590ce216ac2ff8135826a391471282311a850e0e6738f4109e239d209ac1351de208b46bf43819b8a08bc6f2432f801a02cc09e8783065e1e44006808f012a026423380d7026e06643ac80f30846115420587ef27521804249939b20e10cbe04c807f22e90c966c0822d1de50a267238f4d04663602138cef71c5203b411ec2331ad504d611782331ad103769ce8270816701fc197823d026a02cc10d8aad01ea285c1c48a9b00d60e1c1ea8a770f060254047832501ba22ec3f2873b219e401c557921f13a5037623380f9001a0f0c89287731a8e03742e488090ef502ce09a832f01a202cc03f83d3025a0e7c19b8289268a22ca19bc00d08ae066209ac23d065e04d429383a107160e041e9912d066e1d2c97d8ab687030e2c29380f5153e284c30593850e8e1af42858926826b02cc1bc838101320dcc1ba8439080e04f409a4381865e034405983810aa24d14440438188c608f419780d101660de4293800d07aa0f4c14e88c1115a1d2c7c182d71176449440180d5001d08f61cb807f073204b41c1838107261c5c410823c872701fc1cc812d07020cbc2938393157e2b0422593a70e76401c90f89dc87270e0c19780d10a4e01fc7b988d911b6112c9d3873b200e487c4434383865e034403f839707260e0445989f314fd0cbe03f832f07060f8e1cb920a87070cbc03f80b305e20e5c1c08a591ee6229407a8a010e2e1074536432f80fe02cc17883d306f2149c0068a53149e1114266838b14963e0c8828f73012e024c18a889f01ea1d2c4fd88bb26ce1dcc1f1838285e3033435582f1065e4d141d08a50865f0fcc44442f1825a293c9a283f284af1cd49e440b384ae02cc2b382f10ae20de4006832f06361e2422b834b09be4de4068853b0a9a046c07c855187420e7445a454d88ae0c6c02090f7018e003c09c929f06e114ee0598567038200342b8878908ae0f1c12b8671021a044482a85d10b921fec05687f489bf0f1c22b8463001a3dd416b82bb012e003c37590550b9a137c9ca811a89bf02d4843432f8ace157c03f867106f22e5c04642f185e202cc197838993e6086a197c0b300fe095c2b380f5065e29b45008389114a10761da89bc87134484355432f93e603442a7852700fe236444a88db250a09f4315874d1fce188420b9231110d0bc6059856700fe03361cb8399025902ce12b854f0a4e033407a80b3072e1bcc1c58397153e2a8450984450c120cba059c0f504ae0334178854f0382149c03f812d0b261654059838114b22afc5108ac108964a14197c27d244d02ce1bc807f04362abc50b8a4f04fa02cc838878285e3144c2bb928d0ae9033612b83d300fe153c29380cd025a03d419b90ad088a188439d90070716296c511933d1589033612b851307a615d403f864f037610740fa84e109be003414b80f9270e0dac1e180cd065d095e00685730aca095c31c863305e2408c2af841d0711111e03f885d01a2246a20ec3a1026e0a221f9c3a1071a29621c4c3c708ca149c22b83890bb6410443a9038871301fc09683370a7601fc3a5812c866f0e2c56142f180fe0ca4035425784ae130425d898884af15942b9800d00fe1db43cb825705e20cdc5018f6314dd0cde03f92e1071229744fe8ff513710bc645288a10712229a12bc5730aca) (ReplayFast.packedGroup 6 0x4e6049813888a731ec0e443f38d3e00120e2d13f03890f86375811e87a3054c2e584a4871300341e843838c7a190a1c0c4010f010dae26284bf0b71073e64081ce867b0cf40e24363884e43321adc1430f610d4e89f833d8b5a0732171c0ff05850aa602f802284d30f4c1a641ad809a0aa2053ca4714a633e448f87091831016e02d814b04d2029c5d0407b80b6017405381ad1741016e03d805a851336cc6c88c6884eb12ec1d6427185663c4a0c5c50f00e6062a134c1ad20ce052a128c73b0e8a3d6481b8f5d114908a661093be8387356c6a480651abd0706653819f19e106ee0f78b10835b419c59e417b88ca146c86141358bd646f2060c90b123e39ec48c40b98e5e191a053c0a701422e3203dc0a51015016e68b80af165900de43580371ab208bc6b14037845a389a00bd119167208bc5bf4005817203bc05c80ed006e001403d8017067a0d141a183e507a606ec0e1800d00fe03d406180c903324c5402d8789078e03041de830f07fe09a4307928b0ce20e4a060c0c90186094400792350eb1016e006807f26420ef416e800f0f3100de0e081c3000a00dc37a80b901c601ec1e9832907ca02e400b805b0ce200141a18327038600343be86051b4e02cc2ba84e106d6102c1e58b3b0ada2dd2059c46325dd016e19e800d08ca408c2b7872f078e09a201bc0b901c6005c03d83e506520f4c00684e30f120f1c01b857508ca1cd402d4037878e118c1b385e90815001603d8017068602e41f2832907a606ec0e181c1001a180c3be860108a600dc002836b070207dc8e683f2800b02e4077800d0382070c03d801707a6180c03f832907ca02e4059877d006e0d0c19381bb000a2edc7108c8d1ca61e4c71f400593aa00146178bfd17de2e740178228800b1fdc09a800519be33cc64b8159018219f209ace971d46395ca078158800b01c400286630cc23e541a98bcf0902062201bc34306520f4c19384dd0f12141c20183c705ca0c2417e8b6315da2cec5ba817b006d036e5b68b3b045e2e02059c00d0eda40cc232860123360ad43d080e309b1005e05981c301b60d8c03d83d3064e02cc0dd81c3038204d43388e4719d23a6c76880171e8504d605c81110166379c006807b0652189405c811101b602cc0dd81c3038217fc8cd827081b7036c05c4017802e23c205cc0b90c0604d20a4d0470f1104d603d83d3017217fc006832907ca19c439a8465064e02cc0dd81c3038204d431990230ade466c1e3825b068e05f402d81ad048e05220bec3451f450526019876b04ea05f42578bcf0cfa0d4c144823319ce3b3c0a48e988513354c62c8d5d00e23f3213acc851c16386471e807102920d4c22e41ad80f60f4c05c867108ca0034194813520460f1c31985ff2336096c1a385730ade0f9439a8327016606ec0e181c10446260422b8013081610f4171833d05ca1dac0d68c851c1639047228e3d00e212ac36441ad806e0e0c6bd413580f60f4c05c85ff07ba003419483e50ce21cd423280b30376070c0e0807f06b606b40fc81fb0c6a0a4c13a828907120f8409a836915510f8622b825b0446415400c8ab28713003414484e908161e244c0910085130fe41e384e90f1106b603d83d3017219c40e0835b08ae17fc006832907ca1cd405981c300fe06b41fc83c7086610d437387890c8e046c09a81f101e20d0c3cc8938835b01ec1e980b90ce207041ad8ba700f6115c1e980b90bfe003419483e50ce21cd423280b30386102c4c09047026a1e241a1939513a2035408d804501fa2d6a0becf41046635f205cc07b07ca0ca41e981c301720d1419e817d035a0a2424983c70ba2127412dc25b22a10e060fa8e10851301ec05c834506860ca40e1817d035a0a241f0800d08f61e22165c40b07921c7a144c5cb21a106b619e8345068608f458b8da721a2172421e810d1a7105f603d80b9067a0d141a1832907a6070c0be823d162e369c86885c70b9218fc21e810d035905f603d80b9067a0d140dd81c102fa124c1e385d10b9e18fc144931b03f10a261c084671cbd05f603d80b9068a0d0c19481bb038200343c490d10cbe0e240fc84e50c0902e603d83e5065202cc0dd81c3038200347238b771b0208cc1168f4d1de6434c84a85cb10061e2432f84e109ce07e203dc0b3038600340be829d00f602e42ca855d0b2e172c1658288870708cc79b42cb82fa02e42cb8595070502e603d80b901b703d481940b980f602e42e8817d01b64f14165838184a60a52165c1c300f602e42e5817d059616ac2e893c501b603d41c342cb82fa01ec05c85d1278a172c06d80b3038603d416540b980f605f414e80db03760704006877b0cbe35040fe816b273a089c00c80b917fe118c04d42cb82820a547958d77046638e212bc00d0aca1cd412b82cb0c7d0c969078d6480f70e04192817d00f616ac2cb829d07aa070c006807f047a369c58b80f509be1cd431f9395096e1cba26fc1c302fa01ec2d5832501b610760a092d287030c940be807b0b56070c69c432582fa01ec06d80b30386070407a80cb01de04442d592e7091901ee05981c1083a01ec1928ea9045a3572192c07b016610742f883251a6e08b46e24325816602a4078805c80f7070c059817d07020c9407a8da707aa07046428b331c3217fc2e0856525163654086811500f6027c684441d8222))) (q (q (ReplayFast.packedGroup 6 0x8640ad88db127a27c413f81570295056e10c820322e20a6435990070296055c49d8de31205052e01a82191c6e38ac2d085ad0b66074c0ef82951c6638bc70484d5048e3dac4c9818a820332446658177199103760a08cc080c70a0413f8862806b26bc11b807f043200d42a7859903ae07740f185a10b46159c2ce806302ae037408080a11316068c6c593410f55040672389df2682052a06ecd311a260694624406380fe246c42a8361122d00d606e803500c608dc2ac807f043204040ab815b14c2228c53281a30b5a13f404488bb01060e5c2988ce282b7156411b807f02b629ac53683fd04a226f20adc219046e1564031803501ba04040ab815b0347391c6ce80f1093e32320adc219046e156406e85ad025229cc4549113138104a6206844108de1be47f384f70bb21d2c1fe853120c6431c52a410180fe246c4908919081a247c2ec8b5c81bb00d40808063043216bc2da85b702ae2e246ce80ff02b617d407380f103462c0c09481d9174e4e544f380dc834708642da85b702ae07440cace4d1c0605e45ed415b843216d42db81570c0a17a42f68d9d04322e240ab85b50b5e0444078815b04b2089c009816d0251056e2db823c820308dc48c81010bb2247a080c559046e01fc48d8379034500d60318559046e01fc10c815b06f240d42ea821b043208dc2ac806302b616d42db90350bba04042d78b890786055c2fa8195006a2c0c0789395174e04a20cac0ff08aa0f0c006807f03a209840c98195094a13a416e82e107fe0b641db875d087a0cec1ed415b878601fc0ad90350baa06bc10dc1a3123506be0ab8d95166617d430080f1272a2e9c8f141a39242256c48f415b971203fc0d1815b1b2d068e006807f07c6068c16184cd0435068e4668d7282b71154006807f056e437c0ad898b0de6086a0adc5050786118c895877901d23f2a053c7391235018e10c8da90cb60f7c0ad8219046e15646d4800b0a7a196c3ca93411b16318c0aa81a302ba129c2438da9000e14f432d87952682362c63181550aee12dc0b681af0b6e0d3418980a70ffa13345e8825f0bb224640318a4084bf3d0479b8e751e920bac63341af8ff606947aa8ef5046236120d1c1a306260c3c2db940a8347080c0d185b7069a029c3fe81af099a3faa0d1d4091d16355c1188ea482b708640ae848b0912068c9a08d8b18c6156411b82030306056c858826104be1444202830f0f3a10040ae8795268201fc2fc836b06f243fc08a843d062a104c53989c114d622a48898a64882714f432d87952682362c0aa855f082614c404190af18b9157e08a935900fe157c9048447148629840318a1c8abf1bdc37c86d91fce147c1a48a5921ba290a28fc8ab07fa228a209c413035e4c1c10d45118a7a196c6d493411b16318c0aa807f04060f7c30285b7069a0c4c05384130ffa192c0d786f908da0f8c9c941af8d323f9c0d7853114aa0ff445d42378432208c2b782370432055c2888c8d1b3a03c45ed80ab013a391c68585af03aa19d2288c219046e157c06889af0ce615bc0ab82030b6e16b427e81151bf223544698511110913f66388c611b2a07540508cf6850f00343be86048253147c27e8129034a0a1c6fa456f84324d046c58c630abe08dc068879d135e142c35d903727be3d7423988b126a222ea2b6c0d111aa47bc285455f935e01fc068855f0ab2236a2afc0d100fe26bc33545599046086211bc237135e111a11bc55903be04dc10c80d1046d156606882190f0608de11b84731eba4f7c42c885b25f6215a28fcdff1c9205e45ea44fd990e31e40bc8b18889b11344dc43fd8bb220521e0c43517ce1baa19ac51f0b75068e2a88559037a26743ca833503460f1c1e482270a990cd61e383c9044e13f20d1c5590aa206f44ce855f08461e5421883c3066a3e9c1a8820307fa06940f9825503aa432c1e081a28abf1e541e383c9045623cc27e854d034a07ca1e0c423086a046c09e843107860cd47d3835108664f149ce83c109fa153419888bb04363d7438186bd05423d844db911314a9156621a84231c6a03b408f45518a7a06fa19ac8e9066912c6258820f0426298a258c919042a24ca19ac3352682154417283c70792108c2ac8973000a06dc0f9854504560f042a684fd09620cc43334559884610d42a88120866b0fe41878c63066915365778b0504622bf227ecb1516f608c45b443c196e62c4c1188b66866b05341fc830f061a12fc21184350aa2048400281b709fa01fc2a68335078e0eec27f86bf22be15a432783c116c113f62cd84fd0d7d15461fc803f01de4c122a6c435084615342a8938f1bf515462a6803f07f24c122a6c43507f2108c2a68a75061d153621a8423271e048219ac3350862108c29e8350873707cc57f819d16ad0cd6218842306a200140dc81bf086a1f3a0d0c335073606840cd8afa8a773a3c4bf8eb68a5f05ac274451b85be025c1b844e781920462272c51904e5138e01f811885530ff41fc83c90551135626a8d2087c3115c1f0449b8936071226fc519098a0eb225bcda902ba002c05d44af98c614f42dd44ab8b6a169c0e7437d86fa1bb224ec5dd206912161418f590d662892144c1190f2a0a22240c5290a1214bc242855488f7110c9bb417b8c2205ea17ac39f05e90b5627f82d488bb4bcc0e2412f828604ba010c0210009) (ReplayFast.packedGroup 6 0x94630e874b0baa4d7a051c445072e11cc37c8fe722e64dbc80d80f5140d019603f8a6b00ca22a40518a7304a2291c4e09113040a29941cb92fb14a50946539807f14d60e7411dc2051381028e03f8a6b00ca17ac45489c101464fe453240a3888225a450286130e7e1cac52e406586da29943c1813d00fe29ac4e090cf14e6179c04c806507162972019c0330b12099c11880a28473479c4294205a3da105c34341f381ea180c112848b0932095a0e1c0ff08ae1e7a0e0c4bd1f0106a639a8646834b035c14a41a1869a0c341ff82d722a5067e01f815f0c0900ae2c3804900560bac32e880c833741440cf81c1199e196c0cd419f83564d040548c2c833736a43ca8acf0ff505560eb8a14820b0da417f83b680cb04dc13b8441081a41348b48a04803700dc032801b046e17fc372403780ca006c11b8105171231ec0888259006d04160888065003608dc0828c7b04b22e22082c105035231fc118823881473a1c6a74065846e196c00d8b8901fe044408a815504aa0964130819b0a9a067c232886f087a096432d800d0326028c8cd81e90ae6147419384bf1b164d043d48065046232ea032c7a9215e08c465b8c8f00ca2e3a0cfc07f0c9e1fea051cd8b196233bc66e93411736318c6758065192a079c0518c46833708dc00d81110cb6362c0aa819b0356067c763833126822fec0d08e610f36318c76b41a18356079c04e8d1a833f08dc088801b02aa066c0d593411712096412a8d8b0cb601fc631819f03d221bc32787f4833f067c11881c3175d067e7538e5917e20194755419b971208dc00d81110cb6055412c87b31dba35841188eac82ab196c0aa819b033e08ec15584b7214d067e32d80330b1206946a78231096e39fa0cdc65b006616246298231096e32a2019c65b0066066c743819f096e42ba0cdc65b006632946288231096e326a019c19d03560a6200dc53d23c20c9c11b8b8901fe044408a825103420acc00d81f30f5a1f0c25384c325060b0c12e817d00660f3c0cd8c7d015603c45e5419b84661e92019c1110066069c0cd823318a100ce0888033046e1fa40568c4d1906321c1e682e70562162c3408a630e22081423f42c3803600dc85a822f04620bca159cb89022208dc07f811504a209643d9803683432e2403f84650342193c12c8b1684a3478412884c107e61f0c28c81a08557383c74882999d3e0a646aa811119310a6611884b71d11097e0f581ef1b350946218855b1b4e4db2100d31d0222094410086010bfe00142298d0303de079c63b8ded1b3a12542788da4840309440878111022e18042ff853917121b84372849704c21d846d3820102fa17040f78d0284a3044412885ff006a14e408b810f16ca080626087c70402177a128c0f5022e00342ea80bf0196066412884470e4a0304068885a84a3045c006819901de03d40de8111006a17fc03f893f0d1a4c9a0f9c1f3105a066c0ce8af0846f00d48d0422b8a2a18620e3c00d0bb6177440182e10949050e0a68151038d0476228814300fe462c08e80fd04a10476006811d01b204ba08ec871226a0a540a0807f08a2050c48a800d11ca17e411b85ff0c062ed408e835b27f6118407980c90eb2047c5a6843508760164205910105c208ac4468bbf23421e2422781d719fe335c669857919a909460a182aa846f01fc50f422b80260b7c34783b88433115c7b641af8dba11ea0bbc00f24f2008a06ec4e707c1029e01d9178806b0864042853d006a075c042814d014e03742648770806b05dc10c803521ad05de10c8085006a08dc2db871b1b160d342bb815d0cb64d046d487950f3a122c0d7800b18aa05dc11582c4846f00d406e8227851e4a4a10dc925072e248a0d1ca4b0116227a06ec9af01b904063ca934101e503760538085098a08640d18489006a12dc6d48795001203749548fae810b029c01a808503a20734260821a810b029c01a8219020213042ff80848203029c01a82190aee140410d81cd03ae075450f850d010a16dc25a80a10201086e0538035091616b42d78b9704e203bc4828d50835f3c747838ccd0b8a3a4a06ec19701b9068e0e980350432068c14a84b70f2a0d8c3da812083470d4c8da41018972040206ec29501b9062e0a78b5b0ec905de0bb80ab180d05de055832d18222ec41e688ba82b705e46c4414b83aa0732053c0a70432057401a815b0296055c41389af040605dc4308ffb10b905de10182a10d661aec81b818b1eb205da0c5c9032412241a0bbcf8904064c2413f8b5f082e4264238892f127a0614487415b935e029c10c815b02ee055c47c8855123e11147fa91ed121641ec4904177814e08640ae80350295056e41380a70432057401a891b02ae052e71685b71c6d029e10c815d006a15dc1bc815b135e209c0bb80a702ae38dc0a585a10b5a16cc7198e311c5e1424254896f09a20e2c1ce84ef0aa9029e48d838b073a029c48b922d1225056e01a815b1baa03c4159415b843200d40ae837902b626bc0068177031603fc10182a10d7640dc7ae86b3200e0e2c1cb85a10b5a17fc81a88bb0a4a115c0d18ff9118a0c6c3b141a38432052c0ab89351202378c49b418b82820a5477f8dcd0b5a17fc73987bd0a8d05de006817682b7086401a815d06f200344d7882702b605de2b293c50ece1dc479e860f0c9249d485d93a882b7)) (q (ReplayFast.packedGroup 6 0x5c08782250ba21b9c4c082230916124c24c85e90032002c143811702f64c5410c84670e2505ee00d8b89017a005c08782250ba21b9c4c0848b092612642f4822300320a1c08b813d0431045e12d800508ca07cc205850703820c048df82fd022a0682087c017017a036e00d823c802f045c088801b206602f400680170c0a17ac0cc8882802f17ec071810f022e006c81980bd17120014006807f002e036c26c819904321dbc823817b038212942819373077e02348a540bd9712006c00681bd017a045c0cf85eb0332050414a81ae817b006c32b800d017a181480b84bf1d0608c423290472046090c86140bd8cae17ac05e823182820a5411840bd8f0602f47418095011e2122121c7a1056a48dc07384d88463006c79a8eef046235e210cc01b052a05041c99033065d06be07680ef111905a66e88db3035631a20abc5a50b2a4ab429a41298c261482082c46323a5034643080d1123d03ce42f80d1123903060638b2081470fe41e388008123338c670857919c90196212845721dd006e00d80d100fe019404880a30c9e05bc06088d9081a034403f828d11b1030606085eb01a201fc07987430e8e1cb435e888701a201fc10a829f04ee09e444a80f521f61cfc2a78297242103ce03f93b50fca03d444a40c1881a0a32051c64900ca0244068807f014603d406088d90ce62182060c3cb01a201fc06088db0ada218a060c0d100fe406406040a381a201fc05188d911b6030633b8886814703442068f5d0e061af428588610bb2435480c889a8123028c8278090814701fc1d3406580fe019432790cf01460344032816f00fe030481888ce818303440b79031042a40d42ea80d100fe1ae415080f50d6a22547f3860b2036105c5a8888681470344032816f00fe234c46c8d97051a40a42088443116e0adc460406581a2019405193f911a5019603280a3827a04dc06b809101ea094c10485ff020208dc6c640918f06035c09b813d08ce0034301807f1712001404786d7012a02643ac80f322de17e41db810500d20b2a032c64927f2034446a93bd1109006e032801b0146192404885ff00fe04b406088a5206a26f4530844702d211243578a0101ea4b8c29581571dba14f470f40c180fe17542ec840e8147006c03f8a6d0122229403289bd11c61d347f383fd27f22982048c01b00ca01fc09b836d04ee29842ec8449219e29b47be873b200e378c4de401b80ca006c048813706da09dc0518649025204dc13b836d088a03040d78a491fca26d20d7c39d23760e3c37c84f71fce44cc9b780bf04a22952060c64b088a0302094c64b088a1764060ca671376290430485e70e91028e00d809106da192c06b813d024a019403f864f047e4de44778255231a27fc52086fb1eca3a0483a88bb043245bc15680bf05ea0302048c01b00ca11140488649047e4de405181290baa176481a89bb0962290448c8ff5083e20644ff412980ca111400d80910c9208fc9bc84710df23f9c27b807f0bfe4bf430e901b206a03d429489fb13fe3f8c10c40a3888a227412a846b11461be481a8fe70baa4bf480d82568123006c032844500fe193c04890350baa028c44e88ab073a4eac8dd40a3888a003405181291386292452a80d30d5e466450382e314bd04a6304825d0afa10444da4091888a192c04881290bb226ec8c78a6682534bc437c8fe709ee1bdc051857d26de4af49a98a6714aa03d407f8a5f20c6115c15687688123227428f839d0dba46ea00dc129003621f400d806500fe04f409b836d0122192483b86391376268c178897a81230db400d80650c0601fc32780911376270c96f83fc81231e0c09b800d06f20e5c1c580911712001436b409181f226dc4dc84570571006e0948065088a0034301807f0036193c0d780f9027a04dc1b6827704860e5c1c582610c12378c3a68fe70c3e0ff43f588bb0e8202445c480c3067109860068a5514be115c3a082b91711090e09b8277027a090c37b90071bc6299c4bd904f140d090e222904308da299c1f483e71bc61d3c3528243043e41344ff41af888a22ac0d790351b2e4bec2ea82ad113e3df41cb873b0e8a401c36a9073267e095e07a888e835f228c28f85d90e8a40dc374904320c60e2c15683d71141006e09480650c9205bc1d08255035e03d407f801b1bee41dc45141af82521924032816f0742095412b90cf23f6227c447860b035e4e1212bd2fb219e228a12ac5d912f6410c37c84f71fce44cc9da861d017e03d4294888f13f6094609e916e825301941288ff502520954324823f0742482437c86b11fce095c3a593b50a5203d44fd42578742003412b85290c3a4e1488185d5010640d407a89fe84af27ec45d81352069095612a8257206a1754051825d14a9095e53388bb072e081212ac5d92226028c52a412980ca3fd497d82550c9204a4503911313fd04a61d88457001a03d407f82b904ae0974533874b0a4e04a212ec4451efa0a2c35342578bb21fac9d88a6684ab4bec0328ff500fe193c11f85eb0742482437e872d04aa17644ff93c926d203d212ac3a124121be47f386f71f12111430f92fd26a603d49a483f684a3094412a8745206e3d744db92fb137509561288065136e4bec4dd83fd0fca270c4d1864901ea4ed411f425180ca111419384730df23f9c128862f0a62192407a938d1385) (q (ReplayFast.packedGroup 6 0x24221fbc43902410fce213843b023d00ae06480c30272003c93c8758800b001401543ed800a19421f4c00512f90f9e002849a82d300140b44019800a00620a1c00502850f8e00284b887c300143c743df800a14ea1cdc005073509c6002827087b7001458043d9800a2c6a113c005044d0f5e00284aa879f001450f43cd800a138a144c00505110cf6002833c879700148b143b9800a1f6a1d6c00524810e9e0028868872700141f6436b800a21b21b1c00516990d86002870686bf00143ec435b800a1f5a1abc0050fa50d4e00287cc867700141ec406f800a01ba110c0050441072e00281ca867300148c54335800a1172124c005049100460028010865f0014651432d800a3ca2192c0051f150c660028d3e860300147af42ff800a4cc217ec0050e790bce00292a885e300144af42e3800a4c7a169c00525b50b2e0028b2e858b001447642c3800a14fa15cc0052309048e00281228567001439142b1800a1a0a155c00519210a9e0028afe853300146634297800a3c42145c00519850a1e0028f0884eb0014603426f800a3ad2136c0051e0109ae0028d1e84cf00147874261800a303a12fc0051e2d09760028bcc84b700147734259800a2d5a12bc0051d6509560028b6e84a7001477c4251800a3732121c0051add047e002811e824300140904119800a0462120c00504d908f60028c04847300147854231800a302a116c0051d7108a60028e5a844b001475b421b800a39a210cc005198908060028b9083e7001463441cf800a38b20e6c00517c107260028caa838b00145f941bd800a30f20dbc00504dd06be0028bea834300145d1419f800a34520cdc005199d06660028f12831300146ea417b800a3afa0bac0051dfd055e00281ce8297001440388390a2a145c580839b087904be0008005129e331208dc005198e06ac75c411582de27b43df4111800a2eea087c953122208e2080c0d5004503ce0028dce81bb00140e240db800a0b4a068c00501b9027e00289551ad901b65eb857b23c5019600287de80770014886895e806300145ac851904ea001460083d2805b183c2f74001800a00b400280011e3604440f18d20805f00144a14001800a00047868cc901560452000c005000200b675d806d181a02a46644001805e000411b81b08003001474880050a1e08dc664807103121a4c34a86550cca019460680011f66001407980db00ca3034287802f046e332403881890d26194c23a803b239236e41208f0505ca3c5425684f48003001401d8001005a00c48ec8d711e0a39b418293d680cb001411b8cc900ca39b40ed809d1a410196002803b17ba01c4664403b800a374400280d11a42027c66480a11e1a00d408080d1005e00ec0a6854f00ca0474033869680cb0014375812f01d601940904101800a0344690810f1819027e00280d11a423aec04f8cc881a300140368c0d02023aec068894282030404002806d181a3c540bc811a80db0014036411b83b639b208bc1d501eb00140e6402f800a03d475d814b005d03d60028203039d00be0028d21020200140e681cf1c623c54017817301e900be00281cd039e07440028e311e2a332401781cf1cda476c344867f046e4202088c005022204560368c0c82230014087c09d19910436172824c8203180c06d40f583a239b2079c0051ba10346002817501a1036e0028f1e81a3079c73640bd800a176478840b3800a46aa051c005180100860028539038a146426083ad08ae1a7c60085ab0f1e2cbc18c86490be600840c980b3014614d2059c00501fe17242e5826b1049029e00684a48147028c3ae93a8814705ac0ab408d87f6028a042c00506ad01fe2eb821b073a24aa03ec005010a073a001c0050005005e002801680670b947e7402b9d6e439475e4021832e4a2c29b807c803700d400d864d00fe300200dc64d00fe4d04631853d0cb618142048101046e447c15381ef0441006619a8942802f066c75f4005802e001493a80f5046e1ccc005927b04b2006c3704005802e0064264815d01ea005c00c86010bea49ec00480070992057400281b70a464c744ce88e90036365c74182290ab6124c2e4816d0042039c0868115005600cc2dd85c3203e02cc01bc295259100ce0048007000a23a400d807f0066412c82a809b162100ce00d807f014e0d340468aba8057006c223848d06f20e842e180f28043006c6f88ded1bc22be46df8bc50056369200cc0170c02008400c8005003608043e58035039216ec8ab81ef0f06107200cc01901da008407a813d006e03c4002801b0066072412f8b1080670064076802101ea04f401b80f1002e18042ea801b06be1a343038033088e03cc06883a1088a3fa49044033803606545ef8033045a05cc6c140378036107200cc01901b5008600b8201171203fc00b80bd006e008422b811b017a005c01b802108ae369c2608b8901fe08dc30085f5001a006c09e80e701e24e543bf8ba70dea111c03a885504120c9201bc237006d036e00d8d38817b006c58b403780361b92019cbdf045a35340bf8bac8033080400bc01b002e03d400c87950a7a12dc9a08c630c0a43fc01b8237095e06ec0194019802e03d400d8019018602f47ab82592812036c3e385a90dc1036e00d8674817b0064088801b08f1006606d801701ea006c12c82370dc1005e00d8b89017a) (ReplayFast.packedGroup 6 0x22e41698a8d081a069689389ce833f040c05f80b1026e09dc1488a9726c6060c1b690131519040e0e58103034a22440cf80b1116e253414141a5833e069410f881d0305087e058821f04f24e640588577044e19bc10f8417082a2d42113c0b1043e09e419941a58162087c13c8103034a060c19988b6843f040c43f81cba19e067a081c19f020644d40c1410381621e9c4e6819f226a060c0588215088a1f444d285eb0205069689a819f827e02fc4e780b1033e032c546894b0f4e09dc09b88b8833f02fc05889cf043e1e9c45c413f823a060a081c6130e561cfc12b40bf817e067c08140bf817e0d74081c00d016202fc3128103026e45fc1284103834a0a547c28103012a1d6408c40bf827a089c09f819f030602fc4589019116d04fe0e580b1104e04fc10a88b4844f02c408e89570305072e08e81cb033f067c05841cb827a02c408e81830cda02c408e8183112209f405f88b1081a110499540bf8162224413e811d030640d48cf88b68163291c08e81830396115452080b122ca02fc10fc13d0231072e058813d016203e408f41858f121b0a058c21f039602c40c2811d0306087c0e58a47044e133490486f90d6228f412b85e10f1902c610f889d023a060c1a481cb043e1e3408e8183147a11cc37c86b108860efc52281cb113a02c404192c104ae0c8c18a90c883972274524811d0306072c9bc82051369072e0e58227843e227408e83490305072e5248a470c1204740c184cd147a087c07f81cb05a629020e5c11d030611cc37c8fe7006a111410f85d90c3645cc293818d0395087e44e811d030627e410f8a4912c61114523421f84c604740c18a47113a27e49bc92090dee3e245af89b4841700ac090419f8306082c80c818304163d7437b90071f12413c0cf89cc841703fc1698a8b277a271a0cfd21f11ea22da0c1ca4305aa290c0c18a0b01fe119430985eb0f1a0a3c11393c5279207bc0aa8a91025a082c2958259033e00048f0817d044a02840e4418385c22a4c5218263025a08541708a9314862a444e48263025a087c13c860b053e2d4435986b5082e1aa434e8fe72036188412587e522aa17542938183150e29dc1ee80bf046a03d2170ca4305c222cc82c89c885c318341b68a8705c21cec3f28a9085c3290c803900513910b5654989c9277a2a42158c64f00050a0e43f811d1166095c6f586f7200e487c45c8263206222d2138c5310001095e12b811d14fd095e12b88af06da2a0c9ed92f105062a0c1388a09147e1bdc80389c5243e1e345424283a7b62a0c51f844504ae22bc3e0854884e3182c12b88af0e6e0db453e425784ae28241388a8284af0a0c12b8a8485072a0c07f82d3203229f2138c445147e258c3e88a8504c608545404257a0f62a041388613147e089c0c6828f02aa082c12b4271947e09fc4e2424d89da0e7c9a341fb8bfe0c620ddc5d10b920c620cdc01d031a0cf20b6c2e10a5d057e01a810587a6055a00ec035003a041429e8016820b0e2400e407f83ce2c4201bc17b0152066a00ec00d003a1e440af807f0c0a0f3c89583d5053a0f4c01a82630aee0414741816d11d21c746cf82d5061e001c0048037174e4eba0b6c6050ab60bfc1e89095099e20245bc8b3b09962bb2082c605001a31bc06180ed01921a3c17e83b880ff057c00e829d07aa00343c883d3079e00d413181bb020a15842b385970aba43c401b828300fe066201bc3d1001a1c746cf931d000e00241588e83240600da082c035001a00741e9879102be06ec14e855b0b8209342e58493001a0474138871d1b3e4c7408c800701ce05b41db810503f509c617f80ed023a0d8c01583b6849b007414e81bb07a600d42ef84551bb6365c126833b06ae002c38282fe83d3063c06e41bb801a00743c8860502bf00741e785a704e1007600e8601006a0f3c0e581bb0b75007608e801d006a16ec2b383f5079e098c0af914128160034017818d031e07bc0f681e900be0fec1db830f11d21d641c343fb82ae23a40fac03b01da0c920afc78303ea04da00ec3f5001a00d4282850109f6072c0c8818d031e1df425283c7080200740af80f901320edc1788dbd02ad057e01a81cb031e003428081910efa13ec25283c707ea0634200815f08c60da49ca83fb02ad057e04d800702be055a00ec46126b600740a2440184c61e0c0a0829502e90fee1e6815e87eb00d42df81cb03de0f3c03d4389806a028a09dc0f90275098e01a86490bd600341c487710c0a1dbc2b185010b26098c3bb4389806a19243008565242616ec30793a901960bca131c38904c600ba158c0ff056100663c880190ef90d5e0c6835685070f1c24986790de9049e4838127023a240a093c3f510a2100414183fb024d0a0e141840191f20fd442893a5024d0a0e20088f907ea21443c689090506049a200c7bf11f20fd4428852b0d9600049d2834923c10fd63e08127824e242420087bf0c92062409e885123ca102447f83f511ed102647c860b0e6e24044c39034880323e4199c4452731049e47c84450666049c363433391f211144b388f6824f03fc30488f9088a1e143c3840110a240548f28659083623fc980874111fa11cc1cb86f70df2401c9e181270d62159c31480870bca178c82f848111f60b4c19982af1201100636793631212240c1b6901912010fee47c828320f6))))) (q (q (q (ReplayFast.packedGroup 6 0x429484642b788e61be47f386f7088617643f1861b055a4d4c01b818313f9039e073829e855703c414f4271822a07bc138429f87b20a7a153c36d027a0a7e4ff8f5d0df213dc08c886514090a6e2bb82b08533060c1ba82918ace0452146c3d302290a2e08e820f13550a260d0840a84fb108c21a8120841f083c1b6820f08aa04fc81a85d504a222642228ff32052226c13ac2630229094613f825104c604549cc84170fa9094614a81751bf20942107c13f041e09d4516840d224e226213ac20f145a04fc2069013051a0a0408a88211475083e09f844500ca40a408a820f1126255c1318a2e841f04fc80982630281019609e813704ee404c8c48065117504fe10789ad146604fc514844904ea09f209fca01146626b41b69035112a175413f80d3027d0a0e01a811484fb433c44a42759466280422d8fc6841f280451a890f041e28cc4d6907908bd09c61168183047d09be0c1837484d7110c96e4265878602a20cac18306e104560ca8114828b05145cf415583a60552060c42f0781018603080c084c3110c1be425d85ca0ef212cc2e5058d095e17282cc84970b94164401b8622006a11fc30b003508f6186801a846b0afc00d42318746006a116c3ab003508a6181801a844f0c1400d4221856e006a10bc2bb0035080617d801a83e70be400d41f185ee006a0f7c5050035073615e801a838b0b0400d41bd89fe006a0d7c503003506ae183801a834f0c2400d406780ce006a034c0690035068616d801a833b0b6400d4115822a000a0cad135023a0ac20bfc2dd279d05be07582b28297052c6124135832a15fc0bf83a4825b0fe49534115847e04b40b7864f022a04b41a48134822b05bc3df811501a640b451b8445202621e49308a2a826b0034096819d03422ac445d8949206a04d450c41a1825a11cc38186bd08fa0a6a0cec12d081a449c3df419799b24e2c693417982f22e4c0508ba482f302940558c3e82d33494668809d182905962178120815f0c4c00d816502d202bc5fb416985ce0bb45fa41658626059400d4167a79a0a520b2cec917f20ba4762416186864ce20a5cf4305d63ce20a2c1450c06391a0a2c1710c0639da098c3a9003504a60c880dc82371d7c94c875a805b15ac0168565094a1cd416e901f0d2210dc0f883830b4e0a8a06dc279050a2152057cec305d63b22054c0590eb901e603c82010142068203cc0a5015606f203bc05d04d6029404e8218802f08dc00b4037861e006a00bc165006e05940ce8017023602b41a280af0152088403c80dd01b60f6c327814b0bd601dc098814506d24e5203cc51900f207bc0cb81eb02c102a61bc84750ea602a40f9411b844202b401781a702d211d408d864f03d6088401781ef00f204a450a4017844202b40b3802f02f205a400b81ef00f211d4327812903d6285208dc02f023608820d3c03702c905e61108167005e046e0b2803703ce07340008165015a16c402181790235059e0b391e0833b096405482a682cf059405685ab006d059605681c5040206ac0d3819d000209740d784df107202be1a185a70b5602ba0b0c86f0c9d051e1d8801a815f0ec41e5801a808702bc2d580010b3e16dc2bb802f02ae051c0e6804302c21c541164161809202a40b38298808708842bb81c50462098425484d30a12089c021822906760b948ee81eb0e161bc411e81610dde1a6c0b285530502085a114c509095215dc19382290a65089e13084a9038a089c114c7190ca63f020a3c0af0b5616dc000859f028e006c11481ab838a06ac10042298b6e16ac000811b05d608a4054807d051508a603e826e828f000408d84a90aee0b9403e81cd09a613cc385870d02c21b4c0a38227838a09d410087dd04c107360e6822901520aaa057c035015b02b4057822501560722057c0af01520862056c1c500ba02b410041fb879e007c08c89710f5e07ec113832d051206320fdc97107e607ec0f581ef111a08cc2f581408467191c0a0422b8b56193a113c97103d607ea10fca150c9d07ee19a83cd01b9072e024817389a605cc8b341bb87320e3449341a5844a08b4173826e833f0c4c1f6801a8327055c94780dc83070b5c00d416d84660a5a0adc52b000104fe829911d053504160f781e301b903065e1817f02b5009e01a8105004300842148435085e10ec01a80271b16037407f87ba80fb362c0ab40279b1601f2010cd8b00420d0c11b81568043362c01080350596055c1f08346804300d46c5813f01ba007c36284c3085a10cc213818306c2009c13283810ac2028c0b681fb0082008401180b510120304166418381ba1b140c9807904c608ac0dd82c501d601ea09fc6c50063169401841038626006a05fc31b0163441400dc19f0206006c45a87c10162040c00d88b5017e44d40c1836d20262a2200dc19f020602c454a813f0306006c4a48a0c833f098c05f413fa26a02fe09f80bf153202fc0cf80b10036284430589830e6e175481a8a8c833f02fc45c80bf003628441b68a8d0882103423786f91fce1f9454c401b834a067c00d80ff030602fc20682d3151906960cf80bf034a413c45c41a58162006c0cf8183017e06920cfc2630036060c08181cb116a0d240cf810314f22a548f082708397040c05f8977152d006e08180bf003644d454b401b8036067e08e878d0162060c0cf80ff017e) (ReplayFast.packedGroup 6 0x10427c87a3002606b402140f991d204a43be816500b2027c01e8042818308e408a40ad91d20e4a04fc7a30565015602a8019035602b202ac8e902ae0304019804f03f2063c0ff8019008e015412c80f907a6136c25140558032011c019804f03fe07e40c780c111d21b6c0948455019605941798b21024210e402a809b06de101426d83d10466027a02ac055038d03e612c82572142001c04d40c1826e013e019804f012f23a4094809711d203740a88019008e00f48e087a304ae0b3c126808d04020f4c07c8461213e1df4060840b01be048207cc24d007a011c165877d0c9e03042328635068d013e04b803d08aa23a40f48129003e004c0118053009e0064023801f05a610bc40140e38efa030204bc01911d203740f5807a806723a400c80db012e00ca06dc03d017303740f3807a806700cc0a78019008e23a43d180dd03ce02e4159805100f502e647480dd03ce00640fd80eb02d1025e0f280dc806709dc09b812701b600cc044407f84ee043c037c6150789018e39a80b8808f130c25e824c80671e34031402d898600ca00cc11d003100a62898320803300b411481f111d200a40a88191031e011c037835300fe025c261816109f200cc0fd800702ca038c04c81330776102c2d5801881c7026c1168542812f23a4037815680ff23a40378353008e00b403f816102ad01fe11381c502ae2c442d5819280df011c014802d03e200d40ea81d700fe071410b817700dd01fe01481d703aa074401a818f02a200b40f88227055201fc1dd809524721baa04ac2c505e2037c02f875880ff118c1bb80f9084a0d8c15d812080c303e41694047805a088403083bb11d200a40c78235008e054422a80f905ad01860168221046a07340148061045207c411388e9006a15dc0c8818f031a011c0a8845502ae004c2d5802300fe0a8c588809503d6043c15f404783ae011c2cb8156805323a40718097041605cc0168229044e037401a81dd03c20eec2b9817f0c9e39c40148f311a4e305c2418e3a82ff23a4071817e8417457c5ca859708a5025e474829d012e23a412282cd03be038c0b99137059e0bcc00583c503be088c04f409791d2038c122803507760b3404b8365005a08d422a800d0dd6082a166c02d03e223a40718245006a0eec1bb8439084a0b340bb82d7a06a1c3c09042cd91d20a7626180f482ef10e42129137024105ce47480e302e604a422984c31caa000a0b9c06111d2038c01a83bb05621e341ac808901b6049a023c3bb02ee000a014ce1317de3a746898e570052011c0b9424591d20372031c063241905fe2618b0e82ef15cc3274061805a089c030822911d20f8a086c2f3043d01be1bb83ba80c301bc01681f103a207740ed803500c204341dd814106ed01fe03f83e680df23a40168227045201ba086c8e901c70d0c07a406181da018401a81fa80c30104065816100c223a4071810d06a5038e076802d0452089c47480e31bda4c445e240e381960eec23180c30bf2038c0bb406181da00b411488e9044e01820bbc041005a07c42058423086210d41d682c50c9e0eec89b8573091e05da030cbc300c22ee2086c1d101e900ce1e1913704f900b60bf82cd05ae043422a802d11d2055c2a284c3006504364748259053a055a016c02d206903e621c80fb02ed00b622a82d7023a0b34122817f11d2131c086804b02420d7c3f083d707ce007c07c83d50b562c4401681eb03ce28e437a810e85af00d40bf42cd82fe23a401a835282ff0474474825d0d16118c18d834306820d4c07a815103a607540eb817f025a1e6420384050382082c21d82cd05ab17fc00142cd843e502a12fc8e902ad08e611c80050b16160c12f42cba2220b265c18114818f2ddc5b1858316f9004e00980c705650a4e149864e858f06f4252415582aa193a139c4c304e5099e0a686a101e908e600282390b02099a160c38d0742277214fc433030a3ee20cec11306ad061621b84330c9e183c14f825d030a067214fc433154e1b1402084c30f12095c26c829e849301ac1dd805c833b18c4327418583e206740c2414b8296040a0a9c15302a20b8c1248088819b045406683a1101d0afe66c8e3b1e6645b479742bd9a5a34a42bc8d2a857703ac3ac872102f10a3e1478088856f1e3404442ab94be41cc4dc42a7831a0222144c3c9086210d43f6802282f30364144416982f205a214fc19d0035052e1cf814a8517135c251426383422f9c00d424d8b0a08462de8114841f1d5435e821082cb10840b2416f83de04520a0c42507ed04fe18d81948113022408e813e824b213c08a411f884609f4075811e81cf05bc068408981ce11a4044820f136211a4044820f088611cc37c8fe7024a26ac81a85d524923df408a82631365049623986f91fce0a2c2ec826324920452073c4690112083c073887b066e269a073c0e708d20224092820f053e093481a85d5136205047fb89b2853f11a4044820f13620a2e2348089041e40644d9424d85160222073c4690112098c08a820f206226c2044c2a7111e0a7c07389fb011201d423282630bd6045450283a1241203b437d827d121641d49ca82d10306104412640e7940a11cc37e872d072e110c19380e7054e0a7c155888f1216268c1028a0708ca098c2f581150a52084c20f859109d60adc4ff8d9708aa12745ec8df903e2)) (q (ReplayFast.packedGroup 6 0xae22b806700d20034073400f88ae01bc00c807104ba0c6c1a8832907ca003401582c501a2001c071845700de0064038825d06360d44006802b01a2001c16280fb086a0eb41f2832900e608ac007805e80e7001c12e84630e6a046a015c45700de0064038825d06360d4400683e5065201cc39a807d01be0034231808d05be102c1e385690055023600681390eb101f603782f101f60bcc2a5807104ba115c00c831b06a20034039832907ca1cd403e836705ba18fc3c485ff0446411a03ec27d08c601bc22b801906360d44194800d07ca1cd49ca407380e20ac202fc45700de006418d8351162206fc0da923500be1d6402282b280bf0b7c06c939703ba017a038c06f00320f4c0fa406f879e005a035c3d3008d018e3dc827302050186059883907bd012e21184310695011e12f834c808701f41a64035878e06f4053403388ae0f945b84025823a004e0098035022a00640548013006a011c01e8025006601ac06682cf01260182019c04b0032004c01a8115008e0e7c1c683a1007a07540ef8033004a23a411080f5067e0f9405f892f103e023403780430c9e018c09a88c7011e473a037c7a311d2101c1ff81a104021bac04f8135053e10f2025c0030096004c01a803d03be087a025c013006a0454023839f03e6006421b843b06de01ac16280ed05e1011e009803d03be012c0238035043e03b4179404b803203ca01ec019009600f4036c0f101e5012e025803d023a00cc0128013006a045400c839f07320e341d0826f035608044638a9b125e207c031846500ce17ac068828909d22e2a031c035022a0e841c68a5915821214160404b935e004a01ec8e9007a03d400c806d00ba012c25e811d00660094009803511d205440c8818f031a074c1548169027601bc038846500c606a426c80df05e501c60a2810e80df0fcc6f381a90c9d01b601e804b097a04740198025002600d408a8019073e0e641c683a104de07cc40f8a9b0f460d3c360831f012900f6025811d0066004c01a8115003223a401e839f071a0e84137892f00da01bc0558c3502e230da037c603175101b605080a50c062e7201ec033002606d400c88e900ba2bd44b5803d028a01ba025c11d0066004c01a801911d2012c0da806d00ba478c57a896b007a01be5ee807300e23102036c115073e0e341d0826f07c624ba025c11d0066004c01a8115003223a4036804b00de0e341d0892e80df004c00c8035022a017415e809d0121012e012801906ea09bc9b5813905be092c025848f098e1dca01ecd0d013a324a019c013006a045400c81db03b200cc1cf826f007a02240378b23023a025a054c4c3097a0c0204bc11501030e841c68a59058209e40b4406f807a022400981db003200d408a8033073e09bc0ec814f004a080c0b5806f01ae1b42037c11507420e3408e8a59118e1c04160403d8026076c0e881d9029e009415c806f090e12440b58107048210dc01e406f8026076400c8035022a00cc1cf814f16462e9c00d84bd00dd00ce00981db003200cc03b805181d603ca01ec14f05120b0c08387650102062c06a8bfe8067004c0ed801900ee0094474801303a203d4261814f00a2027a012c013006a045400c803d004a076c019807680ab2d1c0444033873e085c1378032804b04740128041002600d408a8019028201541cf8399071a0e840f9821706de2a6a02ac0250c06011e00c8198804b047400c803d002600d408a8047042e0e7c02e804105e6015401240478082004c00c8035022a0bcc01e8047046a0e7c02e811d004a00d402ac21f03be01da023c11d0082004c4748019006a0454179803d008e09641cf84c300ba03d40aa8024808f010400988e9003200d408a8047007a00240038097030606ec124802500aa026c03b405585260432012c03d004a00644748054812f006401e801a80ab128473b81cb1e85011e020803d23c60e7c10b8033030605041b7403387420e341cc811d1535004e00c88e900260154019803d01b61bd2019c01900aa004c02388e9016a025c2308465167e003402880330bfe193c0af82cf03d21dca04bc01900aa011c4748129012e02a400f808c8153006447481290152011c00f877c815302a40c080b4815303a405a4097803202d402388e90172124c06e809700a24a940a780a881732c8c05ac01900aa004c47480b90de902a62a080b5013d025e47483c90a82037202ac0c10032011c4748129003e01541e183c704ae0b1a02ac8e90026006402380c101f2031406389d50bfa2b7c094801f0efa03740c7805504ae2c84054807a80ab006402380c101f2007c4748129018e004c02a80c513aa06f40f782210c9e025c03140c78032011c06080f911d204a400f877d01ba063c0d591c10786049c25284fb018e2f9c08084d8818f045430180c6824f124c0af84a2818b23a4094801f01ba063c00c84dd03ce129403d80512382008c06285db07b903e60608019008e23a409482cf00960f0c0de81ef01f2053c3be81150c06100c06381c081f3030400c8047059e371c00988e915be27542fb85fd001a2c840f4826500f50306009801911d200f406d887280ab00644748047104e064c00c804f8c0611da021c73509d2018a009c01900aa004c019c5c10591004e47481290032011c019804f1f1e07e402a824d011a07fc06083d301f2) (ReplayFast.packedGroup 6 0xff45304011800a04cc13a8a6d14d6293c6cb90350baa0ed4932800f91d2043a003c005000e227c00788a904ea22ac00880250df100460028473113d003e00388a9000a001c0078d971146227c1cb90430df23f9c3f28005000e227c1cb800f1b2e228c82186f7200e0adc455801104ee21f46f188a880230014003800f1b2e228c44f88a9002217641c78270802300140528607054e028400382b71156227c14188a10dc6153c00881f8801f001444f8397088604cc00780131142153c047831707d6399445586270c5a181c3068277014900460fe805701360eb40448010800f00ac23986f7006200cc15382b7050600bc7ac803902de005c00e8a5f0116001a01cc2b714e611cc37b86d92596297c0078d970eae299a017c031005611cc37b86d9138200bc96589b9001e365c3ab89ba805f00c4019802b08e60a9c141816f003a005c22689b9000f001c049802e805700140188033056e00ac52a40338066001413a802712c62952019c0f70062110c23989630dee1be47c486d91fce272c13a8a7314be003c6cb87e514cd00c60028031006609d452a403380620e5c019808308e61be4358853122063f9c9c2403384ea29ca018c031072e11cc10286f9138200967f38609004900c6002802b94a626dc7d88205010e068c1bc839d0531009e00284450886294a012c5312709005e138800f82660a440094009800a310a003c6f90d621bdc36c878b2136153c1688211047e149c1568260800b04740078027000a001c01888e9004a041400481d700f632cc01581291649002600780310066054c0028337004a23a40828009002e03d406e832903ba15ac01c8197026a01fc06b84e100be025201cc00f004e00ac1cf80708067001401288e903c207b406e4031801e115c0138017000e02a40a5400f804e001402285eb006200840128027000a001c1a683e50652012c06a800d07d243043ac800f00b201e2018c027008a17ac0188005000e009455386468063009c0228005002e001c15b803111d22b941f48149033d00c60828027008a15cc00383cf010201da013c005000e0a0c03540218c72011200fc1e30049001611b80050042005c003801f034a001c0028021002e007c01580ae803f001409280070412007c0a6815102861fe4051832f01220e741c580bf0fe1007e0028021002e001c0cf802b004e08241038007000a0084860801f00620e74003878310aa01d40794031800a082410381251235007e026801f0135009e00380050042115c81f401f827a1e0c02680d0800b005c003801f000a03740808238800b001c00f8061073e036c22b8017021a14642618063018a43041f4831b013e00e40028053047d007e0038042800b007c1068017000e008c05b80f9011a001200bc0070062009c0198237025e37a40a3809f002d00ce018800700fa03d402381150699009e0038033020e01f401340338062001c010834c806300c4027807d00b6001c01984bb016a009426b808d028a041409f40b5800e115c1a583e901da0d8a03ec00711d236f41f4404f80b6013c0228237022d013e003804e80b7180c03e8513097600c407d80b9003e1cd426b872f0c821e2430085d303da037405a805a817312ec0f0814e80fb0ad4018846508ae001c8618437087602e4012834a806312ec146807d02ba00c20a7c60302a61dda054c0a907d2052607582c480f301e403b4129800e06ca08bc20d02f503562308465008900c6018828c8153001c21c834a802f0354054839f000e0d3411091c1002d035609481470976035406d823707360f6c08b414798c603d2054c4bb021901c6003819880b7115c054805f000e05340dc81bf11d200fc1a5804b154e43042158071202e02dc02d8023280e016208ac1d7004901ae035811480c715dc03140618aee01820a2c577051504ee1238250826f15dc3454133904e0452094c57704cd049e2bb83ba81130674044411b92ee022208bc1c3011104462bb8192804f009c08a402180420452087c0890336045200ec01d022900c60188114821b15dc27241098aee12c2083c269022904062bb880481ff044404440fd8aee478207dc577021103e61d3808881d30dac04440e78e7e0222071c35b0111036e2bb87c881b3091c1f740d7848e043a06ac5770f8d03362bb8f3a819315dc8bd40c79fa60222062c5770f6d03062bb8fb8817315dc3d640b5848e195a059d04d011102ae2bb93ee8153151404440a78aee0cfa052c3c50111028615c8088813f091c29b40978c260222049c5ab022902462ca8114811f159408a408d8aee15d203ec5a9022901ce120808880e306dc044405f81fe0222022c5770c9d00ee1238294806b11947f04015822e055a007c0150efa2f9a003c11d000d002618f80fd0fd9001e006800f00de0cdc0a384570032001c01a82c5064a034419c8435085e0ca41f28179236224fa003c00f005601bc19b8231028e006400380090192011404d803b0a9606fc41c8b110c9e195c02f8037174e059c0fb405f837a17f40a44035801e00ac0378019006a068406c803700be392c218842b063a102c0d7877c80bf003c015803500de00640d0803706520f943be81bd0f120f1c0bc80ed02c900d6007802b00de00646cb8231028e115c15986eb01be1d64876832907ca000c1158465030a05f41fc8035006d))) (q (q (ReplayFast.packedGroup 6 0x4a4201bc1df007e05340f080c30c2d001e0078011002e001401c804f006e23a40d88141000e09ec02981df03c20dca029c00f1e4a3c9c1988cd0800f003c0a082f300aa03fc0ef832b000e0dca027c011001e00e402c88e9009b01d465640178022003c002803900b202a40df8224800b003c01c80f308c6005c02980050986013c00b805309860504026806306e501360268037003e005a029c0f5009a00dc08a8016809b005c0ab84c3015d005e00b800f002200e402c822480930dcc0758140802f003c01c80f3006e005c021c0f100f100ee01d8000806f02a40254017801e004401c81df04da073c129827f002e01740ed821b02e201240b18158802f003c01c806c8023002400b90cf002e44d45358011115200dc4e0403b801e0864198826c802f047405640118076010c008804d226a005c539404d802e29aa01dc03b0152010e15b8011001229ca01dc00f0076013400784690076010c060835508e61bf43968011018e0a9c53980531d42248402d8071014613440c389930aad010e007804300be00447a3806b012601cc539403b801e11a402f802f0076027c039403b88d200bc2f5803a80eb003c9228eca80e7025c153828f00e500ee07380c0806f003c142896508e500460088625006e04f408e803b01b200bc0ba403787b201d408e8011006e29ac40989bc806f003c01c8011011a00dc821840d0dee401c03b809b1d0222a203bc62500221e0c04c82aa80eb04740088a61011a00dc45189f314ad00de0078443062e01d2008c01101660024454800f0012047453580430475004608e8011027a0024535823b1151006600d8019006d013604992c28097027c0074031818a03ca007c0090062003c004c009004f0b5481a40098006005c004811d004d0026004801101e5002600b8003001211d4013c60301a100260018603001203c40cf400980120b5400b8019055a016400882a1017a1ad402680530831002600182d5023a180c013800914c2012c04a807701a1012e2ec804b00720a5a004c11d004e012c16a80030c0617e404a8077005a0034004402785aa000c08e802f0c0617e4016800d0122014c03b802700130f0c22a91911642033c00c800904c6020c09140278066009c9838003023a0b5401786030122014c03b80270d62032448c80ab0142034406682ad0112098452b40d1879e0072066c3cf020502460199035009a410c4bd86f91fce024415b40c98bb2014c02190430c461be2047c0410171002600480008113000426180b50049020e02982d51642042c047800080ef02a4000404f8216044c044401d818a0072012c4c300ee018c058402186b200ba00ec0c100320322007c04f004a003c026836d01060072007c04f081a0084007804f004a093c041811b00390086027802500220814140801d06da0082027c11d009d03260c180368043404c02640078042001a016c0d5000d0016002802c818b001409b80068183001c0028126817f09ac00340b9800a092a05ac00504b102be0038005022102b614d80068157042400340a9800a03f400340a785ea001a052c58f000d028e82280068143107c003409f8d9a001a04dc00523f6001a04ac005019a001a049c007000a48f2048d3b5000d023e0038005019102367e280068113001c00280c081071e9c00340818256001a03fc2ef000d01f6002845880f70014055800680ef029c00340759e7e001a038cf79000d01ae846800680c7001c00291d680c3001489b405b8426001a02cc215000d015e296800680a714a4003404f800a2ab2026c0051175012e0028a4e808f0dfc00340458722001a021c395000d00e61cc800680670e840034031800a294a017c045000d00ae2c88006804b00144eb401d800a2302008c007000a0e641d08011002e04745564017800a001c07e815a8023001c002839907420474527821513a6004409e88bd01a6005c92782b6802f001c00283a1073204742598aad000a001c1cc83a1149e24ac4e9921f0502083a009c141016204140ca4011800e00141cc8379213e0f6445d8011000e00141cc83a1149e08540028a4f155a11242ec8b4b13a500460038379213e062415b8044800f001c09e828303f5003e0028ab4800f003c0028011000e09d400988c308e61c0c35e850b10c5004e003801320324ef4008801d0bfe40d44424013800a004400388c108e61c0c35e850b10c1004613a80070022004c00b8ad3081a449c4fb401792ae001a009c957000a09d400983b30e061af42858017004a3fe48c44025800a09d400983b30e061af428580170dee103439b85d9224e4d4c3f1838f055a09c44f14017800a24b2009c005072e0e741c588bb154209c42ec87e6802303a400380111b2e40d422a80cb027617544c180130d5a0874056401384ea27da008c005000e2c24873400f801e001c2ea9035002204cc13a80130bb22b6439489ee80272b2c4f293bd1599004609988cf0bb22362007c00504ea04cc0038025002e00140098275026619a400889ef13a6182440b8b53001d009600288d9117a236c5a788868027001413a81330026005e5578ad913e2112c7e34013800a09d409986691b2e00444f789d313ca112c7be83851fb21cec13883f10db24b344ee4011826612149de893a800f04cc00388a504ea29ac5368669137a378c3a68fe70022) (ReplayFast.packedGroup 4 0x3a00bc045001d00260048930802b002455f401380122ae2005c00915b1001e00488d28007002446c4001800a04c4000802f000e000c0c183cf0031001e00780a900ae4b0a000c00f000e02a402b8000800f000c00281310306118c00e85eb001a019c03486eb023e00d407280e10231000e0018007000a04c401040078c06003c00283790262069c114800709d6060c00983af001601ec04380288027001409883790452001c275809d0017003c008800900b20a1c198802b0e4e1cc47c4903708e6236499289ee800f000c0028131030600bc2fb81bd035e003439780070ae6191c0ef8377025a05041b180df0069001e0088059039100160078007030600e4005823d00a2003c0088009000a001c0c1800b047a08fc034806713e6003437584eb1b2e047401c805902820484058843f0a9e2364469840d0149002e007800b00fa00e400381830026006c01280f502ae005407981d70091004e03e8007097a0184009400b800e032c4748012800f003c01c8005000e003c0048011023a06649fc800b04da0abc46980651595002e05c808f016a002c05d8084800f0044007803900b208942a888e900750016008800f00b200e4002801711d201340078011000a005c01c8007013e23a401f81b1006e014c13d80ff01c604e421b80b70a36)) (q (ReplayFast.packedGroup 3 0x840148037217e00ac00780870a9e04f4003803d1b2d00360008017023a04f40184001823a006c00688e90002030400c85510075003601985ff001a00040608019007e00cc00080c10c0603bc0cf400d801a00cc01785eb005a0004060801b003201bc2ff803f0082011412a8297045e180c12d8263016e008c00f80430771011600080190182073a01fc1cf02da090a019c001018200640cc401b8002006400d80c1044900660198019002900e605480c10095003e05f800e80230204008403780fe003a01ac2a5002100ae1bd800e80534b2c0074025855e003a010c317001d0076221800e803701640084019808e) (q (ReplayFast.packedGroup 1 0x22c36f800b0cf600d415b4007803a000437f86fb20ea10440628005000e009c0098025014e0022003c001002e0314079801d0dfe1be435886f70db2) (ReplayFast.packedGroup 0 0x8e8001000e003400180c5000a00e400a80290022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29819 : (runProg 6 (evenMask 217) (s29819,get4 s29819 0) p29819).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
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
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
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
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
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
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h30 h64 h70 h76 h78 h87 h90 h92 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u28 := (R u92 Z1413 92)
  have u91 := (R u124 (R u92 (R u76 Z1449 76) 92) 124)
  have u96 := (R u124 (R u92 (R u76 Z1458 76) 92) 124)
  have u84 := (R u124 (R u92 (R u76 Z1459 76) 92) 124)
  have u43 := Z2208
  have u107 := Z2209
  have u108 := (R u124 (R u107 (R u76 Z2278 76) 107) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s29819 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4582 u96 96) u126 126),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u87 Z1200 87),(R Z5712 u96 96),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u107 Z2236 107),Z6834,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u124 (R u92 Z3093 92) 124),Z7408,(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩⟩,⟨⟨(R Z244 u70 70),(R Z5250 u91 91),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1579,Z5798,Z1579,Z1579⟩,⟨(R u49 Z2491 49),(R (R Z6937 u30 30) u70 70),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3491,(R Z7569 u30 30),Z3491,Z3491⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z5357 u84 84) u91 91),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1873,(R (R Z6068 u30 30) u70 70),Z1873,Z1873⟩,⟨(R u124 Z2665 124),(R Z7065 u16 16),(R u124 Z2665 124),(R u124 Z2665 124)⟩,⟨Z3763,(R Z7776 u30 30),Z3763,Z3763⟩⟩,⟨⟨Z1008,(R Z5486 u126 126),Z1008,Z1008⟩,⟨(R u8 Z2053 8),(R Z6712 u64 64),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2847,(R Z7282 u64 64),Z2847,Z2847⟩,(R Z4254 u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4656,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1299,Z5733,Z1299,Z1299⟩,⟨(R u109 Z2313 109),Z6871,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7433 u64 64),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u8 Z357 8),(R Z5270 u96 96),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),Z5822,(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2519 113),(R Z6966 u70 70),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3570,(R Z7629 u64 64),Z3570,Z3570⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R (R Z5381 u84 84) u96 96),(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨(R u109 Z1930 109),(R (R Z6292 u16 16) u64 64),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2725 113),(R Z7141 u30 30),(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3820,(R (R Z7795 u30 30) u64 64),Z3820,Z3820⟩⟩,⟨⟨Z1101,(R Z5508 u126 126),Z1101,Z1101⟩,⟨(R u8 Z2069 8),Z6736,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2875,(R Z7314 u16 16),Z2875,Z2875⟩,Z4348⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4708,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1382 u28 28),(R Z5755 u96 96),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u45 Z2330 45),(R Z6895 u70 70),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3260,Z7474,Z3260,Z3260⟩⟩,⟨⟨(R u26 Z469 26),(R Z5290 u126 126),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1773,Z5846,Z1773,Z1773⟩,⟨(R u113 Z2553 113),(R (R Z7001 u30 30) u70 70),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3632,(R Z7666 u64 64),Z3632,Z3632⟩⟩,⟨⟨(R u76 Z810 76),(R (R Z5444 u91 91) u96 96),(R u76 Z810 76),(R u76 Z810 76)⟩,⟨Z1980,Z6402,Z1980,Z1980⟩,⟨Z2779,Z7195,Z2779,Z2779⟩,⟨Z3876,Z7835,Z3876,Z3876⟩⟩,⟨⟨Z1136,(R (R (R Z5670 u91 91) u96 96) u126 126),Z1136,Z1136⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6773 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2891,(R (R Z7344 u16 16) u30 30),Z2891,Z2891⟩,(R Z4500 u91 91)⟩⟩,⟨⟨⟨Z141,(R (R Z5206 u84 84) u126 126),Z141,Z141⟩,⟨Z1501,(R Z5774 u96 96),Z1501,Z1501⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z6917 u16 16) u70 70),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3372,Z7510,Z3372,Z3372⟩⟩,⟨⟨(R u76 Z593 76),(R Z5312 u126 126),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u107 Z1830 107),Z5978,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2613 113),(R Z7022 u70 70),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3707,(R Z7686 u64 64),Z3707,Z3707⟩⟩,⟨⟨(R Z934 u90 90),(R Z5465 u96 96),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z2022,(R Z6490 u64 64),Z2022,Z2022⟩,⟨(R u87 Z2820 87),Z7234,(R u87 Z2820 87),(R u87 Z2820 87)⟩,Z4212⟩,⟨⟨(R u87 Z1183 87),(R (R Z5691 u91 91) u126 126),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2206,(R Z6797 u30 30),Z2206,Z2206⟩,⟨Z2999,(R (R Z7382 u16 16) u64 64),Z2999,Z2999⟩,Z4540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4598,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u8 Z1215 8),Z5718,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u107 Z2240 107),(R Z6850 u30 30),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u45 Z3108 45),(R Z7414 u30 30),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u8 Z302 8),(R Z5254 u91 91),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1588,Z5803,Z1588,Z1588⟩,⟨(R u113 Z2507 113),(R Z6942 u70 70),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3500,Z7584,Z3500,Z3500⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z5362 u84 84) u91 91),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1882,Z6122,Z1882,Z1882⟩,⟨(R u49 Z2682 49),Z7076,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3769,(R (R Z7781 u30 30) u64 64),Z3769,Z3769⟩⟩,⟨⟨(R Z1065 u23 23),Z5490,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2057,(R Z6716 u70 70),Z2057,Z2057⟩,⟨Z2856,(R Z7293 u16 16),Z2856,Z2856⟩,(R (R Z4274 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4674,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1305 u90 90),Z5738,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u109 Z2317 109),Z6875,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3234 u64 64),(R Z7443 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u8 Z365 8),(R (R Z5275 u96 96) u126 126),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5827,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2523 49),(R Z6971 u70 70),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3589,Z7637,Z3589,Z3589⟩⟩,⟨⟨(R Z747 u16 16),(R Z5391 u84 84),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1949,Z6302,Z1949,Z1949⟩,⟨Z2748,Z7158,Z2748,Z2748⟩,⟨Z3827,Z7805,Z3827,Z3827⟩⟩,⟨⟨Z1108,(R Z5656 u91 91),Z1108,Z1108⟩,⟨Z2080,(R Z6747 u64 64),Z2080,Z2080⟩,⟨Z2879,(R Z7321 u16 16),Z2879,Z2879⟩,(R Z4470 u91 91)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4720,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1477,(R Z5760 u96 96),Z1477,Z1477⟩,⟨(R u45 Z2335 45),(R (R Z6900 u64 64) u70 70),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u124 Z3295 124),Z7479,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R u78 (R u76 Z496 76) 78),Z5294,(R u78 (R u76 Z496 76) 78),(R u78 (R u76 Z496 76) 78)⟩,⟨Z1779,Z5853,Z1779,Z1779⟩,⟨(R u113 Z2557 113),(R (R Z7005 u30 30) u70 70),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3641,Z7673,Z3641,Z3641⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5448 u91 91),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1990,(R Z6416 u30 30),Z1990,Z1990⟩,⟨(R Z2784 u126 126),Z7203,(R Z2784 u126 126),(R Z2784 u126 126)⟩,⟨Z3880,Z7840,Z3880,Z3880⟩⟩,⟨⟨(R Z1144 u70 70),(R Z5675 u91 91),(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6780,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u113 Z2924 113),(R Z7351 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩,(R Z4512 u91 91)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z5212 u96 96),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1514,(R Z5779 u96 96),Z1514,Z1514⟩,⟨Z2435,(R (R (R Z6923 u16 16) u30 30) u70 70),Z2435,Z2435⟩,⟨Z3384,(R Z7533 u30 30),Z3384,Z3384⟩⟩,⟨⟨(R u92 (R u76 Z599 76) 92),(R Z5319 u84 84),(R u92 (R u76 Z599 76) 92),(R u92 (R u76 Z599 76) 92)⟩,⟨Z1850,Z6012,Z1850,Z1850⟩,⟨Z2626,(R (R Z7026 u64 64) u70 70),Z2626,Z2626⟩,⟨Z3713,(R Z7703 u30 30),Z3713,Z3713⟩⟩,⟨⟨(R Z962 u23 23),(R Z5469 u96 96),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z2029,Z6518,Z2029,Z2029⟩,⟨Z2827,Z7242,Z2827,Z2827⟩,Z4224⟩,⟨⟨(R u87 Z1187 87),(R (R Z5696 u91 91) u126 126),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u43 Z2214 43),(R Z6805 u64 64),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z7388 u16 16),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩,Z4552⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4632,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1219,Z5724,Z1219,Z1219⟩,⟨(R u43 Z2247 43),(R Z6854 u30 30),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u109 Z3145 109),Z7421,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z341,Z5259,Z341,Z341⟩,⟨Z1614,(R Z5809 u126 126),Z1614,Z1614⟩,⟨(R u113 Z2511 113),(R (R Z6950 u30 30) u70 70),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3519,(R Z7601 u30 30),Z3519,Z3519⟩⟩,⟨⟨(R u78 Z709 78),(R Z5372 u84 84),(R u78 Z709 78),(R u78 Z709 78)⟩,⟨(R Z1888 u108 108),Z6202,(R Z1888 u108 108),(R Z1888 u108 108)⟩,⟨(R u49 Z2700 49),Z7101,(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3799,(R Z7785 u30 30),Z3799,Z3799⟩⟩,⟨⟨(R u87 Z1072 87),Z5495,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2061,(R (R Z6722 u30 30) u70 70),Z2061,Z2061⟩,⟨(R Z2866 u64 64),(R (R Z7298 u16 16) u30 30),(R Z2866 u64 64),(R Z2866 u64 64)⟩,(R Z4310 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4688 u126 126),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u26 Z1317 26),Z5743,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u109 Z2322 109),(R Z6883 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3238,(R Z7457 u30 30),Z3238,Z3238⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z5279,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1754,(R Z5833 u126 126),Z1754,Z1754⟩,⟨(R u49 Z2528 49),(R Z6980 u70 70),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3613,(R Z7642 u64 64),Z3613,Z3613⟩⟩,⟨⟨Z752,(R (R Z5401 u84 84) u126 126),Z752,Z752⟩,⟨Z1962,Z6326,Z1962,Z1962⟩,⟨Z2754,(R Z7169 u64 64),Z2754,Z2754⟩,⟨Z3831,(R Z7814 u64 64),Z3831,Z3831⟩⟩,⟨⟨Z1122,(R (R Z5661 u91 91) u126 126),Z1122,Z1122⟩,⟨Z2087,(R Z6755 u30 30),Z2087,Z2087⟩,⟨Z2883,(R Z7332 u16 16),Z2883,Z2883⟩,(R Z4484 u91 91)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5196 u84 84) u91 91),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1490 u30 30),(R Z5764 u96 96),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6904 u70 70),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3318,(R Z7485 u64 64),Z3318,Z3318⟩⟩,⟨⟨Z512,Z5299,Z512,Z512⟩,⟨Z1784,Z5859,Z1784,Z1784⟩,⟨(R u49 Z2576 49),(R Z7010 u70 70),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3672,(R Z7677 u64 64),Z3672,Z3672⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5453 u91 91),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1994 u70 70),Z6442,(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2795,(R Z7218 u30 30),Z2795,Z2795⟩,⟨Z3884,(R Z7845 u64 64),Z3884,Z3884⟩⟩,⟨⟨(R u87 Z1175 87),(R Z5681 u91 91),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2177,Z6787,Z2177,Z2177⟩,⟨(R u113 Z2937 113),(R (R Z7366 u16 16) u30 30),(R u113 Z2937 113),(R u113 Z2937 113)⟩,Z4520⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5216,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1518,(R Z5785 u96 96),Z1518,Z1518⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6928 u16 16) u70 70),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3399,(R Z7545 u64 64),Z3399,Z3399⟩⟩,⟨⟨(R u92 (R u76 Z608 76) 92),(R Z5323 u84 84),(R u92 (R u76 Z608 76) 92),(R u92 (R u76 Z608 76) 92)⟩,⟨Z1859,(R Z6042 u70 70),Z1859,Z1859⟩,⟨(R Z2650 u60 60),(R (R Z7033 u64 64) u70 70),(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3733,Z7721,Z3733,Z3733⟩⟩,⟨⟨Z992,Z5474,Z992,Z992⟩,⟨Z2044,Z6622,Z2044,Z2044⟩,⟨(R u87 Z2832 87),(R Z7261 u30 30),(R u87 Z2832 87),(R u87 Z2832 87)⟩,Z4234⟩,⟨⟨(R u87 Z1191 87),(R Z5701 u91 91),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u43 Z2222 43),Z6818,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u107 Z3042 107),(R (R Z7394 u16 16) u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩,(R Z4562 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4648,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u87 Z1231 87),Z5728,(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R u45 Z2309 45),Z6863,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3153 u126 126),Z7428,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨(R u87 Z346 87),(R Z5266 u126 126),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),(R Z5816 u126 126),(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2515 113),(R Z6959 u70 70),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3528,Z7621,Z3528,Z3528⟩⟩,⟨⟨(R u78 (R Z718 u70 70) 78),(R (R Z5376 u84 84) u96 96),(R u78 (R Z718 u70 70) 78),(R u78 (R Z718 u70 70) 78)⟩,⟨Z1913,(R Z6242 u16 16),Z1913,Z1913⟩,⟨(R u113 Z2714 113),Z7114,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3813,(R (R Z7790 u30 30) u64 64),Z3813,Z3813⟩⟩,⟨⟨Z1095,(R Z5501 u126 126),Z1095,Z1095⟩,⟨(R u8 Z2065 8),(R Z6727 u70 70),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2870,(R Z7303 u16 16),Z2870,Z2870⟩,(R Z4332 u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4696,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R u26 Z1330 26) u28 28) u30 30),Z5749,(R (R (R u26 Z1330 26) u28 28) u30 30),(R (R (R u26 Z1330 26) u28 28) u30 30)⟩,⟨(R u109 Z2326 109),(R Z6888 u70 70),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3246,Z7462,Z3246,Z3246⟩⟩,⟨⟨(R u65 Z446 65),Z5284,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1769,(R Z5841 u126 126),Z1769,Z1769⟩,⟨(R u49 Z2532 49),(R Z6986 u70 70),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3617,(R Z7655 u30 30),Z3617,Z3617⟩⟩,⟨⟨Z774,(R Z5408 u84 84),Z774,Z774⟩,⟨Z1969,(R Z6346 u64 64),Z1969,Z1969⟩,⟨Z2770,(R (R Z7187 u16 16) u64 64),Z2770,Z2770⟩,⟨Z3868,(R Z7822 u64 64),Z3868,Z3868⟩⟩,⟨⟨Z1128,(R (R Z5665 u91 91) u96 96),Z1128,Z1128⟩,⟨(R Z2098 u72 72),(R Z6764 u16 16),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2887,(R Z7339 u16 16),Z2887,Z2887⟩,(R Z4492 u91 91)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5200 u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1497,(R Z5769 u96 96),Z1497,Z1497⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6911 u70 70),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3337,Z7501,Z3337,Z3337⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(R Z5305 u126 126),(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨(R u107 Z1818 107),(R Z5868 u126 126),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2603 113),(R (R Z7015 u64 64) u70 70),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3680,(R Z7681 u64 64),Z3680,Z3680⟩⟩,⟨⟨Z906,Z5460,Z906,Z906⟩,⟨Z2017,(R Z6460 u30 30),Z2017,Z2017⟩,⟨Z2815,Z7227,Z2815,Z2815⟩,Z4196⟩,⟨⟨(R u87 Z1179 87),(R Z5686 u91 91),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R Z2202 u108 108),Z6791,(R Z2202 u108 108),(R Z2202 u108 108)⟩,⟨(R u26 Z2965 26),(R Z7373 u16 16),(R u26 Z2965 26),(R u26 Z2965 26)⟩,Z4532⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5221,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1573,Z5792,Z1573,Z1573⟩,⟨(R Z2483 u108 108),(R Z6932 u70 70),(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨Z3465,Z7557,Z3465,Z3465⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R (R Z5353 u84 84) u91 91) u96 96),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1866,(R Z6054 u70 70),Z1866,Z1866⟩,⟨(R Z2654 u60 60),(R Z7054 u16 16),(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3759,(R Z7770 u30 30),Z3759,Z3759⟩⟩,⟨⟨Z999,Z5480,Z999,Z999⟩,⟨Z2049,(R Z6688 u64 64),Z2049,Z2049⟩,⟨Z2841,(R Z7271 u64 64),Z2841,Z2841⟩,(R Z4246 u126 126)⟩,⟨⟨(R u87 Z1196 87),(R Z5708 u96 96),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u107 Z2232 107),Z6824,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u124 (R u92 Z3085 92) 124),(R Z7402 u30 30),(R u124 (R u92 Z3085 92) 124),(R u124 (R u92 Z3085 92) 124)⟩,(R Z4570 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4584 u96 96) u126 126),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1201,(R Z5713 u96 96),Z1201,Z1201⟩,⟨(R u107 Z2237 107),Z6837,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u124 (R u92 Z3096 92) 124),(R Z7410 u64 64),(R u124 (R u92 Z3096 92) 124),(R u124 (R u92 Z3096 92) 124)⟩⟩,⟨⟨(R u8 Z263 8),(R Z5251 u91 91),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1582,(R Z5800 u126 126),Z1582,Z1582⟩,⟨(R u49 Z2495 49),(R Z6939 u70 70),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3495,Z7574,Z3495,Z3495⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z5358 u84 84) u91 91),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1875,(R Z6088 u70 70),Z1875,Z1875⟩,⟨(R u124 Z2668 124),(R (R Z7067 u16 16) u64 64),(R u124 Z2668 124),(R u124 Z2668 124)⟩,⟨Z3764,(R Z7777 u30 30),Z3764,Z3764⟩⟩,⟨⟨Z1042,Z5487,Z1042,Z1042⟩,⟨Z2054,(R Z6713 u70 70),Z2054,Z2054⟩,⟨Z2850,(R Z7286 u64 64),Z2850,Z2850⟩,(R Z4256 u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4666 u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1301 u90 90) u91 91),Z5734,(R (R Z1301 u90 90) u91 91),(R (R Z1301 u90 90) u91 91)⟩,⟨(R u109 Z2314 109),Z6872,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z7435 u30 30),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R u8 Z359 8),(R Z5271 u96 96),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5823,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2520 113),(R Z6967 u70 70),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3572,(R Z7631 u64 64),Z3572,Z3572⟩⟩,⟨⟨(R u78 (R Z723 u70 70) 78),(R Z5382 u84 84),(R u78 (R Z723 u70 70) 78),(R u78 (R Z723 u70 70) 78)⟩,⟨(R u109 Z1931 109),Z6296,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2726 113),(R (R Z7144 u30 30) u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3821,(R (R Z7796 u30 30) u64 64),Z3821,Z3821⟩⟩,⟨⟨Z1102,(R (R Z5653 u91 91) u96 96),Z1102,Z1102⟩,⟨Z2076,(R Z6739 u30 30),Z2076,Z2076⟩,⟨Z2876,(R Z7315 u16 16),Z2876,Z2876⟩,Z4352⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4714 u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1383 u28 28),(R Z5756 u96 96),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2331 45),(R Z6897 u70 70),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3261,Z7476,Z3261,Z3261⟩⟩,⟨⟨(R u78 (R u76 Z486 76) 78),Z5291,(R u78 (R u76 Z486 76) 78),(R u78 (R u76 Z486 76) 78)⟩,⟨Z1774,(R Z5848 u126 126),Z1774,Z1774⟩,⟨(R u113 Z2554 113),(R (R Z7002 u30 30) u70 70),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3633,Z7667,Z3633,Z3633⟩⟩,⟨⟨(R u78 (R u76 Z816 76) 78),(R Z5445 u91 91),(R u78 (R u76 Z816 76) 78),(R u78 (R u76 Z816 76) 78)⟩,⟨Z1981,Z6404,Z1981,Z1981⟩,⟨(R Z2781 u126 126),Z7196,(R Z2781 u126 126),(R Z2781 u126 126)⟩,⟨Z3877,(R Z7836 u64 64),Z3877,Z3877⟩⟩,⟨⟨Z1139,(R (R Z5671 u91 91) u96 96),Z1139,Z1139⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6774 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2892,(R Z7345 u16 16),Z2892,Z2892⟩,(R (R Z4506 u91 91) u126 126)⟩⟩,⟨⟨⟨(R u8 Z160 8),(R Z5207 u84 84),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1503,(R Z5775 u96 96),Z1503,Z1503⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6918 u16 16) u70 70),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3375,(R Z7511 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R u92 (R u76 Z594 76) 92),(R (R Z5315 u84 84) u91 91),(R u92 (R u76 Z594 76) 92),(R u92 (R u76 Z594 76) 92)⟩,⟨Z1833,Z5984,Z1833,Z1833⟩,⟨(R u113 Z2614 113),(R Z7023 u70 70),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3708,(R Z7687 u64 64),Z3708,Z3708⟩⟩,⟨⟨(R Z957 u23 23),(R Z5466 u96 96),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z2025,(R Z6492 u64 64),Z2025,Z2025⟩,⟨Z2821,Z7236,Z2821,Z2821⟩,(R Z4214 u96 96)⟩,⟨⟨(R u87 Z1184 87),(R Z5692 u91 91),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u43 Z2210 43),Z6800,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u43 Z3011 43),(R Z7383 u16 16),(R u43 Z3011 43),(R u43 Z3011 43)⟩,(R Z4546 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4614 u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1216,Z5720,Z1216,Z1216⟩,⟨(R (R u107 Z2241 107) u108 108),(R Z6851 u30 30),(R (R u107 Z2241 107) u108 108),(R (R u107 Z2241 107) u108 108)⟩,⟨(R u45 Z3115 45),Z7417,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u8 Z309 8),(R (R Z5256 u91 91) u126 126),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1591,(R Z5805 u126 126),Z1591,Z1591⟩,⟨(R u113 Z2508 113),(R Z6944 u70 70),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3501,(R Z7587 u64 64),Z3501,Z3501⟩⟩,⟨⟨(R u78 Z698 78),(R (R Z5363 u84 84) u96 96),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R Z1884 u108 108),(R Z6170 u16 16),(R Z1884 u108 108),(R Z1884 u108 108)⟩,⟨(R u49 Z2687 49),(R Z7081 u64 64),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3793,(R Z7782 u30 30),Z3793,Z3793⟩⟩,⟨⟨(R Z1068 u23 23),(R Z5492 u126 126),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u8 Z2058 8),(R Z6718 u70 70),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2859,(R Z7294 u16 16),Z2859,Z2859⟩,(R Z4290 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4676,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1306 u91 91),Z5739,(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u109 Z2319 109),(R Z6877 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3235 u64 64),(R Z7453 u30 30),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u8 Z366 8),(R Z5276 u96 96),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5828,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2524 49),(R (R Z6973 u30 30) u70 70),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3591,Z7638,Z3591,Z3591⟩⟩,⟨⟨(R Z748 u16 16),(R Z5392 u84 84),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1955,Z6304,Z1955,Z1955⟩,⟨Z2749,Z7159,Z2749,Z2749⟩,⟨Z3828,Z7806,Z3828,Z3828⟩⟩,⟨⟨Z1111,(R Z5657 u91 91),Z1111,Z1111⟩,⟨Z2081,Z6749,Z2081,Z2081⟩,⟨Z2880,(R (R Z7323 u16 16) u30 30),Z2880,Z2880⟩,(R Z4472 u91 91)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4730 u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1487 u30 30),(R Z5761 u96 96),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u45 Z2337 45),(R (R Z6901 u16 16) u70 70),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u124 Z3296 124),Z7480,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u78 (R u76 Z498 76) 78),(R Z5296 u126 126),(R u78 (R u76 Z498 76) 78),(R u78 (R u76 Z498 76) 78)⟩,⟨Z1780,(R Z5855 u126 126),Z1780,Z1780⟩,⟨(R u113 Z2558 113),(R (R Z7006 u30 30) u70 70),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3654,Z7674,Z3654,Z3654⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5449 u91 91),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1991 u70 70),Z6422,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R Z2785 u126 126),Z7209,(R Z2785 u126 126),(R Z2785 u126 126)⟩,⟨Z3881,(R Z7841 u64 64),Z3881,Z3881⟩⟩,⟨⟨(R Z1145 u70 70),(R Z5676 u91 91),(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨Z2155,Z6781,Z2155,Z2155⟩,⟨(R u113 Z2928 113),(R (R Z7352 u16 16) u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R Z4514 u96 96)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z5213,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1515,(R (R Z5781 u96 96) u126 126),Z1515,Z1515⟩,⟨(R Z2456 u64 64),(R (R Z6924 u16 16) u70 70),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3388,(R Z7534 u30 30),Z3388,Z3388⟩⟩,⟨⟨(R u76 Z602 76),(R Z5320 u84 84),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1853,(R Z6026 u64 64),Z1853,Z1853⟩,⟨Z2628,(R Z7029 u70 70),Z2628,Z2628⟩,⟨Z3715,(R (R Z7704 u30 30) u64 64),Z3715,Z3715⟩⟩,⟨⟨(R u87 Z981 87),(R (R Z5471 u96 96) u126 126),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z2032,(R Z6530 u64 64),Z2032,Z2032⟩,⟨(R u87 Z2828 87),(R Z7247 u64 64),(R u87 Z2828 87),(R u87 Z2828 87)⟩,Z4228⟩,⟨⟨(R u87 Z1188 87),(R Z5697 u91 91),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u43 Z2216 43),(R Z6809 u30 30),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R Z7389 u16 16),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩,(R Z4554 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4636,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u8 Z1220 8),Z5725,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u45 Z2299 45),(R (R Z6855 u30 30) u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 Z3147 109),(R Z7422 u64 64),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u87 Z342 87),Z5262,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u87 Z1618 87),Z5810,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2512 113),(R Z6953 u70 70),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3521,(R Z7603 u30 30),Z3521,Z3521⟩⟩,⟨⟨(R u78 Z710 78),(R (R Z5373 u84 84) u96 96),(R u78 Z710 78),(R u78 Z710 78)⟩,⟨(R Z1889 u108 108),Z6206,(R Z1889 u108 108),(R Z1889 u108 108)⟩,⟨(R u113 Z2708 113),(R Z7106 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3800,(R (R Z7786 u30 30) u64 64),Z3800,Z3800⟩⟩,⟨⟨(R u87 Z1082 87),(R Z5497 u126 126),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u8 Z2062 8),(R Z6723 u70 70),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2867,(R Z7299 u16 16),Z2867,Z2867⟩,(R Z4312 u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4690,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u26 Z1327 26),(R Z5745 u126 126),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u109 Z2323 109),(R (R Z6885 u16 16) u70 70),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3239,(R Z7458 u30 30),Z3239,Z3239⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z5280,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1755,Z5834,Z1755,Z1755⟩,⟨(R u49 Z2529 49),(R (R Z6981 u64 64) u70 70),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3614,(R Z7652 u30 30),Z3614,Z3614⟩⟩,⟨⟨Z755,(R Z5404 u84 84),Z755,Z755⟩,⟨Z1964,Z6328,Z1964,Z1964⟩,⟨Z2757,(R Z7175 u16 16),Z2757,Z2757⟩,⟨Z3854,(R Z7816 u64 64),Z3854,Z3854⟩⟩,⟨⟨Z1123,(R Z5662 u91 91),Z1123,Z1123⟩,⟨Z2089,Z6758,Z2089,Z2089⟩,⟨Z2884,(R (R Z7334 u16 16) u30 30),Z2884,Z2884⟩,(R Z4486 u91 91)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5197 u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1493,(R (R Z5766 u96 96) u126 126),Z1493,Z1493⟩,⟨(R u109 Z2360 109),(R Z6905 u70 70),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3319,(R Z7487 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R u43 Z531 43),(R Z5301 u126 126),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u43 Z1789 43),(R Z5862 u126 126),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2579 49),(R Z7011 u70 70),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3675,Z7678,Z3675,Z3675⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5454 u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1995 u70 70),(R Z6446 u64 64),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R Z2809 u23 23),Z7221,(R Z2809 u23 23),(R Z2809 u23 23)⟩,⟨Z3885,(R Z7847 u64 64),Z3885,Z3885⟩⟩,⟨⟨(R u87 Z1176 87),(R Z5682 u91 91),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2178,Z6788,Z2178,Z2178⟩,⟨Z2942,(R (R Z7368 u16 16) u30 30),Z2942,Z2942⟩,Z4522⟩⟩,⟨⟨⟨(R u1 Z206 1),Z5217,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u78 Z1553 78),(R (R Z5788 u96 96) u126 126),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6929 u16 16) u70 70),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3460,Z7552,Z3460,Z3460⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),(R (R Z5325 u84 84) u126 126),(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨Z1862,(R Z6044 u70 70),Z1862,Z1862⟩,⟨Z2651,(R (R Z7035 u64 64) u70 70),Z2651,Z2651⟩,⟨Z3735,(R Z7722 u64 64),Z3735,Z3735⟩⟩,⟨⟨Z993,Z5475,Z993,Z993⟩,⟨Z2046,Z6646,Z2046,Z2046⟩,⟨(R u87 Z2833 87),(R Z7263 u30 30),(R u87 Z2833 87),(R u87 Z2833 87)⟩,Z4236⟩,⟨⟨(R u87 Z1193 87),(R (R Z5703 u91 91) u126 126),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u43 Z2223 43),(R Z6820 u30 30),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u124 Z3079 124),(R (R Z7397 u16 16) u64 64),(R u124 Z3079 124),(R u124 Z3079 124)⟩,(R Z4564 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4650,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u96 96),(R Z5730 u126 126),(R (R (R Z1253 u72 72) u84 84) u96 96),(R (R (R Z1253 u72 72) u84 84) u96 96)⟩,⟨(R u45 Z2310 45),(R Z6868 u64 64),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3179 u64 64),Z7429,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z348 u72 72),Z5267,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),Z5818,(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2516 113),(R Z6960 u70 70),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3551,(R Z7622 u64 64),Z3551,Z3551⟩⟩,⟨⟨(R u78 (R Z719 u70 70) 78),(R (R Z5377 u84 84) u96 96),(R u78 (R Z719 u70 70) 78),(R u78 (R Z719 u70 70) 78)⟩,⟨(R u109 Z1918 109),(R Z6262 u16 16),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2718 113),Z7116,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3816,(R Z7791 u30 30),Z3816,Z3816⟩⟩,⟨⟨Z1096,Z5502,Z1096,Z1096⟩,⟨Z2066,(R Z6729 u70 70),Z2066,Z2066⟩,⟨Z2872,(R Z7305 u16 16),Z2872,Z2872⟩,Z4340⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4702 u126 126),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R u26 Z1333 26) u28 28) u30 30),(R Z5752 u126 126),(R (R (R u26 Z1333 26) u28 28) u30 30),(R (R (R u26 Z1333 26) u28 28) u30 30)⟩,⟨(R u109 Z2327 109),(R Z6889 u70 70),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3252,(R Z7467 u64 64),Z3252,Z3252⟩⟩,⟨⟨(R u65 Z449 65),Z5286,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1770,Z5842,Z1770,Z1770⟩,⟨(R u113 Z2549 113),(R Z6987 u70 70),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3618,(R Z7656 u30 30),Z3618,Z3618⟩⟩,⟨⟨Z776,(R (R Z5410 u84 84) u126 126),Z776,Z776⟩,⟨Z1970,(R Z6348 u64 64),Z1970,Z1970⟩,⟨Z2772,Z7189,Z2772,Z2772⟩,⟨Z3873,(R Z7829 u64 64),Z3873,Z3873⟩⟩,⟨⟨Z1130,(R (R Z5666 u91 91) u96 96),Z1130,Z1130⟩,⟨(R Z2099 u72 72),(R Z6765 u16 16),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2888,(R Z7340 u16 16),Z2888,Z2888⟩,(R Z4494 u91 91)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5202 u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1498,(R Z5770 u96 96),Z1498,Z1498⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6912 u70 70),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3352,(R Z7503 u30 30),Z3352,Z3352⟩⟩,⟨⟨(R u107 Z551 107),Z5306,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u107 Z1819 107),(R Z5871 u126 126),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2604 113),(R Z7018 u70 70),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3684,Z7682,Z3684,Z3684⟩⟩,⟨⟨(R (R Z930 u84 84) u90 90),(R Z5462 u126 126),(R (R Z930 u84 84) u90 90),(R (R Z930 u84 84) u90 90)⟩,⟨Z2018,Z6476,Z2018,Z2018⟩,⟨Z2816,Z7231,Z2816,Z2816⟩,(R Z4206 u91 91)⟩,⟨⟨(R u87 Z1180 87),(R Z5687 u91 91),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R Z2203 u108 108),(R Z6792 u64 64),(R Z2203 u108 108),(R Z2203 u108 108)⟩,⟨(R u124 Z2975 124),(R Z7374 u16 16),(R u124 Z2975 124),(R u124 Z2975 124)⟩,Z4534⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z5247 u91 91),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1575,Z5795,Z1575,Z1575⟩,⟨(R Z2484 u108 108),(R Z6933 u70 70),(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3467,Z7558,Z3467,Z3467⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z5354 u84 84) u91 91),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1867,(R Z6056 u70 70),Z1867,Z1867⟩,⟨(R u124 Z2659 124),(R Z7056 u16 16),(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3760,(R Z7772 u30 30),Z3760,Z3760⟩⟩,⟨⟨Z1001,Z5481,Z1001,Z1001⟩,⟨Z2050,Z6694,Z2050,Z2050⟩,⟨Z2843,Z7272,Z2843,Z2843⟩,(R Z4248 u126 126)⟩,⟨⟨(R u87 Z1197 87),(R Z5709 u96 96),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u107 Z2233 107),Z6827,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u124 (R u92 Z3087 92) 124),Z7405,(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩,(R Z4572 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4586 u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1212,(R (R Z5715 u96 96) u126 126),Z1212,Z1212⟩,⟨(R u107 Z2238 107),(R Z6848 u30 30),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u124 (R Z3099 u108 108) 124),Z7411,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨(R Z272 u14 14),(R Z5252 u91 91),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1584,Z5801,Z1584,Z1584⟩,⟨(R u49 Z2505 49),(R Z6940 u70 70),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3496,Z7576,Z3496,Z3496⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z5359 u84 84) u91 91),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1876,(R Z6094 u70 70),Z1876,Z1876⟩,⟨(R u124 Z2671 124),Z7070,(R u124 Z2671 124),(R u124 Z2671 124)⟩,⟨Z3765,(R Z7778 u30 30),Z3765,Z3765⟩⟩,⟨⟨(R Z1063 u23 23),Z5488,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z2055,(R Z6714 u70 70),Z2055,Z2055⟩,⟨Z2852,(R Z7289 u64 64),Z2852,Z2852⟩,(R (R Z4265 u84 84) u91 91)⟩⟩,⟨⟨⟨Z35,(R Z4668 u126 126),Z35,Z35⟩,⟨(R (R Z1302 u90 90) u91 91),(R Z5736 u126 126),(R (R Z1302 u90 90) u91 91),(R (R Z1302 u90 90) u91 91)⟩,⟨(R u109 Z2315 109),(R Z6873 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3211,Z7438,Z3211,Z3211⟩⟩,⟨⟨(R u8 Z360 8),(R Z5272 u96 96),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5824,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2521 113),(R Z6969 u70 70),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3575,(R Z7632 u64 64),Z3575,Z3575⟩⟩,⟨⟨Z724,(R Z5385 u84 84),Z724,Z724⟩,⟨Z1939,Z6298,Z1939,Z1939⟩,⟨Z2731,Z7146,Z2731,Z2731⟩,⟨Z3825,Z7797,Z3825,Z3825⟩⟩,⟨⟨Z1105,(R Z5654 u91 91),Z1105,Z1105⟩,⟨Z2077,Z6740,Z2077,Z2077⟩,⟨Z2877,(R (R Z7319 u16 16) u64 64),Z2877,Z2877⟩,Z4356⟩⟩,⟨⟨⟨(R Z87 u70 70),(R Z4716 u126 126),(R Z87 u70 70),(R Z87 u70 70)⟩,⟨(R Z1385 u28 28),(R Z5757 u96 96),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 Z2332 45),(R Z6898 u70 70),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3262,Z7477,Z3262,Z3262⟩⟩,⟨⟨(R u76 Z489 76),Z5292,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1775,Z5849,Z1775,Z1775⟩,⟨(R u113 Z2555 113),(R (R Z7003 u30 30) u70 70),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3635,Z7668,Z3635,Z3635⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5446 u91 91),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1983,Z6406,Z1983,Z1983⟩,⟨(R Z2782 u126 126),Z7198,(R Z2782 u126 126),(R Z2782 u126 126)⟩,⟨Z3878,Z7837,Z3878,Z3878⟩⟩,⟨⟨(R Z1142 u70 70),(R Z5673 u91 91),(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6778 u16 16) u64 64),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u49 Z2902 49),(R Z7347 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩,(R (R Z4508 u91 91) u126 126)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z5210 u91 91),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1510,(R (R Z5777 u96 96) u126 126),Z1510,Z1510⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z6919 u16 16) u70 70),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3378,Z7517,Z3378,Z3378⟩⟩,⟨⟨(R u76 Z596 76),(R Z5316 u84 84),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1837,Z6006,Z1837,Z1837⟩,⟨(R u113 Z2616 113),(R Z7024 u70 70),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3710,(R Z7697 u30 30),Z3710,Z3710⟩⟩,⟨⟨(R Z958 u23 23),(R Z5467 u96 96),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z2026,Z6502,Z2026,Z2026⟩,⟨(R u87 Z2822 87),(R Z7237 u64 64),(R u87 Z2822 87),(R u87 Z2822 87)⟩,(R Z4216 u96 96)⟩,⟨⟨(R u87 Z1185 87),(R Z5693 u91 91),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u43 Z2212 43),Z6801,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u43 Z3016 43),(R Z7386 u16 16),(R u43 Z3016 43),(R u43 Z3016 43)⟩,(R Z4548 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4616 u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u8 Z1217 8),Z5721,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u43 Z2243 43),(R Z6852 u30 30),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u45 Z3121 45),Z7418,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R Z326 u23 23),(R Z5257 u91 91),(R Z326 u23 23),(R Z326 u23 23)⟩,⟨(R u87 Z1612 87),Z5806,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u113 Z2509 113),(R (R Z6945 u64 64) u70 70),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3506,(R Z7597 u30 30),Z3506,Z3506⟩⟩,⟨⟨(R u78 Z700 78),(R Z5366 u84 84),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R Z1885 u108 108),(R Z6172 u16 16),(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨(R u49 Z2688 49),Z7089,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3794,(R Z7783 u30 30),Z3794,Z3794⟩⟩,⟨⟨(R u87 Z1070 87),Z5493,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R u8 Z2059 8),(R Z6719 u70 70),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨(R Z2864 u64 64),(R Z7295 u16 16),(R Z2864 u64 64),(R Z2864 u64 64)⟩,(R Z4296 u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4678,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u26 Z1315 26),(R Z5741 u126 126),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u109 Z2320 109),(R Z6880 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3236 u64 64),(R Z7455 u30 30),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u8 Z369 8),Z5277,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1731,(R Z5830 u126 126),Z1731,Z1731⟩,⟨(R u49 Z2525 49),(R Z6976 u70 70),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3595,Z7639,Z3595,Z3595⟩⟩,⟨⟨(R Z749 u16 16),(R Z5396 u84 84),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1956,(R Z6314 u30 30),Z1956,Z1956⟩,⟨Z2750,Z7160,Z2750,Z2750⟩,⟨Z3829,(R Z7807 u64 64),Z3829,Z3829⟩⟩,⟨⟨Z1114,(R Z5658 u91 91),Z1114,Z1114⟩,⟨Z2083,Z6750,Z2083,Z2083⟩,⟨Z2881,(R Z7328 u16 16),Z2881,Z2881⟩,(R (R Z4474 u91 91) u96 96)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4732 u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1488 u30 30),(R Z5762 u96 96),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u109 Z2356 109),(R Z6902 u70 70),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u124 Z3307 124),(R Z7482 u64 64),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨(R u76 Z500 76),Z5297,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1781,Z5856,Z1781,Z1781⟩,⟨Z2574,(R (R Z7007 u30 30) u70 70),Z2574,Z2574⟩,⟨Z3670,Z7675,Z3670,Z3670⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5450 u91 91),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1992 u70 70),Z6430,(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R Z2786 u126 126),Z7210,(R Z2786 u126 126),(R Z2786 u126 126)⟩,⟨Z3882,(R Z7842 u64 64),Z3882,Z3882⟩⟩,⟨⟨(R Z1146 u70 70),(R (R Z5678 u91 91) u126 126),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z2175,(R Z6784 u30 30),Z2175,Z2175⟩,⟨(R u113 Z2930 113),(R (R Z7362 u16 16) u30 30),(R u113 Z2930 113),(R u113 Z2930 113)⟩,(R Z4516 u96 96)⟩⟩,⟨⟨⟨Z194,Z5214,Z194,Z194⟩,⟨Z1516,(R Z5782 u96 96),Z1516,Z1516⟩,⟨(R Z2457 u16 16),(R (R Z6925 u16 16) u70 70),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3392,(R Z7535 u30 30),Z3392,Z3392⟩⟩,⟨⟨(R u92 (R u76 Z603 76) 92),(R Z5321 u84 84),(R u92 (R u76 Z603 76) 92),(R u92 (R u76 Z603 76) 92)⟩,⟨Z1856,(R Z6028 u64 64),Z1856,Z1856⟩,⟨Z2647,(R (R Z7030 u64 64) u70 70),Z2647,Z2647⟩,⟨Z3716,Z7710,Z3716,Z3716⟩⟩,⟨⟨(R (R Z986 u84 84) u91 91),(R Z5472 u96 96),(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨Z2038,(R Z6532 u64 64),Z2038,Z2038⟩,⟨Z2830,(R Z7257 u30 30),Z2830,Z2830⟩,Z4230⟩,⟨⟨(R u87 Z1189 87),(R Z5698 u91 91),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u43 Z2218 43),Z6812,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R (R Z7391 u16 16) u64 64),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩,(R Z4558 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4642 u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u8 Z1221 8),Z5726,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u45 Z2300 45),Z6857,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u109 Z3150 109),Z7423,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u87 Z343 87),Z5263,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R (R Z1621 u91 91) u96 96),(R Z5812 u126 126),(R (R Z1621 u91 91) u96 96),(R (R Z1621 u91 91) u96 96)⟩,⟨(R u113 Z2513 113),(R Z6957 u70 70),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3524,(R (R Z7604 u30 30) u64 64),Z3524,Z3524⟩⟩,⟨⟨(R u78 Z713 78),(R (R Z5374 u84 84) u96 96),(R u78 Z713 78),(R u78 Z713 78)⟩,⟨Z1890,Z6218,Z1890,Z1890⟩,⟨(R u113 Z2712 113),(R Z7109 u30 30),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3810,(R Z7787 u30 30),Z3810,Z3810⟩⟩,⟨⟨(R u87 Z1083 87),Z5498,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2063,(R Z6724 u70 70),Z2063,Z2063⟩,⟨Z2868,(R Z7301 u16 16),Z2868,Z2868⟩,(R Z4324 u91 91)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4692,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R u26 Z1328 26) u28 28) u30 30),Z5746,(R (R (R u26 Z1328 26) u28 28) u30 30),(R (R (R u26 Z1328 26) u28 28) u30 30)⟩,⟨(R u109 Z2324 109),(R Z6886 u70 70),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3241,(R Z7459 u30 30),Z3241,Z3241⟩⟩,⟨⟨(R u65 Z434 65),Z5281,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1756,(R Z5837 u126 126),Z1756,Z1756⟩,⟨(R u49 Z2530 49),(R (R Z6983 u30 30) u70 70),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3615,(R Z7653 u30 30),Z3615,Z3615⟩⟩,⟨⟨Z772,(R (R Z5406 u84 84) u126 126),Z772,Z772⟩,⟨Z1966,Z6332,Z1966,Z1966⟩,⟨Z2763,(R (R Z7179 u16 16) u30 30),Z2763,Z2763⟩,⟨Z3861,(R Z7817 u64 64),Z3861,Z3861⟩⟩,⟨⟨Z1125,(R (R Z5663 u91 91) u96 96),Z1125,Z1125⟩,⟨Z2092,Z6762,Z2092,Z2092⟩,⟨Z2885,(R Z7335 u16 16),Z2885,Z2885⟩,(R Z4488 u91 91)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5198 u84 84) u96 96),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1494,(R Z5767 u96 96),Z1494,Z1494⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (R Z6908 u30 30) u70 70),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3322,(R Z7488 u64 64),Z3322,Z3322⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),Z5302,(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨(R u43 Z1792 43),(R Z5864 u126 126),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2588 49),(R Z7012 u70 70),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3677,Z7679,Z3677,Z3677⟩⟩,⟨⟨Z883,Z5457,Z883,Z883⟩,⟨Z1996,(R Z6448 u64 64),Z1996,Z1996⟩,⟨(R Z2810 u23 23),Z7223,(R Z2810 u23 23),(R Z2810 u23 23)⟩,⟨Z3886,(R Z7851 u64 64),Z3886,Z3886⟩⟩,⟨⟨(R u87 Z1177 87),(R Z5683 u91 91),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2180,Z6789,Z2180,Z2180⟩,⟨Z2946,(R (R (R Z7369 u16 16) u30 30) u64 64),Z2946,Z2946⟩,Z4524⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5218,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R (R Z1567 u90 90) u96 96) u126 126),Z5790,(R (R (R Z1567 u90 90) u96 96) u126 126),(R (R (R Z1567 u90 90) u96 96) u126 126)⟩,⟨Z2481,(R (R Z6930 u16 16) u70 70),Z2481,Z2481⟩,⟨Z3462,Z7555,Z3462,Z3462⟩⟩,⟨⟨Z618,(R Z5326 u84 84),Z618,Z618⟩,⟨Z1863,(R Z6050 u70 70),Z1863,Z1863⟩,⟨(R Z2652 u60 60),(R (R Z7036 u64 64) u70 70),(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3756,(R Z7729 u64 64),Z3756,Z3756⟩⟩,⟨⟨Z995,Z5477,Z995,Z995⟩,⟨Z2047,(R Z6652 u64 64),Z2047,Z2047⟩,⟨Z2834,(R (R Z7264 u30 30) u64 64),Z2834,Z2834⟩,Z4238⟩,⟨⟨(R u87 Z1194 87),(R Z5704 u91 91),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u43 Z2224 43),Z6822,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u124 (R u92 Z3082 92) 124),Z7398,(R u124 (R u92 Z3082 92) 124),(R u124 (R u92 Z3082 92) 124)⟩,(R Z4566 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4652,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1254,Z5731,Z1254,Z1254⟩,⟨(R u45 Z2311 45),Z6869,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R (R Z3180 u30 30) u64 64),Z7430,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u8 Z354 8),(R Z5268 u96 96),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5819,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2517 113),(R (R Z6962 u30 30) u70 70),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3564,(R Z7626 u64 64),Z3564,Z3564⟩⟩,⟨⟨(R u78 Z720 78),(R (R Z5378 u84 84) u96 96),(R u78 Z720 78),(R u78 Z720 78)⟩,⟨(R u109 Z1924 109),(R Z6264 u16 16),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2719 113),(R Z7117 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3817,(R Z7792 u30 30),Z3817,Z3817⟩⟩,⟨⟨Z1098,(R Z5504 u126 126),Z1098,Z1098⟩,⟨(R u8 Z2067 8),(R (R Z6730 u64 64) u70 70),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2873,(R (R Z7306 u16 16) u64 64),Z2873,Z2873⟩,Z4344⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4704 u126 126),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1371,(R Z5753 u96 96),Z1371,Z1371⟩,⟨(R u109 Z2328 109),(R (R Z6892 u30 30) u70 70),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3255,Z7468,Z3255,Z3255⟩⟩,⟨⟨Z455,Z5287,Z455,Z455⟩,⟨Z1771,Z5843,Z1771,Z1771⟩,⟨(R u113 Z2551 113),(R Z6988 u70 70),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3619,(R Z7657 u30 30),Z3619,Z3619⟩⟩,⟨⟨(R u78 (R u76 Z804 76) 78),(R Z5411 u84 84),(R u78 (R u76 Z804 76) 78),(R u78 (R u76 Z804 76) 78)⟩,⟨Z1972,Z6356,Z1972,Z1972⟩,⟨Z2773,Z7190,Z2773,Z2773⟩,⟨Z3874,Z7833,Z3874,Z3874⟩⟩,⟨⟨Z1132,(R (R Z5667 u91 91) u96 96),Z1132,Z1132⟩,⟨(R Z2100 u72 72),(R Z6767 u16 16),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2889,(R Z7341 u16 16),Z2889,Z2889⟩,(R Z4496 u91 91)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5203 u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1499,(R (R Z5772 u96 96) u126 126),Z1499,Z1499⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6913 u70 70),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3357,Z7506,Z3357,Z3357⟩⟩,⟨⟨(R u107 Z556 107),(R Z5308 u126 126),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u107 Z1827 107),Z5972,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2605 113),(R Z7020 u70 70),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3686,Z7683,Z3686,Z3686⟩⟩,⟨⟨(R (R Z931 u84 84) u90 90),Z5463,(R (R Z931 u84 84) u90 90),(R (R Z931 u84 84) u90 90)⟩,⟨Z2020,Z6478,Z2020,Z2020⟩,⟨(R u87 Z2817 87),Z7232,(R u87 Z2817 87),(R u87 Z2817 87)⟩,(R Z4208 u91 91)⟩,⟨⟨(R u87 Z1181 87),(R Z5688 u91 91),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R Z2204 u108 108),Z6794,(R Z2204 u108 108),(R Z2204 u108 108)⟩,⟨(R u124 Z2986 124),(R Z7375 u16 16),(R u124 Z2986 124),(R u124 Z2986 124)⟩,Z4536⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z5248 u91 91) u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1576,Z5796,Z1576,Z1576⟩,⟨(R Z2486 u108 108),(R Z6934 u70 70),(R Z2486 u108 108),(R Z2486 u108 108)⟩,⟨Z3488,(R Z7560 u64 64),Z3488,Z3488⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z5355 u84 84) u91 91),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1869,(R Z6058 u70 70),Z1869,Z1869⟩,⟨Z2660,(R Z7057 u16 16),Z2660,Z2660⟩,⟨Z3761,(R Z7774 u30 30),Z3761,Z3761⟩⟩,⟨⟨Z1002,Z5483,Z1002,Z1002⟩,⟨Z2051,(R Z6708 u64 64),Z2051,Z2051⟩,⟨Z2844,Z7278,Z2844,Z2844⟩,Z4250⟩,⟨⟨(R u87 Z1198 87),(R Z5710 u96 96),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u107 Z2234 107),(R Z6828 u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u124 Z3089 124),Z7406,(R u124 Z3089 124),(R u124 Z3089 124)⟩,(R Z4574 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4588 u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u8 Z1213 8),(R Z5716 u96 96),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u107 Z2239 107),(R Z6849 u30 30),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3105,Z7412,Z3105,Z3105⟩⟩,⟨⟨Z300,(R Z5253 u91 91),Z300,Z300⟩,⟨Z1585,Z5802,Z1585,Z1585⟩,⟨(R u113 Z2506 113),(R Z6941 u70 70),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3498,(R Z7577 u64 64),Z3498,Z3498⟩⟩,⟨⟨(R u109 Z663 109),(R (R (R Z5361 u84 84) u91 91) u126 126),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1879,(R (R Z6100 u64 64) u70 70),Z1879,Z1879⟩,⟨(R Z2677 u84 84),(R Z7073 u30 30),(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3767,(R Z7780 u30 30),Z3767,Z3767⟩⟩,⟨⟨(R Z1064 u23 23),Z5489,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R u8 Z2056 8),(R (R Z6715 u16 16) u70 70),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2853,(R Z7292 u64 64),Z2853,Z2853⟩,(R (R Z4267 u84 84) u91 91)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4672,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1304 u90 90) u91 91),Z5737,(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,⟨(R u109 Z2316 109),Z6874,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3232 u64 64),Z7440,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u8 Z363 8),(R Z5273 u96 96),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5826 u126 126),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2522,(R (R Z6970 u64 64) u70 70),Z2522,Z2522⟩,⟨Z3578,Z7636,Z3578,Z3578⟩⟩,⟨⟨(R Z746 u16 16),(R Z5390 u84 84),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1943,Z6300,Z1943,Z1943⟩,⟨Z2734,(R Z7151 u64 64),Z2734,Z2734⟩,⟨Z3826,Z7804,Z3826,Z3826⟩⟩,⟨⟨Z1107,(R Z5655 u91 91),Z1107,Z1107⟩,⟨Z2078,Z6742,Z2078,Z2078⟩,⟨Z2878,(R Z7320 u16 16),Z2878,Z2878⟩,Z4368⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4718,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1466,(R (R Z5759 u96 96) u126 126),Z1466,Z1466⟩,⟨(R u45 Z2334 45),(R Z6899 u70 70),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3263,(R Z7478 u64 64),Z3263,Z3263⟩⟩,⟨⟨(R u78 Z492 78),Z5293,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1778,(R Z5852 u126 126),Z1778,Z1778⟩,⟨(R u113 Z2556 113),(R (R Z7004 u30 30) u70 70),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3639,Z7671,Z3639,Z3639⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5447 u91 91),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1986,(R Z6414 u30 30),Z1986,Z1986⟩,⟨Z2783,(R Z7201 u64 64),Z2783,Z2783⟩,⟨Z3879,(R Z7839 u64 64),Z3879,Z3879⟩⟩,⟨⟨Z1143,(R Z5674 u91 91),Z1143,Z1143⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6779,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u113 Z2921 113),(R Z7348 u16 16),(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R Z4510 u91 91)⟩⟩,⟨⟨⟨(R u76 Z176 76),Z5211,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1513,(R Z5778 u96 96),Z1513,Z1513⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z6920 u16 16) u70 70),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3380,(R Z7521 u64 64),Z3380,Z3380⟩⟩,⟨⟨(R u92 (R u76 Z597 76) 92),(R (R Z5317 u84 84) u96 96),(R u92 (R u76 Z597 76) 92),(R u92 (R u76 Z597 76) 92)⟩,⟨Z1849,Z6008,Z1849,Z1849⟩,⟨(R u113 Z2617 113),(R Z7025 u70 70),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3712,(R Z7699 u30 30),Z3712,Z3712⟩⟩,⟨⟨(R Z959 u23 23),(R Z5468 u96 96),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z2028,Z6506,Z2028,Z2028⟩,⟨(R u87 Z2823 87),(R Z7239 u30 30),(R u87 Z2823 87),(R u87 Z2823 87)⟩,Z4220⟩,⟨⟨(R u87 Z1186 87),(R Z5694 u91 91),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u43 Z2213 43),Z6803,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u43 Z3018 43),(R (R Z7387 u16 16) u64 64),(R u43 Z3018 43),(R u43 Z3018 43)⟩,Z4550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4630,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u8 Z1218 8),(R Z5723 u126 126),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u43 Z2244 43),(R Z6853 u30 30),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u109 Z3143 109),Z7419,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u87 Z340 87),(R Z5258 u96 96),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u87 Z1613 87),Z5807,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u113 Z2510 113),(R Z6948 u70 70),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3517,(R Z7599 u30 30),Z3517,Z3517⟩⟩,⟨⟨(R u78 Z703 78),(R Z5368 u84 84),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R Z1887 u108 108),Z6182,(R Z1887 u108 108),(R Z1887 u108 108)⟩,⟨(R u49 Z2694 49),(R Z7098 u30 30),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3795,(R Z7784 u30 30),Z3795,Z3795⟩⟩,⟨⟨(R u87 Z1071 87),Z5494,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2060,(R Z6720 u70 70),Z2060,Z2060⟩,⟨(R Z2865 u64 64),(R Z7296 u16 16),(R Z2865 u64 64),(R Z2865 u64 64)⟩,(R (R Z4308 u84 84) u126 126)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4686 u126 126),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u26 Z1316 26),Z5742,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u109 Z2321 109),(R Z6882 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3237,(R Z7456 u30 30),Z3237,Z3237⟩⟩,⟨⟨(R u8 Z372 8),Z5278,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1742,Z5831,Z1742,Z1742⟩,⟨(R u49 Z2526 49),(R Z6978 u70 70),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3596,Z7641,Z3596,Z3596⟩⟩,⟨⟨Z750,(R Z5398 u84 84),Z750,Z750⟩,⟨Z1959,(R Z6316 u30 30),Z1959,Z1959⟩,⟨Z2751,(R Z7162 u64 64),Z2751,Z2751⟩,⟨Z3830,(R Z7811 u64 64),Z3830,Z3830⟩⟩,⟨⟨(R Z1117 u30 30),(R Z5659 u91 91),(R Z1117 u30 30),(R Z1117 u30 30)⟩,⟨Z2086,Z6752,Z2086,Z2086⟩,⟨Z2882,(R Z7330 u16 16),Z2882,Z2882⟩,(R (R Z4476 u91 91) u96 96)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5193 u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1489 u30 30),(R Z5763 u96 96),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 Z2357 109),(R Z6903 u70 70),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R (R Z3314 u96 96) u126 126),Z7484,(R (R Z3314 u96 96) u126 126),(R (R Z3314 u96 96) u126 126)⟩⟩,⟨⟨(R u78 Z503 78),Z5298,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1782,(R Z5858 u126 126),Z1782,Z1782⟩,⟨Z2575,(R (R (R Z7008 u30 30) u64 64) u70 70),Z2575,Z2575⟩,⟨Z3671,Z7676,Z3671,Z3671⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5452 u91 91) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1993 u70 70),Z6436,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2787,Z7215,Z2787,Z2787⟩,⟨Z3883,Z7843,Z3883,Z3883⟩⟩,⟨⟨(R Z1147 u70 70),(R Z5679 u91 91),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z2176,Z6786,Z2176,Z2176⟩,⟨(R u113 Z2934 113),(R (R Z7364 u16 16) u30 30),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z4518⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5215,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1517,(R (R Z5784 u96 96) u126 126),Z1517,Z1517⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6927 u16 16) u70 70),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3395,(R (R Z7538 u30 30) u64 64),Z3395,Z3395⟩⟩,⟨⟨(R u92 (R u76 Z605 76) 92),(R Z5322 u84 84),(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,⟨Z1858,(R Z6034 u70 70),Z1858,Z1858⟩,⟨(R Z2649 u60 60),(R Z7032 u70 70),(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3719,(R Z7711 u64 64),Z3719,Z3719⟩⟩,⟨⟨Z990,Z5473,Z990,Z990⟩,⟨Z2043,(R Z6578 u30 30),Z2043,Z2043⟩,⟨(R u87 Z2831 87),(R Z7259 u30 30),(R u87 Z2831 87),(R u87 Z2831 87)⟩,Z4232⟩,⟨⟨(R u87 Z1190 87),(R (R Z5700 u91 91) u126 126),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u43 Z2221 43),(R Z6817 u64 64),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u107 Z3037 107),(R Z7392 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩,(R Z4560 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4644 u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1223 u23 23),Z5727,(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R u45 Z2301 45),(R Z6862 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u109 Z3151 109),(R Z7425 u30 30),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u87 Z345 87),Z5264,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),Z5813,(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,⟨(R u113 Z2514 113),(R (R Z6958 u64 64) u70 70),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3525,(R Z7617 u64 64),Z3525,Z3525⟩⟩,⟨⟨(R u78 Z716 78),(R (R Z5375 u84 84) u96 96),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R u45 Z1892 45),(R Z6232 u64 64),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2713 113),Z7112,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3811,(R Z7788 u30 30),Z3811,Z3811⟩⟩,⟨⟨Z1093,Z5499,Z1093,Z1093⟩,⟨(R u8 Z2064 8),(R Z6725 u70 70),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2869,(R Z7302 u16 16),Z2869,Z2869⟩,(R Z4330 u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4694,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R u26 Z1329 26) u28 28) u30 30),(R Z5748 u126 126),(R (R (R u26 Z1329 26) u28 28) u30 30),(R (R (R u26 Z1329 26) u28 28) u30 30)⟩,⟨(R u109 Z2325 109),(R Z6887 u70 70),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3244,(R (R Z7460 u30 30) u64 64),Z3244,Z3244⟩⟩,⟨⟨(R u65 Z440 65),(R Z5283 u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1768,Z5839,Z1768,Z1768⟩,⟨(R u49 Z2531 49),(R Z6985 u70 70),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3616,(R Z7654 u30 30),Z3616,Z3616⟩⟩,⟨⟨Z773,(R Z5407 u84 84),Z773,Z773⟩,⟨Z1967,Z6336,Z1967,Z1967⟩,⟨Z2764,(R Z7182 u16 16),Z2764,Z2764⟩,⟨Z3866,Z7821,Z3866,Z3866⟩⟩,⟨⟨Z1126,(R (R Z5664 u91 91) u96 96),Z1126,Z1126⟩,⟨(R Z2097 u72 72),(R Z6763 u64 64),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2886,(R Z7338 u16 16),Z2886,Z2886⟩,(R Z4490 u91 91)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5199 u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1496,(R Z5768 u96 96),Z1496,Z1496⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6910 u70 70),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3328,(R Z7500 u64 64),Z3328,Z3328⟩⟩,⟨⟨(R u107 (R u76 Z545 76) 107),Z5303,(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨(R u107 Z1815 107),Z5865,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2602 113),(R Z7013 u70 70),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3679,Z7680,Z3679,Z3679⟩⟩,⟨⟨(R u26 Z894 26),Z5459,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z2006,(R Z6458 u30 30),Z2006,Z2006⟩,⟨(R Z2813 u23 23),(R Z7226 u64 64),(R Z2813 u23 23),(R Z2813 u23 23)⟩,Z4194⟩,⟨⟨(R u87 Z1178 87),(R (R Z5685 u91 91) u126 126),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2201,Z6790,Z2201,Z2201⟩,⟨(R u26 Z2956 26),(R Z7372 u16 16),(R u26 Z2956 26),(R u26 Z2956 26)⟩,Z4530⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z5220 u126 126),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1572,Z5791,Z1572,Z1572⟩,⟨(R Z2482 u108 108),(R (R (R Z6931 u16 16) u64 64) u70 70),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3464,(R Z7556 u64 64),Z3464,Z3464⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z5352 u84 84) u91 91),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1864,(R Z6052 u70 70),Z1864,Z1864⟩,⟨(R Z2653 u60 60),(R Z7053 u16 16),(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3758,(R Z7732 u64 64),Z3758,Z3758⟩⟩,⟨⟨Z996,(R Z5479 u126 126),Z996,Z996⟩,⟨Z2048,(R Z6672 u64 64),Z2048,Z2048⟩,⟨Z2840,Z7266,Z2840,Z2840⟩,Z4240⟩,⟨⟨(R u87 Z1195 87),(R (R Z5707 u91 91) u126 126),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u43 Z2225 43),Z6823,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u124 Z3083 124),Z7399,(R u124 Z3083 124),(R u124 Z3083 124)⟩,(R Z4568 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4654,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u26 Z1255 26),Z5732,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u45 Z2312 45),Z6870,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R Z3181 u30 30) u64 64),Z7432,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u8 Z356 8),(R Z5269 u96 96),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R Z5821 u126 126),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2518 113),(R Z6965 u70 70),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3566,Z7628,Z3566,Z3566⟩⟩,⟨⟨(R u78 (R Z721 u70 70) 78),(R (R (R Z5380 u84 84) u96 96) u126 126),(R u78 (R Z721 u70 70) 78),(R u78 (R Z721 u70 70) 78)⟩,⟨(R u109 Z1925 109),(R (R Z6290 u16 16) u64 64),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2720 113),(R Z7139 u30 30),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3818,(R (R Z7793 u30 30) u64 64),Z3818,Z3818⟩⟩,⟨⟨Z1099,Z5505,Z1099,Z1099⟩,⟨(R u8 Z2068 8),(R Z6732 u16 16),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2874,(R Z7309 u16 16),Z2874,Z2874⟩,Z4346⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4706,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1381 u28 28),(R Z5754 u96 96),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2329,(R Z6893 u70 70),Z2329,Z2329⟩,⟨Z3258,(R Z7473 u64 64),Z3258,Z3258⟩⟩,⟨⟨Z459,Z5288,Z459,Z459⟩,⟨Z1772,(R Z5845 u126 126),Z1772,Z1772⟩,⟨(R u113 Z2552 113),(R (R Z6991 u64 64) u70 70),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3620,(R (R Z7659 u30 30) u64 64),Z3620,Z3620⟩⟩,⟨⟨(R u78 Z807 78),(R Z5443 u91 91),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1975,Z6384,Z1975,Z1975⟩,⟨Z2776,(R Z7193 u30 30),Z2776,Z2776⟩,⟨Z3875,Z7834,Z3875,Z3875⟩⟩,⟨⟨Z1134,(R (R Z5668 u91 91) u96 96),Z1134,Z1134⟩,⟨(R Z2101 u72 72),(R Z6771 u16 16),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2890,(R (R Z7342 u16 16) u64 64),Z2890,Z2890⟩,(R Z4498 u91 91)⟩⟩,⟨⟨⟨Z139,(R Z5204 u84 84),Z139,Z139⟩,⟨Z1500,(R Z5773 u96 96),Z1500,Z1500⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z6916 u64 64) u70 70),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3359,Z7507,Z3359,Z3359⟩⟩,⟨⟨(R u76 Z592 76),Z5309,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u107 Z1828 107),Z5976,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2612 113),(R (R Z7021 u64 64) u70 70),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3688,(R Z7684 u64 64),Z3688,Z3688⟩⟩,⟨⟨(R (R Z933 u84 84) u90 90),(R Z5464 u96 96),(R (R Z933 u84 84) u90 90),(R (R Z933 u84 84) u90 90)⟩,⟨Z2021,Z6486,Z2021,Z2021⟩,⟨Z2819,Z7233,Z2819,Z2819⟩,Z4210⟩,⟨⟨(R u87 Z1182 87),(R Z5689 u91 91),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R Z2205 u108 108),Z6795,(R Z2205 u108 108),(R Z2205 u108 108)⟩,⟨(R (R Z2997 u90 90) u126 126),(R (R Z7376 u16 16) u64 64),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩,Z4538⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z5249 u91 91),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1578,Z5797,Z1578,Z1578⟩,⟨(R u49 Z2490 49),(R Z6935 u70 70),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3489,Z7567,Z3489,Z3489⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z5356 u84 84) u91 91),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1870,(R (R Z6066 u30 30) u70 70),Z1870,Z1870⟩,⟨(R u124 Z2662 124),(R Z7060 u16 16),(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3762,(R (R Z7775 u30 30) u64 64),Z3762,Z3762⟩⟩,⟨⟨Z1005,Z5484,Z1005,Z1005⟩,⟨Z2052,(R Z6710 u64 64),Z2052,Z2052⟩,⟨Z2846,Z7281,Z2846,Z2846⟩,Z4252⟩,⟨⟨(R u87 Z1199 87),(R Z5711 u96 96),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u107 Z2235 107),Z6833,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u124 (R u92 Z3091 92) 124),Z7407,(R u124 (R u92 Z3091 92) 124),(R u124 (R u92 Z3091 92) 124)⟩,(R Z4576 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29819 ok29819)
