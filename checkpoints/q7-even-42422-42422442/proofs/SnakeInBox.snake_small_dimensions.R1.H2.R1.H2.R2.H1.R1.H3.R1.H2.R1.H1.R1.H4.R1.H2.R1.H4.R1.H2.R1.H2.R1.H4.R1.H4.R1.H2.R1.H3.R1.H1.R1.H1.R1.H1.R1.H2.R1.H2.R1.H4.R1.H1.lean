import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s34155 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244351) (lf 134151559610406) (lf 57349)) (node (lf 1035927981061849222) (lf 9664102416) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14832672909) (lf 8855337969871575646252) (lf 14832672909) (lf 14832672909)) (node (lf 7315742763) (lf 720654014831771656) (lf 7315742763) (lf 7315742763))) (node (node (lf 13490069641) (lf 3449251) (lf 127556100358206) (lf 13490069641)) (node (lf 11215908654132547092496) (lf 139646432772124) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1728659) (lf 900825483422728244) (lf 1728659) (lf 1728659)) (node (lf 62129722695729) (lf 6125057699778824273932) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 88520417992845) (lf 1135014319085289502) (lf 88520417992845) (lf 88520417992845)) (node (lf 16845889707) (lf 1135043453861691420) (lf 16845889707) (lf 16845889707)) (node (lf 1007643) (lf 9371954901322555981888) (lf 1007643) (lf 1007643)) (node (lf 16712130743) (lf 7010501419716539875348) (lf 16712130743) (lf 16712130743))) (node (node (lf 1777825) (lf 1135012670153392192) (lf 1777825) (lf 1777825)) (node (lf 6912811079) (lf 9150666011339979096094) (lf 6912811079) (lf 6912811079)) (node (lf 1925315) (lf 116010423418930) (lf 1925315) (lf 1925315)) (node (lf 9408965512754617893054) (lf 1071984265401319528) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1335443) (lf 3490121) (lf 114360618450986) (lf 1335443)) (node (lf 1053936882281627786) (lf 1143993478645448720) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 131405666967751) (lf 16912449588) (lf 131405666967751) (lf 131405666967751)) (node (lf 13429734148749317144620) (lf 846766899026231304) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1155085) (lf 3441023) (lf 129757942218856) (lf 1155085)) (node (lf 1466419) (lf 100059182432284) (lf 1466419) (lf 1466419)) (node (lf 974937) (lf 1080980466318344244) (lf 974937) (lf 974937)) (node (lf 132506789224625) (lf 93467883945996) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 114909770817673) (lf 12214362166) (lf 114909770817673) (lf 114909770817673)) (node (lf 69823350956063) (lf 105563719991326) (lf 69823350956063) (lf 69823350956063)) (node (lf 9224371956932425629850) (lf 9372026966613175435342) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16712130793) (lf 114359142055956) (lf 16712130793) (lf 16712130793))) (node (node (lf 10551960965571011592206) (lf 1117015863829921888) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 57729796874249) (lf 100059182432296) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906709733) (lf 116011094540324) (lf 15906709733) (lf 15906709733)) (node (lf 3162383) (lf 7010528450110397169700) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13221568645) (lf 3408225) (lf 8560226095687728234544) (lf 13221568645)) (node (lf 130304007577771) (lf 9298086833846011674640) (lf 130304007577771) (lf 130304007577771)) (node (lf 53331750412305) (lf 136352327729216) (lf 53331750412305) (lf 53331750412305)) (node (lf 16980484269) (lf 8560081958509419560968) (lf 16980484269) (lf 16980484269))) (node (node (lf 1171471) (lf 900827137522073616) (lf 1171471) (lf 1171471)) (node (lf 1499191) (lf 1144014369366392860) (lf 1499191) (lf 1499191)) (node (lf 1827015) (lf 9298023804341949300790) (lf 1827015) (lf 1827015)) (node (lf 66528306159669) (lf 130851279847436) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 7748434236364146507923) (lf 16912769148) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 21475369022) (lf 1144001175226843166) (lf 21475369022) (lf 21475369022)) (node (lf 1040479) (lf 950349690455752712) (lf 1040479) (lf 1040479)) (node (lf 17114816747) (lf 765703206855852070) (lf 17114816747) (lf 17114816747))) (node (node (lf 12953329809) (lf 927820693310242832) (lf 12953329809) (lf 12953329809)) (node (lf 128107668906181) (lf 1008911876090232872) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040927463) (lf 14966669354) (lf 16040927463) (lf 16040927463)) (node (lf 3440927) (lf 936852087592583204) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13355786375) (lf 3195245) (lf 129754318340146) (lf 13355786375)) (node (lf 8707709976289488486564) (lf 1008893184392282140) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 132505178595473) (lf 138552693194836) (lf 132505178595473) (lf 132505178595473)) (node (lf 140203773485263) (lf 134149546344456) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 927828394254614662) (lf 131948911812636) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 2039991) (lf 954876376337989660) (lf 2039991) (lf 2039991)) (node (lf 16711885013) (lf 9298059838636526469184) (lf 16711885013) (lf 16711885013)) (node (lf 1135043461982863588) (lf 12617629710) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1499287) (lf 954870335600754742) (lf 1499287) (lf 1499287)) (node (lf 1630403) (lf 8265042151815214858270) (lf 1630403) (lf 1630403)) (node (lf 1013431976714698912) (lf 1004417075643023374) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 1139548161054703836) (lf 882802294725836848) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 88255274414894044026257412) (lf 9297870661063897497616) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1663115) (lf 1144050653250650152) (lf 1663115) (lf 1663115)) (node (lf 108807456308923179341512744) (lf 14966833214) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3244331) (lf 134151425392676) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1106053) (lf 3440961) (lf 8707655929791062081578) (lf 1106053)) (node (lf 26940786663433) (lf 123154966773776) (lf 26940786663433) (lf 26940786663433)) (node (lf 990906280788394124) (lf 9150539918246993887276) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 15906726091) (lf 81372987424776) (lf 15906726091) (lf 15906726091))) (node (node (lf 2885787659) (lf 3187075) (lf 127556503011396) (lf 2885787659)) (node (lf 11216124835161333628944) (lf 1116987273641295900) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 102762089264516544363790356) (lf 1080969471201902644) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13577312605488510795824) (lf 7010501415318493364236) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 97316511015049) (lf 1597480) (lf 97316511015049) (lf 97316511015049)) (node (lf 1126004373065187482) (lf 819741997224230942) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 1810635) (lf 9298276011418640646208) (lf 1810635) (lf 1810635)) (node (lf 17114783927) (lf 91269397528596) (lf 17114783927) (lf 17114783927))) (node (node (lf 2080612379) (lf 954873085252239432) (lf 2080612379) (lf 2080612379)) (node (lf 15503794375) (lf 9372080983420424912926) (lf 15503794375) (lf 15503794375)) (node (lf 8929278100447367282850) (lf 116012436684880) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293443) (lf 16375873652) (lf 3293443) (lf 3293443)))) (node (node (node (lf 872488965) (lf 3539279) (lf 134151828045866) (lf 872488965)) (node (lf 59926672416811) (lf 9150404794865009737744) (lf 59926672416811) (lf 59926672416811)) (node (lf 131405532717199) (lf 113261912113206) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175177963) (lf 8781388844198808289288) (lf 16175177963) (lf 16175177963))) (node (node (lf 9887580933094851559428) (lf 107214597963811) (lf 134156257230956) (lf 9887580933094851559428)) (node (lf 12282388627) (lf 123151745187868) (lf 12282388627) (lf 12282388627)) (node (lf 974919) (lf 1144037459110920244) (lf 974919) (lf 974919)) (node (lf 1085498367919390896) (lf 96766418878476) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 7674566190327676371080) (lf 12885450816) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12953575583) (lf 131951999451166) (lf 12953575583) (lf 12953575583)) (node (lf 6510321693) (lf 9298239993616737894484) (lf 6510321693) (lf 6510321693)) (node (lf 1121531563521933528) (lf 134150351650836) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 86441664369572064459407374) (lf 1135039060579942512) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 99135754527523827993837576) (lf 123151745187880) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16443613413) (lf 1062965521542905892) (lf 16443613413) (lf 16443613413)) (node (lf 3408145) (lf 6567833613938326896676) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11074183301) (lf 3514795) (lf 8707908134668730171440) (lf 11074183301)) (node (lf 103915460059277) (lf 9372026932528314974224) (lf 103915460059277) (lf 103915460059277)) (node (lf 62127843385361) (lf 131954818023496) (lf 62127843385361) (lf 62127843385361)) (node (lf 69826438324303) (lf 882808890184990728) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 87420906365067) (lf 2684641308) (lf 87420906365067) (lf 87420906365067)) (node (lf 11437512784544503578646) (lf 1008911876090232860) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1630359) (lf 9298086854736732602422) (lf 1630359) (lf 1630359)) (node (lf 68727597867061) (lf 1044923084010487822) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 29139004465157) (lf 107214597963828) (lf 29139004465157) (lf 29139004465157)) (node (lf 12953575613) (lf 8264961087021922041886) (lf 12953575613) (lf 12953575613)) (node (lf 2089183) (lf 1044957718224109576) (lf 2089183) (lf 2089183)) (node (lf 2072701) (lf 1044926383753330726) (lf 2072701) (lf 2072701))) (node (node (lf 303139) (lf 1134986279256293392) (lf 303139) (lf 303139)) (node (lf 128107132035209) (lf 1144019866924613672) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577847527) (lf 14161412144) (lf 16577847527) (lf 16577847527)) (node (lf 3178789) (lf 12617809956) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13356032135) (lf 3162479) (lf 1044942878306795588) (lf 13356032135)) (node (lf 8707709976289488437388) (lf 1144001175226662940) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16175079633) (lf 138553498501216) (lf 16175079633) (lf 16175079633)) (node (lf 1080995317913796814) (lf 81373255860236) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 44531361898509) (lf 139651063988252) (lf 44531361898509) (lf 44531361898509)) (node (lf 12819341483) (lf 1144027563506122780) (lf 12819341483) (lf 12819341483)) (node (lf 1843417) (lf 8855365002464456196160) (lf 1843417) (lf 1843417)) (node (lf 1135043461982748884) (lf 127552879132686) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 12282224791) (lf 1135014320695902262) (lf 12282224791) (lf 12282224791)) (node (lf 97926681115941660810297348) (lf 9371846796239801221150) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 876647) (lf 122606285127700) (lf 876647) (lf 876647)) (node (lf 9335178535360133824700) (lf 11812470832) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1026915284114751620) (lf 1008885487810969616) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15906513099) (lf 105564659515436) (lf 15906513099) (lf 15906513099)) (node (lf 136905372803301) (lf 15973736558) (lf 136905372803301) (lf 136905372803301)) (node (lf 3178801) (lf 8560081975002093977638) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1597573) (lf 3178821) (lf 882808892466692138) (lf 1597573)) (node (lf 57727649128485) (lf 139647641436176) (lf 57727649128485) (lf 57727649128485)) (node (lf 1062970472298741900) (lf 12214255668) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 16040943787) (lf 792721504474628104) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476770955) (lf 3416479) (lf 8707908152260916215888) (lf 11476770955)) (node (lf 132503030833297) (lf 13422362652) (lf 132503030833297) (lf 132503030833297)) (node (lf 134705007206549) (lf 954873077803057204) (lf 134705007206549) (lf 134705007206549)) (node (lf 132507192107217) (lf 6494001588452941152268) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 114910844559503) (lf 138549404860456) (lf 114910844559503) (lf 114910844559503)) (node (lf 12953559213) (lf 1080950779504033822) (lf 12953559213) (lf 12953559213)) (node (lf 2056415) (lf 9371873840927309676616) (lf 2056415) (lf 2056415)) (node (lf 13872496543863466164312) (lf 8707655917696434176020) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1269907) (lf 1144024269602144328) (lf 1269907) (lf 1269907)) (node (lf 15503777927) (lf 12885426216) (lf 15503777927) (lf 15503777927)) (node (lf 7047258181) (lf 129756533358700) (lf 7047258181) (lf 7047258181)) (node (lf 3227913) (lf 7010510435711887654948) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2483134469) (lf 3424597) (lf 936852088397889584) (lf 2483134469)) (node (lf 26941055082509) (lf 7600923328666862616592) (lf 26941055082509) (lf 26941055082509)) (node (lf 8781650092566125297806) (lf 136351656640566) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104396091621) (lf 846767998537875464) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 95117487743115) (lf 878288798419763216) (lf 95117487743115) (lf 95117487743115)) (node (lf 1089971177395601554) (lf 139646432870428) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1777875) (lf 1135043453861691444) (lf 1777875) (lf 1777875)) (node (lf 16577896691) (lf 1044938477039058956) (lf 16577896691) (lf 16577896691))) (node (node (lf 7674638256168252833928) (lf 14228676692) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12819292319) (lf 819741997224329246) (lf 12819292319) (lf 12819292319)) (node (lf 15101305045) (lf 9372026976508780085344) (lf 15101305045) (lf 15101305045)) (node (lf 8389615723) (lf 801730904363253796) (lf 8389615723) (lf 8389615723))) (node (node (lf 8191210140627843104918) (lf 711647907975233552) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 128106595147973) (lf 900819985864507432) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443547813) (lf 11006631972) (lf 16443547813) (lf 16443547813)) (node (lf 3375389) (lf 8707655926492527198244) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1105927) (lf 3309923) (lf 129754184122416) (lf 1105927)) (node (lf 130304007577765) (lf 86864103194652) (lf 130304007577765) (lf 130304007577765)) (node (lf 15101206735) (lf 123159127523406) (lf 15101206735) (lf 15101206735)) (node (lf 13503521126143666995278) (lf 8560145008904202862600) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 113810124972175) (lf 100066497314844) (lf 113810124972175) (lf 113810124972175)) (node (lf 16577388723) (lf 1144019866924613660) (lf 16577388723) (lf 16577388723)) (node (lf 6510288981) (lf 9298167919530025418806) (lf 6510288981) (lf 6510288981)) (node (lf 139104933028083) (lf 90169483231246) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 116558232961156) (lf 123151745187875) (lf 116558232961156) (lf 116558232961156)) (node (lf 12953559217) (lf 7600923336363444011038) (lf 12953559217) (lf 12953559217)) (node (lf 12986944728738600517712) (lf 1004392886252634124) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1711436586065690716) (lf 103365502828586) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 1351843) (lf 711647909451644944) (lf 1351843) (lf 1351843)) (node (lf 8560226109437932765320) (lf 1080987063388209192) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15503777959) (lf 122608701374532) (lf 15503777959) (lf 15503777959)) (node (lf 3326245) (lf 107763145932836) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9740061023700435124228) (lf 3375473) (lf 1062977068025610344) (lf 9740061023700435124228)) (node (lf 62125695672361) (lf 105557411561500) (lf 62125695672361) (lf 62125695672361)) (node (lf 123709085524113) (lf 139654083887216) (lf 123709085524113) (lf 123709085524113)) (node (lf 1974385) (lf 792721504743063564) (lf 1974385) (lf 1974385))) (node (node (lf 26939175837705) (lf 819744752982736926) (lf 26939175837705) (lf 26939175837705)) (node (lf 12685041819) (lf 1135023662652096540) (lf 12685041819) (lf 12685041819)) (node (lf 761931) (lf 8265096213702441074752) (lf 761931) (lf 761931)) (node (lf 8121147447) (lf 765699907515662356) (lf 8121147447) (lf 8121147447))) (node (node (lf 1319063) (lf 927847087293972544) (lf 1319063) (lf 1319063)) (node (lf 13490495621) (lf 8265096195010743402526) (lf 13490495621) (lf 13490495621)) (node (lf 1990885) (lf 14161182740) (lf 1990885) (lf 1990885)) (node (lf 14093884496544902398014) (lf 127555966599272) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10847144912192706764834) (lf 774698304234946576) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 15906463885) (lf 123156845821996) (lf 15906463885) (lf 15906463885)) (node (lf 1117024664621465828) (lf 6051162634893771505672) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3326257) (lf 1044938478783889446) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 1597575) (lf 3342661) (lf 12617859114) (lf 1597575)) (node (lf 10994736873683535806474) (lf 1008885487811067920) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 100948774286038799349235726) (lf 14227767348) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68727060930667) (lf 10738532360) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 13624270987) (lf 3539325) (lf 129756331606096) (lf 13624270987)) (node (lf 131953275011216) (lf 16107044892) (lf 131953275011216) (lf 131953275011216)) (node (lf 9003002018649834406036) (lf 1008919572671742004) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507191877809) (lf 846770197829599244) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 97317584773261) (lf 1335348) (lf 97317584773261) (lf 97317584773261)) (node (lf 138551351550124) (lf 94568603549726) (lf 138551351550124) (lf 138551351550124)) (node (lf 1728667) (lf 9372026963314640552008) (lf 1728667) (lf 1728667)) (node (lf 1693419988264484952) (lf 1098981673104474132) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1279072873654468628) (lf 1080980471888609364) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 57729796874309) (lf 16107044904) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315693605) (lf 1004393987374891044) (lf 7315693605) (lf 7315693605)) (node (lf 3195149) (lf 91270471270436) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630814725) (lf 3424599) (lf 12617908272) (lf 4630814725)) (node (lf 11068532859376786243596) (lf 9298023783451228373008) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 53331750412361) (lf 113262583201856) (lf 53331750412361) (lf 53331750412361)) (node (lf 16175177901) (lf 91268592222216) (lf 16175177901) (lf 16175177901))) (node (node (lf 9731940485) (lf 864770297587589136) (lf 9731940485) (lf 9731940485)) (node (lf 64324987297813) (lf 954863182198259740) (lf 64324987297813) (lf 64324987297813)) (node (lf 1777815) (lf 7600923349557583544374) (lf 1777815) (lf 1777815)) (node (lf 16846315699) (lf 8707718963693170966540) (lf 16846315699) (lf 16846315699))) (node (node (lf 10403094675) (lf 16643981347) (lf 10403094675) (lf 10403094675)) (node (lf 1144019871287656606) (lf 1008893184392462366) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 16980353237) (lf 9372063014101892137072) (lf 16980353237) (lf 16980353237)) (node (lf 16980599027) (lf 1044925284241702948) (lf 16980599027) (lf 16980599027))) (node (node (lf 10805829777) (lf 79168327090192) (lf 10805829777) (lf 10805829777)) (node (lf 128106595147913) (lf 1144014369366392872) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047274535) (lf 14161330214) (lf 7047274535) (lf 7047274535)) (node (lf 3490077) (lf 8707664933691781955620) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2617434119) (lf 3228009) (lf 12617924658) (lf 2617434119)) (node (lf 103915460010125) (lf 864777994168942620) (lf 103915460010125) (lf 103915460010125)) (node (lf 132505178595529) (lf 139651802185806) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192090831) (lf 8781695088973470040072) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 7600770206283894702214) (lf 109964249595932) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16577388711) (lf 1080973869248479260) (lf 16577388711) (lf 16577388711)) (node (lf 8120967257) (lf 7822320312737077985344) (lf 8120967257) (lf 8120967257)) (node (lf 139104933028053) (lf 846773496498749454) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 3691241495) (lf 138551552344116) (lf 3691241495) (lf 3691241495)) (node (lf 869299194305052832) (lf 9150449838557864919070) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 123709622460577) (lf 1062972117002059788) (lf 123709622460577) (lf 123709622460577)) (node (lf 139105067180221) (lf 1098971778305130538) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 29140078370853) (lf 7600770206279531741200) (lf 29140078370853) (lf 29140078370853)) (node (lf 1663051) (lf 1117024657037197352) (lf 1663051) (lf 1663051)) (node (lf 66528037642281) (lf 1540179) (lf 66528037642281) (lf 66528037642281)) (node (lf 3309863) (lf 8781695104366632828964) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9740205152083120300036) (lf 3252619) (lf 15973449838) (lf 9740205152083120300036)) (node (lf 35737416572945) (lf 123151745089564) (lf 35737416572945) (lf 35737416572945)) (node (lf 696403) (lf 864791188308672564) (lf 696403) (lf 696403)) (node (lf 62129856913489) (lf 1044923083876270092) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10035389090457605750796) (lf 954852741804097566) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 12819259563) (lf 1144037459110920220) (lf 12819259563) (lf 12819259563)) (node (lf 1007699) (lf 9371900858127027437632) (lf 1007699) (lf 1007699)) (node (lf 8523800631) (lf 6272631656766815633428) (lf 8523800631) (lf 8523800631))) (node (node (lf 1220745) (lf 1008911880586788928) (lf 1220745) (lf 1220745)) (node (lf 14295801989) (lf 8855446048566051340318) (lf 14295801989) (lf 14295801989)) (node (lf 1990887) (lf 116009618112550) (lf 1990887) (lf 1990887)) (node (lf 1148555360443678942) (lf 12751994942) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 100066766635142) (lf 8264916043329066860560) (lf 100066766635142) (lf 100066766635142)) (node (lf 15906611409) (lf 139649520484396) (lf 15906611409) (lf 15906611409)) (node (lf 1117024664621449416) (lf 846753704886501384) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3424565) (lf 107763280150566) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 90117) (lf 3350935) (lf 6567833617236861780010) (lf 90117)) (node (lf 26940786663461) (lf 100065222246416) (lf 26940786663461) (lf 26940786663461)) (node (lf 15906414733) (lf 9150485875051465343020) (lf 15906414733) (lf 15906414733)) (node (lf 7449960491) (lf 846754804398145544) (lf 7449960491) (lf 7449960491))) (node (node (lf 900799099506311300) (lf 3473785) (lf 129755123646526) (lf 900799099506311300)) (node (lf 11216124835161333661736) (lf 11543085084) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1744981) (lf 927847081589604404) (lf 1744981) (lf 1744981)) (node (lf 62129722499121) (lf 6272631652368769122316) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 97316511015053) (lf 1144003926154002462) (lf 97316511015053) (lf 97316511015053)) (node (lf 16845791403) (lf 1144052852273938460) (lf 16845791403) (lf 16845791403)) (node (lf 104576584825608356753915930) (lf 9150666030031676768320) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17114783987) (lf 8707601874500905631764) (lf 17114783987) (lf 17114783987))) (node (node (lf 1777801) (lf 1135014321366990912) (lf 1777801) (lf 1777801)) (node (lf 4899528711) (lf 9298239963929923944478) (lf 4899528711) (lf 4899528711)) (node (lf 1925283) (lf 122607493185586) (lf 1925283) (lf 1925283)) (node (lf 3195139) (lf 15570567272) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597587) (lf 3359055) (lf 127554758180906) (lf 1597587)) (node (lf 1417261) (lf 7084369458605781860368) (lf 1417261) (lf 1417261)) (node (lf 114912858267791) (lf 17046683700) (lf 114912858267791) (lf 114912858267791)) (node (lf 13429788191944845590572) (lf 7010501413119470108680) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 15944059559947) (lf 3473791) (lf 130857453863016) (lf 15944059559947)) (node (lf 11289650596080848748562) (lf 105557411659804) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 729111) (lf 1144030862041055284) (lf 729111) (lf 729111)) (node (lf 1085498367919587536) (lf 846773496364531724) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 114910844559497) (lf 13087719478) (lf 114910844559497) (lf 114910844559497)) (node (lf 69823216672799) (lf 109961766567966) (lf 69823216672799) (lf 69823216672799)) (node (lf 1810525) (lf 9298167936022699835476) (lf 1810525) (lf 1810525)) (node (lf 16712114409) (lf 127553281785876) (lf 16712114409) (lf 16712114409))) (node (node (lf 10551960982613777399830) (lf 1135030262339436640) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 99135754527527676485877828) (lf 105557411659816) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443580645) (lf 122608164306980) (lf 16443580645) (lf 16443580645)) (node (lf 3293455) (lf 8560054952304818077732) (lf 3293455) (lf 3293455)))) (node (node (node (lf 10000375941) (lf 3440993) (lf 8707800048277673082928) (lf 10000375941)) (node (lf 103915460059301) (lf 9371873810140984098832) (lf 103915460059301) (lf 103915460059301)) (node (lf 62127843434513) (lf 138551351017536) (lf 62127843434513) (lf 62127843434513)) (node (lf 9298240007368016167084) (lf 96766150443016) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 43432789811215) (lf 1080971122617221136) (lf 43432789811215) (lf 43432789811215)) (node (lf 34638307680295) (lf 900825483422728220) (lf 34638307680295) (lf 34638307680295)) (node (lf 2023647) (lf 9371810780636921724982) (lf 2023647) (lf 2023647)) (node (lf 68727329415253) (lf 134149814779916) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1220629) (lf 16913031292) (lf 1220629) (lf 1220629)) (node (lf 175926223028272) (lf 7084369466302363254814) (lf 175926223028272) (lf 175926223028272)) (node (lf 778271) (lf 1004392885984198664) (lf 778271) (lf 778271)) (node (lf 2089211) (lf 792724804620124198) (lf 2089211) (lf 2089211))) (node (node (lf 15100813457) (lf 1008885487810871312) (lf 15100813457) (lf 15100813457)) (node (lf 119310502109321) (lf 1080969471201902632) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577798375) (lf 116011094638640) (lf 16577798375) (lf 16577798375)) (node (lf 3473695) (lf 1044938478649671716) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11208351879) (lf 3244397) (lf 134152364916786) (lf 11208351879)) (node (lf 8707655931444491223180) (lf 1080950779503951900) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15101206729) (lf 139652204838996) (lf 15101206729) (lf 15101206729)) (node (lf 140203773452495) (lf 720654015100207116) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1187857) (lf 131948912074780) (lf 1187857) (lf 1187857)) (node (lf 2040001) (lf 1008919572671741980) (lf 2040001) (lf 2040001)) (node (lf 1777877) (lf 9371846814931498893376) (lf 1777877) (lf 1777877)) (node (lf 1135043461982863572) (lf 107761669537806) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 10671546515) (lf 1008906383028650038) (lf 10671546515) (lf 10671546515)) (node (lf 1663171) (lf 8855337962174994251806) (lf 1663171) (lf 1663171)) (node (lf 1013431976446263456) (lf 14161133582) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 1139548161054703804) (lf 1044931881311469616) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 125905692565637) (lf 9371657637358869921808) (lf 125905692565637) (lf 125905692565637)) (node (lf 15772278987) (lf 1144052852273938472) (lf 15772278987) (lf 15772278987)) (node (lf 136905372803303) (lf 15570985064) (lf 136905372803303) (lf 136905372803303)) (node (lf 3309867) (lf 846770199574429734) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1138821) (lf 3506497) (lf 96768432144426) (lf 1138821)) (node (lf 57727649128487) (lf 131951059927056) (lf 57727649128487) (lf 57727649128487)) (node (lf 1062963874826322060) (lf 9371900847131911159852) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 15906726059) (lf 738678308946083848) (lf 15906726059) (lf 15906726059))) (node (node (lf 2885804043) (lf 3219847) (lf 129755526299716) (lf 2885804043)) (node (lf 91882494649641645356941328) (lf 426012) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 102762974726248130400632852) (lf 1116998268757737524) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13577312605488242360368) (lf 8560027917512914272268) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 114908697059465) (lf 131952334995496) (lf 114908697059465) (lf 114908697059465)) (node (lf 1126004373065121946) (lf 864777994169024542) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 2056413) (lf 9372062987713613070400) (lf 2056413) (lf 2056413)) (node (lf 16577781943) (lf 6494019607249497178132) (lf 16577781943) (lf 16577781943))) (node (node (lf 10671579283) (lf 1080973874818842696) (lf 10671579283) (lf 10671579283)) (node (lf 13490512007) (lf 11543085096) (lf 13490512007) (lf 13490512007)) (node (lf 1876069) (lf 122609506451536) (lf 1876069) (lf 1876069)) (node (lf 3350935) (lf 6272640672762163413028) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483101701) (lf 3244369) (lf 8707664940288851722288) (lf 2483101701)) (node (lf 24741897609229) (lf 9297978747454954586128) (lf 24741897609229) (lf 24741897609229)) (node (lf 131405532684431) (lf 116560447045686) (lf 131405532684431) (lf 131405532684431)) (node (lf 16980484331) (lf 90169080578056) (lf 16980484331) (lf 16980484331))) (node (node (lf 9887652990688889487364) (lf 139651063988259) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16308953267) (lf 131948911951900) (lf 16308953267) (lf 16308953267)) (node (lf 581655) (lf 1117024657037197364) (lf 581655) (lf 581655)) (node (lf 1085498367650955440) (lf 97865930522636) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 7674638247921714299016) (lf 13087801408) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 17114341567) (lf 136350046027806) (lf 17114341567) (lf 17114341567)) (node (lf 8389369941) (lf 9298276022413756923988) (lf 8389369941) (lf 8389369941)) (node (lf 2056315) (lf 747687708834709540) (lf 2056315) (lf 2056315))) (node (node (lf 88521357615247) (lf 1144046257687216240) (lf 88521357615247) (lf 88521357615247)) (node (lf 99135754527527676485877768) (lf 131948911951912) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906676933) (lf 1062972118612672548) (lf 15906676933) (lf 15906676933)) (node (lf 3457297) (lf 846773497975144484) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13221666949) (lf 3539297) (lf 8781695110963702595632) (lf 13221666949)) (node (lf 130303739125901) (lf 9298275985030361579536) (lf 130303739125901) (lf 130303739125901)) (node (lf 62128917192721) (lf 138551887888456) (lf 62128917192721) (lf 62128917192721)) (node (lf 69826438291535) (lf 936852085713534984) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 113809185431691) (lf 1335324) (lf 113809185431691) (lf 113809185431691)) (node (lf 12819292339) (lf 1080969471201902620) (lf 12819292339) (lf 12819292339)) (node (lf 2023575) (lf 9371873831031705026614) (lf 2023575) (lf 2023575)) (node (lf 66528306044981) (lf 1071944681774759950) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 46732801187861) (lf 107215269134388) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953575601) (lf 9297978755151535980574) (lf 12953575601) (lf 12953575601)) (node (lf 1826975) (lf 14161084424) (lf 1826975) (lf 1826975)) (node (lf 14020088513050675347548) (lf 11141382182) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 319523) (lf 1143993478645252112) (lf 319523) (lf 319523)) (node (lf 128107668906121) (lf 1135017065582231592) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040911047) (lf 14966718512) (lf 16040911047) (lf 16040911047)) (node (lf 3195173) (lf 8560145024297365651492) (lf 3195173) (lf 3195173)))) (node (node (node (lf 7305658333200028598407) (lf 3211631) (lf 13154877508) (lf 7305658333200028598407)) (node (lf 1450033) (lf 327708) (lf 1450033) (lf 1450033)) (node (lf 15101206673) (lf 139653010145376) (lf 15101206673) (lf 15101206673)) (node (lf 1144046262788374734) (lf 738678309214519308) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 26939175854089) (lf 10940039198) (lf 26939175854089) (lf 26939175854089)) (node (lf 12819341467) (lf 1008922871206674460) (lf 12819341467) (lf 12819341467)) (node (lf 16711885001) (lf 9150512907644345892928) (lf 16711885001) (lf 16711885001)) (node (lf 2023543) (lf 129751902421006) (lf 2023543) (lf 2023543))) (node (node (lf 12282159239) (lf 900825489529700416) (lf 12282159239) (lf 12282159239)) (node (lf 11953940565910645915652) (lf 8265069173412979130398) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 106994141370981130044981282) (lf 950349691261059092) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1139544861982818492) (lf 1098976176351641650) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 125355399856260) (lf 1080943082922639376) (lf 125355399856260) (lf 125355399856260)) (node (lf 14027415693) (lf 109962706092076) (lf 14027415693) (lf 14027415693)) (node (lf 132506789388489) (lf 16376291444) (lf 132506789388489) (lf 132506789388489)) (node (lf 3211569) (lf 96768163708966) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1138823) (lf 3195205) (lf 936852087995236394) (lf 1138823)) (node (lf 57727112224777) (lf 819734300642934800) (lf 57727112224777) (lf 57727112224777)) (node (lf 1695823) (lf 12885426228) (lf 1695823) (lf 1695823)) (node (lf 15772246187) (lf 103364831543304) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624254603) (lf 3441021) (lf 8781695128555888640080) (lf 13624254603)) (node (lf 132504104607889) (lf 13825064988) (lf 132504104607889) (lf 132504104607889)) (node (lf 134704470204565) (lf 1080973869248479284) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192107185) (lf 8560036924712169029644) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 88520417976457) (lf 11544059948) (lf 88520417976457) (lf 88520417976457)) (node (lf 16980123837) (lf 1116979577059868702) (lf 16980123837) (lf 16980123837)) (node (lf 1826971) (lf 9150539933640156676168) (lf 1826971) (lf 1826971)) (node (lf 1693419988264583272) (lf 96766955749396) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1269899) (lf 1008922871206674467) (lf 1269899) (lf 1269899)) (node (lf 8486430125394151096454) (lf 13825065000) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047258149) (lf 134154579869812) (lf 7047258149) (lf 7047258149)) (node (lf 3293449) (lf 8560036937906308562980) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630618117) (lf 3490133) (lf 1044938479454978096) (lf 4630618117)) (node (lf 59926672416805) (lf 8265006115321614434320) (lf 59926672416805) (lf 59926672416805)) (node (lf 8781650092566125265038) (lf 138550679928886) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175177957) (lf 7010510420318724866056) (lf 16175177957) (lf 16175177957))) (node (node (lf 9731940491) (lf 13087408144) (lf 9731940491) (lf 9731940491)) (node (lf 29140480991253) (lf 864791188308672540) (lf 29140480991253) (lf 29140480991253)) (node (lf 1827033) (lf 1144050653250650164) (lf 1827033) (lf 1827033)) (node (lf 16846332147) (lf 1062952875548573708) (lf 16846332147) (lf 16846332147))) (node (node (lf 1204243) (lf 15033720928) (lf 1204243) (lf 1204243)) (node (lf 17114325175) (lf 864777994169122846) (lf 17114325175) (lf 17114325175)) (node (lf 1843421) (lf 9298276029010826690656) (lf 1843421) (lf 1843421)) (node (lf 8523833459) (lf 103365100175396) (lf 8523833459) (lf 8523833459))) (node (node (lf 8191210140627843104910) (lf 79167521783824) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 110514274869385) (lf 1008906378532012072) (lf 110514274869385) (lf 110514274869385)) (node (lf 15369543845) (lf 14966620196) (lf 15369543845) (lf 15369543845)) (node (lf 3391773) (lf 9002803831672416895012) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1006706695) (lf 3342691) (lf 130853695766576) (lf 1006706695)) (node (lf 103915728511117) (lf 10603446300) (lf 103915728511117) (lf 103915728511117)) (node (lf 16174948559) (lf 131955220676686) (lf 16174948559) (lf 16174948559)) (node (lf 13503584177088541573198) (lf 104462731952136) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 113810124955787) (lf 107214597963804) (lf 113810124955787) (lf 113810124955787)) (node (lf 12819292327) (lf 927851479636181020) (lf 12819292327) (lf 12819292327)) (node (lf 5973385289) (lf 9371954895824997842998) (lf 5973385289) (lf 5973385289)) (node (lf 136905641320661) (lf 91268994875406) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1237015) (lf 123156241842228) (lf 1237015) (lf 1237015)) (node (lf 12953559201) (lf 7822284265248361283614) (lf 12953559201) (lf 12953559201)) (node (lf 1585320401457348696) (lf 1004396184787566604) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1711436585663037532) (lf 882798996190953514) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 1368227) (lf 6715326490739862650896) (lf 1368227) (lf 1368227)) (node (lf 8560262138234951729288) (lf 1117015860944044072) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9076870068535266164902) (lf 129756533588076) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162407) (lf 8560226089090658467876) (lf 3162407) (lf 3162407)))) (node (node (node (lf 79791760605864921497911300) (lf 3457393) (lf 15570796648) (lf 79791760605864921497911300)) (node (lf 35737416605713) (lf 109955994943516) (lf 35737416605713) (lf 35737416605713)) (node (lf 132505178546321) (lf 138555109113976) (lf 132505178546321) (lf 132505178546321)) (node (lf 62129856946281) (lf 801728703997820940) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 44531361882121) (lf 878301993499017246) (lf 44531361882121) (lf 44531361882121)) (node (lf 16845873331) (lf 1144030862041055260) (lf 16845873331) (lf 16845873331)) (node (lf 1007709) (lf 8855392024062220468288) (lf 1007709) (lf 1007709)) (node (lf 8523800691) (lf 1098966279941685268) (lf 8523800691) (lf 8523800691))) (node (node (lf 1237129) (lf 927847081589628992) (lf 1237129) (lf 1237129)) (node (lf 125908377215173) (lf 9150539910550412492830) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876163) (lf 14966489108) (lf 1876163) (lf 1876163)) (node (lf 14093884496544365527102) (lf 129754989854828) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10847144904496058220550) (lf 6715389541134645952528) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14832771269) (lf 131952938975276) (lf 14832771269) (lf 14832771269)) (node (lf 1080992019110461640) (lf 6124949611188743929864) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3162419) (lf 12617826342) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1204363) (lf 3375433) (lf 8707718980185845383210) (lf 1204363)) (node (lf 10994736873683535806474) (lf 1080943082922737680) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 100949364644900102929465358) (lf 15033172020) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727060930661) (lf 6125057697579801018376) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 11476885643) (lf 3359103) (lf 130855843250256) (lf 11476885643)) (node (lf 1080969475564863632) (lf 16643981340) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 9002984002601856041108) (lf 1080977167783411764) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507057856721) (lf 7010528436916257636364) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 114909770817677) (lf 1597492) (lf 114909770817677) (lf 114909770817677)) (node (lf 1564735) (lf 8264916051025648255006) (lf 1564735) (lf 1564735)) (node (lf 2056395) (lf 9372081006510169096264) (lf 2056395) (lf 2056395)) (node (lf 1693419988130267224) (lf 12617678868) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1279072873654468620) (lf 1135023667417153620) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 44535120437257) (lf 16643981352) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852564549) (lf 1004396186398179364) (lf 7852564549) (lf 7852564549)) (node (lf 3244301) (lf 6494019616045590200356) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9463472261) (lf 3391835) (lf 8707718983484380266544) (lf 9463472261)) (node (lf 97318390292645) (lf 9371810759746200797200) (lf 97318390292645) (lf 97318390292645)) (node (lf 62127843434569) (lf 116561118134336) (lf 62127843434569) (lf 62127843434569)) (node (lf 16980484325) (lf 846770197561163784) (lf 16980484325) (lf 16980484325))) (node (node (lf 11611021453) (lf 864780748316999696) (lf 11611021453) (lf 11611021453)) (node (lf 1387137825643986964) (lf 1008906378532012060) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1728711) (lf 7822284278442500816950) (lf 1728711) (lf 1728711)) (node (lf 9224480056519836713138) (lf 104463000387596) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013707411) (lf 16644333688) (lf 12013707411) (lf 12013707411)) (node (lf 1581121) (lf 1080950779504132126) (lf 1581121) (lf 1581121)) (node (lf 2072797) (lf 9372081028500401651824) (lf 2072797) (lf 2072797)) (node (lf 16980599019) (lf 1062939682751217700) (lf 16980599019) (lf 16980599019))) (node (node (lf 12953329823) (lf 819734300642738192) (lf 12953329823) (lf 12953329823)) (node (lf 119311039013061) (lf 900825483422728232) (lf 119311039013061) (lf 119311039013061)) (node (lf 7449927719) (lf 14966636582) (lf 7449927719) (lf 7449927719)) (node (lf 3522845) (lf 97867541135396) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4765048839) (lf 3309929) (lf 104465550524466) (lf 4765048839)) (node (lf 130304812884133) (lf 900806791724777500) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912858284177) (lf 123159530176596) (lf 114912858284177) (lf 114912858284177)) (node (lf 140203907735783) (lf 127552476479496) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 927820697673220230) (lf 116559171977244) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 9076653868811560468630) (lf 1117002666804314140) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120901705) (lf 8265042170506912530496) (lf 8120901705) (lf 8120901705)) (node (lf 136905641205973) (lf 96766553096206) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1237139) (lf 139651063988276) (lf 1237139) (lf 1237139)) (node (lf 1597507) (lf 9298023791147809767454) (lf 1597507) (lf 1597507)) (node (lf 1013431976714764496) (lf 14161117196) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 139104664527037) (lf 11409817642) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 88253503491431971867082756) (lf 8264852992934283558928) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7181295691) (lf 1135039055815114792) (lf 7181295691) (lf 7181295691)) (node (lf 62129453998121) (lf 1728700) (lf 62129453998121) (lf 62129453998121)) (node (lf 3326247) (lf 127554355527716) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9731907719) (lf 3375481) (lf 16376103028) (lf 9731907719)) (node (lf 62126769446953) (lf 131948911853596) (lf 62126769446953) (lf 62126769446953)) (node (lf 1745107) (lf 1008906378532012084) (lf 1745107) (lf 1745107)) (node (lf 62129856913457) (lf 1062937482385784844) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10035389090457605750792) (lf 1008895937332641822) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 12819259547) (lf 1117024657037197340) (lf 12819259547) (lf 12819259547)) (node (lf 679963) (lf 8855446067257749012544) (lf 679963) (lf 679963)) (node (lf 16712130803) (lf 6493992585651732906004) (lf 16712130803) (lf 16712130803))) (node (node (lf 1777813) (lf 1008913531800387648) (lf 1777813) (lf 1777813)) (node (lf 8412670170696942895236) (lf 9150593953745941037086) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892547) (lf 122606687879206) (lf 1892547) (lf 1892547)) (node (lf 1148555360443547838) (lf 13154648132) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 126456052375714) (lf 8855211853688846254096) (lf 126456052375714) (lf 126456052375714)) (node (lf 14832771213) (lf 1144008871808237612) (lf 14832771213) (lf 14832771213)) (node (lf 1925227) (lf 8559919828922833928200) (lf 1925227) (lf 1925227)) (node (lf 3506485) (lf 8781695105466144456742) (lf 3506485) (lf 3506485)))))) (node (node (node (node (node (lf 90119) (lf 3375425) (lf 846773498377797674) (lf 90119)) (node (lf 22542605918217) (lf 105562780467216) (lf 22542605918217) (lf 22542605918217)) (node (lf 15906611341) (lf 9150512896649229615148) (lf 15906611341) (lf 15906611341)) (node (lf 16040960235) (lf 78074452492296) (lf 16040960235) (lf 16040960235))) (node (node (lf 1138699) (lf 3506553) (lf 130854635290686) (lf 1138699)) (node (lf 11216124826914660876304) (lf 900814488306286620) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 64327135043605) (lf 954868679756480564) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129454063665) (lf 6493992581253686394892) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 114908697059469) (lf 1144021518340046878) (lf 114908697059469) (lf 114908697059469)) (node (lf 855787295240175770) (lf 10603528222) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1827037) (lf 9298239982621621616704) (lf 1827037) (lf 1827037)) (node (lf 16577880247) (lf 90169885884436) (lf 16577880247) (lf 16577880247))) (node (node (lf 972865490509791368) (lf 1144019869408149568) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 6912860231) (lf 9372026940224896368670) (lf 6912860231) (lf 6912860231)) (node (lf 1990851) (lf 14161510560) (lf 1990851) (lf 1990851)) (node (lf 3227907) (lf 15839002732) (lf 3227907) (lf 3227907)))) (node (node (node (lf 7158066364012550996100) (lf 3440975) (lf 129753781469226) (lf 7158066364012550996100)) (node (lf 26941055131685) (lf 7379517363785671557136) (lf 26941055131685) (lf 26941055131685)) (node (lf 131405666967695) (lf 105565330604086) (lf 131405666967695) (lf 131405666967695)) (node (lf 13429788193594314358828) (lf 8560027915313891016712) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 24740957921293) (lf 3506559) (lf 134155988795496) (lf 24740957921293)) (node (lf 92487031301390908245950482) (lf 113254932578332) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 974931) (lf 1080987063388209204) (lf 974931) (lf 974931)) (node (lf 1085498367919587504) (lf 8560081960708442816524) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 114910844690577) (lf 12885426211) (lf 114910844690577) (lf 114910844690577)) (node (lf 1432213954964668446) (lf 116558836432926) (lf 1432213954964668446) (lf 1432213954964668446)) (node (lf 6510321749) (lf 9371954912317672259668) (lf 6510321749) (lf 6510321749)) (node (lf 16712114393) (lf 129752305074196) (lf 16712114393) (lf 16712114393))) (node (node (lf 10551960982613777399822) (lf 1135030264486920288) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 99135164195684672269221896) (lf 109955995041832) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638241477) (lf 1044951123033391140) (lf 15638241477) (lf 15638241477)) (node (lf 3326223) (lf 8707628904894762926116) (lf 3326223) (lf 3326223)))) (node (node (node (lf 11074117765) (lf 3473761) (lf 8781587024572645507120) (lf 11074117765)) (node (lf 95119232770189) (lf 9371954874934276915216) (lf 95119232770189) (lf 95119232770189)) (node (lf 62128917192777) (lf 139650862661696) (lf 62128917192777) (lf 62128917192777)) (node (lf 1957999) (lf 8560090965708674318344) (lf 1957999) (lf 1957999))) (node (node (lf 43432789794823) (lf 1144003925214478352) (lf 43432789794823) (lf 43432789794823)) (node (lf 30239992635415) (lf 927847081589604380) (lf 30239992635415) (lf 30239992635415)) (node (lf 1826967) (lf 8265042165009354391606) (lf 1826967) (lf 1826967)) (node (lf 68727329415221) (lf 792721504877281294) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 29139004465171) (lf 17046986878) (lf 29139004465171) (lf 29139004465171)) (node (lf 175926223028272) (lf 7379517371482252951582) (lf 175926223028272) (lf 175926223028272)) (node (lf 1843423) (lf 1004399483054063624) (lf 1843423) (lf 1843423)) (node (lf 2056435) (lf 103365234393126) (lf 2056435) (lf 2056435))) (node (node (lf 15101075617) (lf 1080943082922541072) (lf 15101075617) (lf 15101075617)) (node (lf 128106595131529) (lf 1116998268757737512) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257863) (lf 122608164405296) (lf 15638257863) (lf 15638257863)) (node (lf 3490079) (lf 1062952877159186468) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355835527) (lf 3309933) (lf 12752224318) (lf 13355835527)) (node (lf 8707709976289488486540) (lf 1116979577059786780) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16174948553) (lf 131956428636256) (lf 16174948553) (lf 16174948553)) (node (lf 9372026984762366017742) (lf 846754804666581004) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 9346855575561) (lf 131954482479132) (lf 9346855575561) (lf 9346855575561)) (node (lf 16644571318) (lf 1080977167783411740) (lf 16644571318) (lf 16644571318)) (node (lf 15101272265) (lf 7822347334334842257472) (lf 15101272265) (lf 15101272265)) (node (lf 1117027414004498644) (lf 114358739402766) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 12282159251) (lf 1008913531129298998) (lf 12282159251) (lf 12282159251)) (node (lf 1613893) (lf 9150485867354883948574) (lf 1613893) (lf 1613893)) (node (lf 843877) (lf 14966439950) (lf 843877) (lf 843877)) (node (lf 1139548161054572732) (lf 1062946279820984368) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 94569074278532) (lf 9664004112) (lf 94569074278532) (lf 94569074278532)) (node (lf 13893197963) (lf 11543150636) (lf 13893197963) (lf 13893197963)) (node (lf 132506789404873) (lf 15571083368) (lf 132506789404873) (lf 132506789404873)) (node (lf 3326251) (lf 93469628776486) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1204357) (lf 3522881) (lf 8707664936990316838954) (lf 1204357)) (node (lf 57727112241161) (lf 136349106503696) (lf 57727112241161) (lf 57727112241161)) (node (lf 1062970472298791052) (lf 9371954890327439704108) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 16846282987) (lf 747685508200841224) (lf 16846282987) (lf 16846282987))) (node (node (lf 9597722763) (lf 3375485) (lf 130855037943876) (lf 9597722763)) (node (lf 106114751766673) (lf 12214255644) (lf 106114751766673) (lf 106114751766673)) (node (lf 102762974726246480931749908) (lf 1135012667535654964) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 13577312604388730732592) (lf 8707601870102859120652) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 97317584773263) (lf 131948912074792) (lf 97317584773263) (lf 97317584773263)) (node (lf 1126003272882405530) (lf 900806791724859422) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 1810587) (lf 9150512912042392404040) (lf 1810587) (lf 1810587)) (node (lf 9372063017957968363702) (lf 8707628896098669903892) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10671579275) (lf 1135017070347386952) (lf 10671579275) (lf 10671579275)) (node (lf 15503843527) (lf 426024) (lf 15503843527) (lf 15503843527)) (node (lf 7315726437) (lf 127557510103144) (lf 7315726437) (lf 7315726437)) (node (lf 3178761) (lf 6494001601647080685604) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630585349) (lf 3375445) (lf 97868346441776) (lf 4630585349)) (node (lf 59926403964965) (lf 9371765723749927010320) (lf 59926403964965) (lf 59926403964965)) (node (lf 8781650092566125297862) (lf 123157516910646) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104127639725) (lf 6494001586253917896712) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9887652997285959254020) (lf 107212047613968) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 133602945163411) (lf 136347495333916) (lf 133602945163411) (lf 133602945163411)) (node (lf 974871) (lf 1135039055815114804) (lf 974871) (lf 974871)) (node (lf 1085497268139327664) (lf 882808890453426188) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 7674638256168252850316) (lf 13423370312) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 140200686117047) (lf 138549069316126) (lf 140200686117047) (lf 140200686117047)) (node (lf 6241820701) (lf 9372081013107238862932) (lf 6241820701) (lf 6241820701)) (node (lf 8523849851) (lf 765702107344224292) (lf 8523849851) (lf 8523849851))) (node (node (lf 105014166282383) (lf 1144046259834699888) (lf 105014166282383) (lf 105014166282383)) (node (lf 99135754527527676485861384) (lf 136347495333928) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906676901) (lf 11006533668) (lf 15906676901) (lf 15906676901)) (node (lf 3490065) (lf 7010555471708161441828) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13221798021) (lf 3162467) (lf 127555160834096) (lf 13221798021)) (node (lf 103915728511141) (lf 9372062961325334003728) (lf 103915728511141) (lf 103915728511141)) (node (lf 12396716465226540187664) (lf 139651399532616) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 110621361578709332567834702) (lf 1044938476770623496) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 87420906365063) (lf 1597468) (lf 87420906365063) (lf 87420906365063)) (node (lf 12282388647) (lf 1116998268757737500) (lf 12282388647) (lf 12282388647)) (node (lf 9076798002143725928598) (lf 8265096208204882935862) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 66528305913909) (lf 10738581518) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14295408787) (lf 109964249595956) (lf 14295408787) (lf 14295408787)) (node (lf 12953575585) (lf 9371765731446508404766) (lf 12953575585) (lf 12953575585)) (node (lf 1843297) (lf 14966390792) (lf 1843297) (lf 1843297)) (node (lf 1711436586065756268) (lf 792727003643379754) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 352291) (lf 711647908646338576) (lf 352291) (lf 352291)) (node (lf 8560262142083443769540) (lf 1144024264971190312) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040911015) (lf 14161428530) (lf 16040911015) (lf 16040911015)) (node (lf 3227941) (lf 8707718976887310499876) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1122313) (lf 3244399) (lf 1044949475376562256) (lf 1122313)) (node (lf 35737416605737) (lf 3489988636) (lf 35737416605737) (lf 35737416605737)) (node (lf 16174948497) (lf 136355548954736) (lf 16174948497) (lf 16174948497)) (node (lf 1144046262788341966) (lf 747685508469276684) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 44531361898505) (lf 13087522846) (lf 44531361898505) (lf 44531361898505)) (node (lf 16845889725) (lf 1080980466318344220) (lf 16845889725) (lf 16845889725)) (node (lf 1777865) (lf 9298086860234290741312) (lf 1777865) (lf 1777865)) (node (lf 8523817079) (lf 130851414065166) (lf 8523817079) (lf 8523817079))) (node (node (lf 1237141) (lf 900827140743299136) (lf 1237141) (lf 1237141)) (node (lf 14295834821) (lf 9150512888952648220702) (lf 14295834821) (lf 14295834821)) (node (lf 1892581) (lf 1004392886789505044) (lf 1892581) (lf 1892581)) (node (lf 2089087) (lf 11946688562) (lf 2089087) (lf 2089087))) (node (node (lf 1368103) (lf 1143993478645350416) (lf 1368103) (lf 1368103)) (node (lf 15906463941) (lf 113261241024556) (lf 15906463941) (lf 15906463941)) (node (lf 136905372803273) (lf 16376389748) (lf 136905372803273) (lf 136905372803273)) (node (lf 3244337) (lf 8560090982201348735014) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1204359) (lf 3227973) (lf 1044938479052324906) (lf 1204359)) (node (lf 57727649128457) (lf 864770297587728400) (lf 57727649128457) (lf 57727649128457)) (node (lf 61028331806735) (lf 13422362676) (lf 61028331806735) (lf 61028331806735)) (node (lf 9224444023324234301610) (lf 855771899257929736) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10403045515) (lf 3473789) (lf 127557308317776) (lf 10403045515)) (node (lf 105564995944592) (lf 14227767324) (lf 105564995944592) (lf 105564995944592)) (node (lf 9003002018649834406084) (lf 1117002666804314164) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507192074449) (lf 91268860657676) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 97316510998665) (lf 13087637548) (lf 97316510998665) (lf 97316510998665)) (node (lf 16980091053) (lf 1134993975837786142) (lf 16980091053) (lf 16980091053)) (node (lf 1728715) (lf 9371954905720602493000) (lf 1728715) (lf 1728715)) (node (lf 1693419988264583256) (lf 846774596413046804) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1279038238836817932) (lf 1008922871206674499) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1646665) (lf 14227767336) (lf 1646665) (lf 1646665)) (node (lf 7852630117) (lf 1728672) (lf 7852630117) (lf 7852630117)) (node (lf 3326217) (lf 8707610890496253411364) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483200005) (lf 3539285) (lf 1062952877964492848) (lf 2483200005)) (node (lf 59926672416781) (lf 8855301925681393827856) (lf 59926672416781) (lf 59926672416781)) (node (lf 8781650092016033906830) (lf 139650191573046) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980517101) (lf 8560036922513145774088) (lf 16980517101) (lf 16980517101))) (node (node (lf 11610988683) (lf 107212047810576) (lf 11610988683) (lf 11610988683)) (node (lf 64324987412517) (lf 900819985864507420) (lf 64324987412517) (lf 64324987412517)) (node (lf 1777863) (lf 1144052852273938484) (lf 1777863) (lf 1777863)) (node (lf 16443662515) (lf 1071960074803331084) (lf 16443662515) (lf 16443662515))) (node (node (lf 3422724115) (lf 15033983072) (lf 3422724115) (lf 3422724115)) (node (lf 17114325151) (lf 900806791724957726) (lf 17114325151) (lf 17114325151)) (node (lf 16980386013) (lf 9372081019704308629600) (lf 16980386013) (lf 16980386013)) (node (lf 8523833451) (lf 855774099891798052) (lf 8523833451) (lf 8523833451))) (node (node (lf 8191210140627843072142) (lf 774698303697944592) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 128107132035271) (lf 1116992771199516712) (lf 128107132035271) (lf 128107132035271)) (node (lf 1892455) (lf 1004399485067329574) (lf 1892455) (lf 1892455)) (node (lf 3440925) (lf 96768029491236) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2617319431) (lf 3178857) (lf 134152230699056) (lf 2617319431)) (node (lf 130304812916909) (lf 86864908501020) (lf 130304812916909) (lf 130304812916909)) (node (lf 14027448465) (lf 136353267253326) (lf 14027448465) (lf 14027448465)) (node (lf 13503584177088541540430) (lf 107761266884616) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 113810124955783) (lf 105564055535644) (lf 113810124955783) (lf 113810124955783)) (node (lf 16577454263) (lf 954873077803057180) (lf 16577454263) (lf 16577454263)) (node (lf 8120901717) (lf 9372080996614564446262) (lf 8120901717) (lf 8120901717)) (node (lf 139104664576213) (lf 846770197963816974) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 2080563219) (lf 123151745310772) (lf 2080563219) (lf 2080563219)) (node (lf 106115557105825) (lf 8265006123018195828766) (lf 106115557105825) (lf 106115557105825)) (node (lf 1585320401457348688) (lf 116011094343692) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 139105067245805) (lf 1044928582776586282) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1400995) (lf 7084261372214724771856) (lf 1400995) (lf 1400995)) (node (lf 8560262142083443769480) (lf 1135030259721961512) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1908841) (lf 129757338894444) (lf 1908841) (lf 1908841)) (node (lf 3211559) (lf 114360215797796) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9740205152082650513412) (lf 3482023) (lf 1099008064067895404) (lf 9740205152082650513412)) (node (lf 62126769446957) (lf 113254932480028) (lf 62126769446957) (lf 62126769446957)) (node (lf 132506252353681) (lf 139654620758136) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129856946257) (lf 103364831576076) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 44533509398541) (lf 878307491057238046) (lf 44533509398541) (lf 44533509398541)) (node (lf 12684976283) (lf 1117015860944044060) (lf 12684976283) (lf 12684976283)) (node (lf 761883) (lf 9150539929242110165056) (lf 761883) (lf 761883)) (node (lf 7986896951) (lf 10738630676) (lf 7986896951) (lf 7986896951))) (node (node (lf 10805747849) (lf 954868685058244672) (lf 10805747849) (lf 10805747849)) (node (lf 117111478853765) (lf 9298113863140357341214) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876131) (lf 116009483894820) (lf 1876131) (lf 1876131)) (node (lf 14093884494345342271550) (lf 134153036365940) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 88859811120682653817520134) (lf 7600833256674315042832) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15906513093) (lf 136350985551916) (lf 15906513093) (lf 15906513093)) (node (lf 1117020816129425608) (lf 6272523563778688778248) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3227955) (lf 8560145025396877279270) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1335435) (lf 3424585) (lf 104465013653546) (lf 1335435)) (node (lf 11611234443) (lf 1116971880478572560) (lf 11611234443) (lf 11611234443)) (node (lf 100949364644900102929432590) (lf 16107044916) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727060930605) (lf 6272631650169745866760) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13624500363) (lf 3383707) (lf 134154378182736) (lf 13624500363)) (node (lf 131954281685136) (lf 16912449564) (lf 131954281685136) (lf 131954281685136)) (node (lf 9003002017000365523092) (lf 1135020364117164084) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507057856689) (lf 8560054939110678544396) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 114910844559501) (lf 12214255651) (lf 114910844559501) (lf 114910844559501)) (node (lf 35738356211743) (lf 10603626526) (lf 35738356211743) (lf 35738356211743)) (node (lf 1663131) (lf 9150539936938691559502) (lf 1663131) (lf 1663131)) (node (lf 136905775554793) (lf 104463537258516) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1279072873654419468) (lf 1144030866671910996) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 57730333745221) (lf 16912449576) (lf 57730333745221) (lf 57730333745221)) (node (lf 7852564517) (lf 950356289404665892) (lf 7852564517) (lf 7852564517)) (node (lf 3293453) (lf 6567806592340562624548) (lf 3293453) (lf 3293453)))) (node (node (node (lf 10000343173) (lf 3318163) (lf 104465416306736) (lf 10000343173)) (node (lf 103915728511147) (lf 9298059812248247402512) (lf 103915728511147) (lf 103915728511147)) (node (lf 44535523123217) (lf 123158187999296) (lf 44535523123217) (lf 44535523123217)) (node (lf 139104127590573) (lf 93467615510536) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11610988677) (lf 864770297789153296) (lf 11610988677) (lf 11610988677)) (node (lf 1387172460461703188) (lf 1116992771199516700) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 2023635) (lf 8265006136212335362102) (lf 2023635) (lf 2023635)) (node (lf 2007157) (lf 127552744914956) (lf 2007157) (lf 2007157))) (node (node (lf 12013723795) (lf 16643981379) (lf 12013723795) (lf 12013723795)) (node (lf 175926223028272) (lf 1116979577059967006) (lf 175926223028272) (lf 175926223028272)) (node (lf 794719) (lf 9372081032898448162936) (lf 794719) (lf 794719)) (node (lf 2072827) (lf 1098968479770247204) (lf 2072827) (lf 2072827))) (node (node (lf 15100813471) (lf 864770297587531792) (lf 15100813471) (lf 15100813471)) (node (lf 128107132035269) (lf 927847081589604392) (lf 128107132035269) (lf 128107132035269)) (node (lf 7986798631) (lf 1062972119015325738) (lf 7986798631) (lf 7986798631)) (node (lf 3359007) (lf 855787294299766820) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9597689991) (lf 3342697) (lf 107764085456946) (lf 9597689991)) (node (lf 130303739076749) (lf 927828389891653660) (lf 130303739076749) (lf 130303739076749)) (node (lf 132506252353743) (lf 131955623329876) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192058063) (lf 129751499767816) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 927828394321764490) (lf 116561319460892) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 1581239) (lf 1135017065582231580) (lf 1581239) (lf 1581239)) (node (lf 15101272277) (lf 8855337980866691924032) (lf 15101272277) (lf 15101272277)) (node (lf 139104664461525) (lf 936852086116188174) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1302679) (lf 878307492667850806) (lf 1302679) (lf 1302679)) (node (lf 565315) (lf 9371810767442782191646) (lf 565315) (lf 565315)) (node (lf 8302034753247350751392) (lf 14966423564) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 139104664395965) (lf 801737501433020464) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 88255274378863047984037892) (lf 8855148803294062952464) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1695947) (lf 1144046255204073512) (lf 1695947) (lf 1695947)) (node (lf 66527500509225) (lf 1540191) (lf 66527500509225) (lf 66527500509225)) (node (lf 3162411) (lf 129753378816036) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13490004103) (lf 3408249) (lf 107764890763326) (lf 13490004103)) (node (lf 62125695639569) (lf 136347495235612) (lf 62125695639569) (lf 62125695639569)) (node (lf 1728707) (lf 1135007169977434164) (lf 1728707) (lf 1728707)) (node (lf 62129856716849) (lf 1098966279404814348) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10035389090457605734408) (lf 1008913529518686238) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 16845889715) (lf 1135039055815114780) (lf 16845889715) (lf 16845889715)) (node (lf 1007691) (lf 9150593972437638709312) (lf 1007691) (lf 1007691)) (node (lf 17114800375) (lf 6567779561946705330196) (lf 17114800375) (lf 17114800375))) (node (node (lf 1319049) (lf 1080969474624847936) (lf 1319049) (lf 1319049)) (node (lf 1630279) (lf 9298167906335885885470) (lf 1630279) (lf 1630279)) (node (lf 1892515) (lf 116010289201200) (lf 1892515) (lf 1892515)) (node (lf 1148555359906676926) (lf 1044949473497514064) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 126455045701766) (lf 9150359758868735950864) (lf 126455045701766) (lf 126455045701766)) (node (lf 15906513037) (lf 7379517379178834346028) (lf 15906513037) (lf 15906513037)) (node (lf 7449976939) (lf 8707493781512778776584) (lf 7449976939) (lf 7449976939)) (node (lf 3522869) (lf 129753513033766) (lf 3522869) (lf 3522869)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408193) (lf 7010555475006696325162) (lf 77978150488493595035746308)) (node (lf 57727112241189) (lf 116557896908816) (lf 57727112241189) (lf 57727112241189)) (node (lf 1062970472298791108) (lf 9371873825534146887724) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 16846266603) (lf 6124985639985762959368) (lf 16846266603) (lf 16846266603))) (node (node (lf 1006739467) (lf 3539321) (lf 134153170223166) (lf 1006739467)) (node (lf 11216124835161333661712) (lf 1080958476085461020) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 102762974726248130400632900) (lf 1008911876090232884) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13577312605488510992432) (lf 846766899294666764) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 88520417992841) (lf 1335336) (lf 88520417992841) (lf 88520417992841)) (node (lf 1126004373065187498) (lf 86864908582942) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1810643) (lf 9372026958916594040896) (lf 1810643) (lf 1810643)) (node (lf 17114783975) (lf 8560036929110215540756) (lf 17114783975) (lf 17114783975))) (node (node (lf 1269787) (lf 1144021520621748288) (lf 1269787) (lf 1269787)) (node (lf 13893181639) (lf 9298275992726942973982) (lf 13893181639) (lf 13893181639)) (node (lf 1990819) (lf 122608298491966) (lf 1990819) (lf 1990819)) (node (lf 3252619) (lf 15973220462) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1089541) (lf 3457359) (lf 130853293113386) (lf 1089541)) (node (lf 26941055131661) (lf 8264961079325340647440) (lf 26941055131661) (lf 26941055131661)) (node (lf 113813078204559) (lf 109963377180726) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104396091627) (lf 8707601867903835865096) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 80999653353768227677749252) (lf 3539327) (lf 130857722298476) (lf 80999653353768227677749252)) (node (lf 11289920812058490978322) (lf 116553870114844) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 778263) (lf 1135030259721961524) (lf 778263) (lf 778263)) (node (lf 8892402629997261095088) (lf 8707655913298387664908) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 6493974569610265067656) (lf 12886237248) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12953575607) (lf 123155906297886) (lf 12953575607) (lf 12953575607)) (node (lf 8389402717) (lf 9150666041026793046100) (lf 8389402717) (lf 8389402717)) (node (lf 16712016089) (lf 130851816718356) (lf 16712016089) (lf 16712016089))) (node (node (lf 10551960982613777367054) (lf 1144037463741677664) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 99135754491495030974873608) (lf 116553870114856) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 15638241445) (lf 1044957720103157796) (lf 15638241445) (lf 15638241445)) (node (lf 3375377) (lf 93469494558756) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13221601413) (lf 3490145) (lf 114361021104176) (lf 13221601413)) (node (lf 130303739125925) (lf 9298239956233342550032) (lf 130303739125925) (lf 130303739125925)) (node (lf 53331750363153) (lf 123158724870216) (lf 53331750363153) (lf 53331750363153)) (node (lf 69826572574799) (lf 97865662087176) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 9961593089371192508422) (lf 1144021517400522768) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 34638307581975) (lf 954868679756480540) (lf 34638307581975) (lf 34638307581975)) (node (lf 2023623) (lf 9371846809433940754486) (lf 2023623) (lf 2023623)) (node (lf 68727597867093) (lf 103364831592462) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 46732801122323) (lf 17047249022) (lf 46732801122323) (lf 46732801122323)) (node (lf 21475369008) (lf 7600878300367170224158) (lf 21475369008) (lf 21475369008)) (node (lf 1827023) (lf 1044951121154342920) (lf 1827023) (lf 1827023)) (node (lf 2056427) (lf 855775199403425830) (lf 2056427) (lf 2056427))) (node (node (lf 1008911880453079184) (lf 1116971880478375952) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 128107668971721) (lf 1135012667535654952) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638257831) (lf 1044957720908464176) (lf 15638257831) (lf 15638257831)) (node (lf 3522847) (lf 1098981674178215972) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208417415) (lf 3342701) (lf 936856487249707076) (lf 11208417415)) (node (lf 8707709974640019669132) (lf 1134993975837704220) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027399313) (lf 136354475212896) (lf 14027399313) (lf 14027399313)) (node (lf 1144046262788374758) (lf 78074720927756) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 26939175854093) (lf 138551552344092) (lf 26939175854093) (lf 26939175854093)) (node (lf 12819341491) (lf 1135020364117164060) (lf 12819341491) (lf 12819341491)) (node (lf 16711950553) (lf 8265069192104676802624) (lf 16711950553) (lf 16711950553)) (node (lf 1135041812513980628) (lf 9003056021156922195982) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10671546503) (lf 1080971125167358006) (lf 10671546503) (lf 10671546503)) (node (lf 11953940559313576148996) (lf 9298059819944828796958) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 876645) (lf 116009215361044) (lf 876645) (lf 876645)) (node (lf 1139548160517701820) (lf 1098975076840013872) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 125355869642914) (lf 864770297587630096) (lf 125355869642914) (lf 125355869642914)) (node (lf 14027415749) (lf 100067101294636) (lf 14027415749) (lf 14027415749)) (node (lf 136904835915977) (lf 15839518828) (lf 136904835915977) (lf 136904835915977)) (node (lf 3457325) (lf 846773498109362214) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 97867943788586) (lf 1335429)) (node (lf 26940786647049) (lf 138548129792016) (lf 26940786647049) (lf 26940786647049)) (node (lf 1062970471896088716) (lf 9150666019036560490540) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16040943819) (lf 765699906710355976) (lf 16040943819) (lf 16040943819))) (node (node (lf 10403029131) (lf 3391869) (lf 134153572876356) (lf 10403029131)) (node (lf 132504104607917) (lf 12885426204) (lf 132504104607917) (lf 132504104607917)) (node (lf 134704738771141) (lf 1144019866924613684) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507192107241) (lf 90169349013516) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 114909770817679) (lf 131954482479144) (lf 114909770817679) (lf 114909770817679)) (node (lf 1126004372394033306) (lf 1008893184392364062) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 1827019) (lf 9298086864632337252424) (lf 1827019) (lf 1827019)) (node (lf 2039929) (lf 93468420816916) (lf 2039929) (lf 2039929))) (node (node (lf 1302683) (lf 1144024267454660680) (lf 1302683) (lf 1302683)) (node (lf 13893165191) (lf 12214255656) (lf 13893165191) (lf 13893165191)) (node (lf 7852597349) (lf 127558315409512) (lf 7852597349) (lf 7852597349)) (node (lf 3211529) (lf 846768000416923684) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1409392645) (lf 3391829) (lf 882808892869345328) (lf 1409392645)) (node (lf 59926403964941) (lf 7379562399781945344016) (lf 59926403964941) (lf 59926403964941)) (node (lf 8191291231262545068174) (lf 131953610063926) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 15906726061) (lf 6567788562548890320904) (lf 15906726061) (lf 15906726061))) (node (node (lf 9887652997286160605188) (lf 734173610343907344) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 16308920467) (lf 138546787024924) (lf 16308920467) (lf 16308920467)) (node (lf 103367511432038938879508502) (lf 1144046255204073524) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 7852679219) (lf 936852085981970444) (lf 7852679219) (lf 7852679219))) (node (node (lf 7674638256168252850312) (lf 13826023502) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 140200686117023) (lf 139648580960286) (lf 140200686117023) (lf 140200686117023)) (node (lf 8389369885) (lf 9150666047623862812768) (lf 8389369885) (lf 8389369885)) (node (lf 8389615731) (lf 792723705108496420) (lf 8389615731) (lf 8389615731))) (node (node (lf 8191075032088930599054) (lf 1144052856904466556) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 114912455614661) (lf 864791188308672552) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443547845) (lf 14161313828) (lf 16443547845) (lf 16443547845)) (node (lf 3522833) (lf 8560081973902582349860) (lf 3522833) (lf 3522833)))) (node (node (node (lf 7231862348606289805445) (lf 3228003) (lf 8781713125362212110384) (lf 7231862348606289805445)) (node (lf 97318390243469) (lf 9372080975723843518480) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448521) (lf 116562057658446) (lf 14027448521) (lf 14027448521)) (node (lf 13503584177088541573222) (lf 12617580552) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 113809185431687) (lf 100059182293020) (lf 113809185431687) (lf 113809185431687)) (node (lf 12282388631) (lf 1135012667535654940) (lf 12282388631) (lf 12282388631)) (node (lf 1777753) (lf 9150593966940080570422) (lf 1777753) (lf 1777753)) (node (lf 68727329169461) (lf 846766899428884494) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14295408773) (lf 116561319460916) (lf 14295408773) (lf 14295408773)) (node (lf 106115691323553) (lf 7379562407478526738462) (lf 106115691323553) (lf 106115691323553)) (node (lf 12986944728738600517712) (lf 122606285062156) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1711436586065756252) (lf 801734202898137130) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 417827) (lf 86871082516496) (lf 417827) (lf 417827)) (node (lf 7969930299079227113608) (lf 1080980466318344232) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577781927) (lf 14966734898) (lf 16577781927) (lf 16577781927)) (node (lf 3309861) (lf 104464611000356) (lf 3309861) (lf 3309861)))) (node (node (node (lf 40134926016521) (lf 3342703) (lf 13960183888) (lf 40134926016521)) (node (lf 26941055115281) (lf 100059182333980) (lf 26941055115281) (lf 26941055115281)) (node (lf 132506252353737) (lf 138554572243056) (lf 132506252353737) (lf 132506252353737)) (node (lf 1144045712696983758) (lf 765699906978791436) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 44533509398543) (lf 89620801290270) (lf 44533509398543) (lf 44533509398543)) (node (lf 12685041835) (lf 1117009263874179100) (lf 12685041835) (lf 12685041835)) (node (lf 2040025) (lf 9371873836529263165504) (lf 2040025) (lf 2040025)) (node (lf 8121147495) (lf 134149948997646) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805764233) (lf 927847081589604387) (lf 10805764233) (lf 10805764233)) (node (lf 15369576645) (lf 9371873817837565493278) (lf 15369576645) (lf 15369576645)) (node (lf 1925349) (lf 122608164175892) (lf 1925349) (lf 1925349)) (node (lf 14093884496544902529118) (lf 107764757299268) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10846928731713944436742) (lf 94567664025616) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 13624713357) (lf 116559775957036) (lf 13624713357) (lf 13624713357)) (node (lf 9150666052579048063176) (lf 720652915320127496) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3309873) (lf 97867675353126) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1335431) (lf 3293509) (lf 1062952877561839658) (lf 1335431)) (node (lf 1342130966025822242) (lf 927820693310439440) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 100949364644900102929465414) (lf 13825065012) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1941613) (lf 1044923083607834632) (lf 1941613) (lf 1941613))) (node (node (lf 11476787339) (lf 3506557) (lf 8781713142954398154832) (lf 11476787339)) (node (lf 131954281685164) (lf 15033171996) (lf 131954281685164) (lf 131954281685164)) (node (lf 8117540287063797563540) (lf 1135017065582231604) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507192074417) (lf 6494019602851450667020) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 114908697043081) (lf 94568939159596) (lf 114908697043081) (lf 114908697043081)) (node (lf 139101174472877) (lf 1144001175226744862) (lf 139101174472877) (lf 139101174472877)) (node (lf 2056403) (lf 9150666034429723279432) (lf 2056403) (lf 2056403)) (node (lf 13872496543863466164312) (lf 97866467393556) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10478164980977407000588) (lf 1008922877850550356) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 57729259987013) (lf 15033172008) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315693637) (lf 1826976) (lf 7315693637) (lf 7315693637)) (node (lf 3178765) (lf 8781397866791225835556) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630683653) (lf 3359063) (lf 1098981674983522352) (lf 4630683653)) (node (lf 59926403915789) (lf 9150449830861283524624) (lf 59926403915789) (lf 59926403915789)) (node (lf 1712209) (lf 109964048269376) (lf 1712209) (lf 1712209)) (node (lf 139104396091565) (lf 8781397851398063046664) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 95117487743109) (lf 878301992559493136) (lf 95117487743109) (lf 95117487743109)) (node (lf 64324987412501) (lf 927841584031383580) (lf 64324987412501) (lf 64324987412501)) (node (lf 2023641) (lf 7379562420672666271798) (lf 2023641) (lf 2023641)) (node (lf 16577880243) (lf 12617613324) (lf 16577880243) (lf 16577880243))) (node (node (lf 10134659219) (lf 16107724912) (lf 10134659219) (lf 10134659219)) (node (lf 140200551833759) (lf 954849988058710046) (lf 140200551833759) (lf 140200551833759)) (node (lf 1810645) (lf 9298276037806919712880) (lf 1810645) (lf 1810645)) (node (lf 17114833147) (lf 936838893184614436) (lf 17114833147) (lf 17114833147))) (node (node (lf 8191210140077751713934) (lf 9663905808) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 114912455614601) (lf 1135007169977434152) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449944167) (lf 1044957720237375526) (lf 7449944167) (lf 7449944167)) (node (lf 3473693) (lf 846774597486788644) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2617368583) (lf 3211625) (lf 1098981675117740082) (lf 2617368583)) (node (lf 130304007577741) (lf 819741997224149020) (lf 130304007577741) (lf 130304007577741)) (node (lf 123709085573321) (lf 138552290541646) (lf 123709085573321) (lf 123709085573321)) (node (lf 140203907735787) (lf 114358336749576) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 711647915559436422) (lf 107215269134364) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 12282290327) (lf 1008916274136809500) (lf 12282290327) (lf 12282290327)) (node (lf 6510288969) (lf 7600959383852160712768) (lf 6510288969) (lf 6510288969)) (node (lf 139104933028069) (lf 93468018163726) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 2080563207) (lf 123158389325876) (lf 2080563207) (lf 2080563207)) (node (lf 12953460897) (lf 8855301933377975222302) (lf 12953460897) (lf 12953460897)) (node (lf 1585320401457315920) (lf 122608164110348) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 139105067245757) (lf 1062942981286101034) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1466531) (lf 7379409277394614468624) (lf 1466531) (lf 1466531)) (node (lf 8560262142083443753096) (lf 1144037459110920232) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 66528037642313) (lf 134155385405556) (lf 66528037642313) (lf 66528037642313)) (node (lf 3227943) (lf 8707908128071660404772) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9740205152083120300038) (lf 3506545) (lf 15839232108) (lf 9740205152083120300038)) (node (lf 62125695672337) (lf 116553870016540) (lf 62125695672337) (lf 62125695672337)) (node (lf 8855446076609906933904) (lf 139654889193596) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 62129856946225) (lf 882793497290637324) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 44533509398537) (lf 900827138461597726) (lf 44533509398537) (lf 44533509398537)) (node (lf 16845873323) (lf 1135030259721961500) (lf 16845873323) (lf 16845873323)) (node (lf 680011) (lf 9298113881832055013440) (lf 680011) (lf 680011)) (node (lf 8523800679) (lf 6125057704176870785044) (lf 8523800679) (lf 8523800679))) (node (node (lf 1319061) (lf 954870336271843392) (lf 1319061) (lf 1319061)) (node (lf 15369674949) (lf 9371900839435329765406) (lf 15369674949) (lf 15369674949)) (node (lf 1925351) (lf 122606553661476) (lf 1925351) (lf 1925351)) (node (lf 115457101795695841518534718) (lf 1540256) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 127005875298439) (lf 7822194185559232315408) (lf 127005875298439) (lf 127005875298439)) (node (lf 14027366541) (lf 138550008840236) (lf 14027366541) (lf 14027366541)) (node (lf 1117024664621465800) (lf 6493884492663606050824) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3375413) (lf 104464745218086) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1597579) (lf 3457353) (lf 107763548586026) (lf 1597579)) (node (lf 15772000427) (lf 1134986279256490000) (lf 15772000427) (lf 15772000427)) (node (lf 100949364644899552838074382) (lf 16643981364) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 110016824881924623630630956) (lf 6493992579054663139336) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 7453250302387237781643) (lf 3408255) (lf 8781713156148537688168) (lf 7453250302387237781643)) (node (lf 1080969475564863632) (lf 17046683676) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 729159) (lf 1008922871206674484) (lf 729159) (lf 729159)) (node (lf 132507057660081) (lf 8707628891700623392780) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 97317584773257) (lf 12215148598) (lf 97317584773257) (lf 97317584773257)) (node (lf 69823350956087) (lf 100066161770526) (lf 69823350956087) (lf 69823350956087)) (node (lf 2056347) (lf 9371900865823608832078) (lf 2056347) (lf 2056347)) (node (lf 16712130805) (lf 107762072190996) (lf 16712130805) (lf 16712130805))) (node (node (lf 1302559) (lf 1080987068958376032) (lf 1302559) (lf 1302559)) (node (lf 57729259970569) (lf 17046683688) (lf 57729259970569) (lf 57729259970569)) (node (lf 6778560549) (lf 1004399484933111844) (lf 6778560549) (lf 6778560549)) (node (lf 3326221) (lf 846770199440212004) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11074084997) (lf 3375457) (lf 107763951239216) (lf 11074084997)) (node (lf 97318390292621) (lf 9371846788543219826704) (lf 97318390292621) (lf 97318390292621)) (node (lf 62128917192783) (lf 131954281152576) (lf 62128917192783) (lf 62128917192783)) (node (lf 15906676909) (lf 846773496096096264) (lf 15906676909) (lf 15906676909))) (node (node (lf 774698310208405636) (lf 878307490117713936) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1387172460461588500) (lf 1135007169977434140) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1728663) (lf 9150449851752004452406) (lf 1728663) (lf 1728663)) (node (lf 68727597867123) (lf 129751768203276) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 12013756563) (lf 16644595832) (lf 12013756563) (lf 12013756563)) (node (lf 175926223028272) (lf 1134993975837884446) (lf 175926223028272) (lf 175926223028272)) (node (lf 778319) (lf 122606285029384) (lf 778319) (lf 778319)) (node (lf 17114816755) (lf 11007164452) (lf 17114816755) (lf 17114816755))) (node (node (lf 123705863954577) (lf 900799095143366672) (lf 123705863954577) (lf 123705863954577)) (node (lf 114912455598217) (lf 954868679756480552) (lf 114912455598217) (lf 114912455598217)) (node (lf 6912794663) (lf 14161362986) (lf 6912794663) (lf 6912794663)) (node (lf 3408159) (lf 882808892064038948) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11208302727) (lf 3178861) (lf 127555295051826) (lf 11208302727)) (node (lf 6936768500368374268044) (lf 954849988058529820) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 123709085573265) (lf 136353669906516) (lf 123709085573265) (lf 123709085573265)) (node (lf 140203907735759) (lf 130851011411976) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 927828394321764486) (lf 123158389325852) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 16711688375) (lf 1144024264971190300) (lf 16711688375) (lf 16711688375)) (node (lf 14564368585) (lf 9150485886046581620800) (lf 14564368585) (lf 14564368585)) (node (lf 9298276040563618513108) (lf 1062952875682791438) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1237127) (lf 900827140072210486) (lf 1237127) (lf 1237127)) (node (lf 1614019) (lf 7600959365160463040542) (lf 1614019) (lf 1614019)) (node (lf 1013431976714764448) (lf 116009215311886) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 139104127525053) (lf 103365905481776) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 88255274414891845003001860) (lf 9150296708473952649232) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1925323) (lf 1135043453861691432) (lf 1925323) (lf 1925323)) (node (lf 108807751488355205487820840) (lf 1827004) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3195179) (lf 130852890460196) (lf 3195179) (lf 3195179)))) (node (node (node (lf 9731907717) (lf 3424633) (lf 114361960628286) (lf 9731907717)) (node (lf 62126769446929) (lf 138546786926620) (lf 62126769446929) (lf 62126769446929)) (node (lf 1990867) (lf 1144014369366392884) (lf 1990867) (lf 1990867)) (node (lf 62129722695761) (lf 10738565132) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 79724190736521) (lf 1080971123556745246) (lf 79724190736521) (lf 79724190736521)) (node (lf 12819194011) (lf 1144046255204073500) (lf 12819194011) (lf 12819194011)) (node (lf 614427) (lf 9298167925027583557696) (lf 614427) (lf 614427)) (node (lf 16712130791) (lf 846766899831537684) (lf 16712130791) (lf 16712130791))) (node (node (lf 14563942537) (lf 1080971125838446656) (lf 14563942537) (lf 14563942537)) (node (lf 5302198343) (lf 9371954882630858309662) (lf 5302198343) (lf 5302198343)) (node (lf 1990891) (lf 122607358967856) (lf 1990891) (lf 1990891)) (node (lf 1148553160883421374) (lf 13959954512) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1035927981061849222) (lf 9371720687753653223440) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15906611397) (lf 7600878308063751618604) (lf 15906611397) (lf 15906611397)) (node (lf 7315742795) (lf 76974940848136) (lf 7315742795) (lf 7315742795)) (node (lf 3359031) (lf 130853024677926) (lf 3359031) (lf 3359031)))))))
set_option maxRecDepth 524288 in
private def p34155 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x484e402880b113a21243de88472426068a8bbc47b22ed1f1e40787c6a47714cc235855ca4731bfc37d8588a46f430c8f951ada35a068a91ac72d23d548ce39e8764a4632014405889d10921ef442381a309ea154a8f5c31f23d647da8d5d1ab113548be402833ea417482c3de522d884a19a2915c7410e7e1622900c47f0e7e1aea88bc47b222d1f163e29201068548a62a48743066a1e02913c47b0a6e1262912c47b0931488e1b68494a44311541ee8408a43f1684321521d8142066a90dc19b0142049a90cc47b0929485e4248846a42b14d43b251bf8bd246fa8acc5c10b424562909c4a30aa548460bb8f1aa41f1bf42a486d10dae1cdc90751c588f24712907c779241b195c32d8588a4131504904520b913a20fa8e6c541239948262a9883f113a47363de889b2399473e29791cea3df15148f7418d831a03240d75207a15e48161a09203908e4806424880aa3ff20fc8fec89d113547ee39e91f98a7618d43b351f78a821be418f8770a3eb052c8eb51f38a821be41918770a3e30cc40b490b2a39f0c848e751ef89c214c42af51ed8ee247ae44d889d23d320141a051e78642150c29391a923a6223c25088911082154a8f2c6f9063e474a8f1c545238d47861c383d4a3bf43443a751dd9122223a8edc8931062122a8ecc74f21a242ba418c8811061475e29691d588f2134424590d9215d474e2a0872d23521dc48e8c88f1122227a8e7c5410e5a46a444788910f7e227c8e6c1a3095a1dc28e5c7430dfa47262a4832b0ef5471e27391b4a38b122c41888810f6a06628e1c5c10ef147063a7855321a3434444751bf8dfa15242f185890e82195c3bc51bd88f61b6c3068588a3771b4436b8588a373202c85888490f8946de44887b2a36b14d42af51b38e2a46c64238849110946be18e90b5235b0d043de91ab913a20128d4c72d0e9d469e0c490b5033246963de91a3913a1ec28d0c15d216543ee2a290fa83bb00e40ee519f8a6e0db424b47d3812244023c6c0730fa622243c6519d8ba2173c266519b8c22199a8ccc743232f1c243bd5175a2e21ad4011858883ff074c2e881fea2af074c8ab82d9099a17448ba515783a607ec17286ff22ad46562c1857700be07f28c9c091017d46462d784930dd1463e2d085f0a31b168c2f8518b8b4a43842fa5189820602fa433c8670f95461e2e68666a30b13ac26644118b9a18442088200a3071a742d085c70be146062d786e0a2ff1814133517d8c0608628bdc5c72269156625a84b70ab145e62e086668433022c10c51778a6212628bac06903f945ce04b822086d70d741b5517183ae1ad41584817907a205a8b7d1310f9145b61f884050a4145ae1c483d4a2d31d6c18c51678c02188a8b2c34b0539458e1c58024a2c30224056515f86ba12141b4515d89be13328add0e10be5456634785f283ff01a40ff51578ba2133242cc87910b145563028642a2a7064c0c880248f33222c3cc51518fc21e1c87c514f8afe199a8a6c0e70501452e3e988890fd20a023c1c783000d45262d68642a28f21e44315145a24a0a222cdc35d0b3612141b5514387fe0fb429047f391121fca8a0c51b08191dae2b5885f111221323b1c7630a161daa89fc069099944f62e085f2a27717042f8513990ce218289bc1d1008a09640f2512f8c020734897513580c607f2899c2870f32219e44587ea8f171e2c433513191121f4a897c08921fe086a896c1d1009a16cc0f5512b8b2a0d74019836b0d9e188a3ebc85f0c411e1e3c387d690a715ac3c588528c130d84032842b0b960e4a303c6070c121482894c6050ccd449e14191258fa622243f4512387220092890c6b50dc1447e3ea87df91161f7a88ac1d1223a07a42b6856f22294476004800b03fa15dc110511b8c160882151c135054544663ee8796a22f138424d47dd91121f7288ac1fd0823004c110440b88221424205511387c21032888c4ed07a9443e432879d907a1e72886c79b221721e440a510983a201342d981e8a20f218c3e6c8790f9944162cc803503c1440e3cb8811015a052c1b5484f8f0e213c2b551018c22088287fc62121fb1f74444885ea1f714c426e855ca1f3073402b81f2a1ef22743de40df8b561d8206ec0dd0026037a87ac0550b7207ca879c09d0a4143c6376871921df0d14586c87f110220222acc5450ab21de428d842c8bf317e45868b650bb22d8a876c883103f21d440f50eb8a8a1394238855c8bf317e458985d7162117e62ed85dd170117de2fc856d0bed43a62a2847b09ba1332712c20b04063892873c54509ce157a872c54508a20f7421750e3812208fc05f50e187820ec426650df8c2219a286ec60d0cc9436e3a387450b11183e85d81b707af063401243d187ae12d41e8460d8c1e183429050d99082435e448882ea1ab14a40cb855121a71ecc868c8911081433e1988c2c894f12b42538770a19b151c1c383dd089e10ba865c7430ef943262a284630a66156a863c73d0ed119b61ee84068cd719b42bb866aa18b1dc4861c7c510922292860c4cd217f1c2c2c443078c261482182c3070a3e0c1285ec5b70c06194285dc163031606da85cc5a30bdd42de315863b0b1142d62a18189216118b6316863d0b1142ce0c781b0a1630c7404950af8a7a13442928552812705640d1408f811e024c29050ad82760ac2855c1c903b9) (ReplayFast.packedGroup 6 0x106296dc38708b60f5296cc3dd08194b5e2f68728a5ab0634012526ba4d61c52969c5790be1125623d86dd0929470e38391c2a5a31cdc4f846278c4e49a2967c5c30be94b362a38387099906362a5818ca3b71b3c8ed52cb8a8a14cc231855ca28f188440ad14710294a163679284a593062491b51db88f214bc8ed52c79066225a922c54524894b162d385f2a3b71d3c0a591daa58749cc38b40c981920334012529987a20f3c2d185c50be14a1629791c4a167057485945538a7a154a904c6f10e294736447874ea38f06f48f851b98a8a06f48d051998dda1cb429786c9250a1d3a8cbc87d0e21301621c92bc97ff07448e64bfd8a7a4a6239dc14324491ce639d87390b112076440881c8f77203c3dd4bed82ba06e40408184913b1c6443d889b913a150444d877093ff15148da47f590f21fd24fdd1b10e3127de90484a3094243124f9c6f10e3127c62a58337232d244e05c8024891311e424447bd831249e224ccbe90932244c4fd89f117161cf43de831b18122fe23dec5450a6a471c0e18c0109d2156c955833d0a8a27cc0c48543100a22743de90b5034a030c2288bfe93e706242a1873d13fe30248cc831b13e646e419e49f1893215144fd91c7038613a429a855b17d2244c5c5832118024aac14f89f113ee115c5f649f797162fa424c84e913f615148e381c31226300414f89f125560c841a28805113a1ef485a82e102fa2ff40378e4293e34aac4f889f725592fb60c48543245e22743de81a501862fb24fbc143029630144fb52798a8649e2921d1b7100d27ee4fd8bf4980f18149344c018a6a13a492149fb893213a42a285350abe070c2ad8c07053e2fa48648b8b255617dc9608c0113f61774037817d1c814b062ec904c980f11a424c4bff980e46645ff52bf8bb64132921c54524854af61bf83aaa1d7070c87552bb89c2301295cc27b0689126624c891317d20b8495c51c58296471295cd1af17cd4ac60a58198a4c70adc0cc449989322fc23c4c007107a1e2224cc49917e94406182819317f70754880484788f614e4931482f83261ece1f085208933244c5f48bfb256a150c92b88471092221442088910f6613642948189105e11ec27184990d7a1c543768bf897f7150c92b883f113a1ef4958482f8a86495c4208891105e13642948bfb256f0c844fe52b1a16a2f9a24cc5390932302e0a1819897f7302c9588bfa8127150c1918092a56b15248cc52b3830a058417252b188f2052c366848aa55f13240c252ad82ee3c4a489c913254e2c62419c849106538de2fb8f828f5f203c3d74e299cb238a41038e369047227441152ab84f609e44fd52a9807602fa953c535240315140de84e90abd446e0ea911a9227244c58c4c038e5248048df49139806244a94fc50109e60662601cbf105c22fa42a5873d253e30248d081b917160a5494e8c0320794a7e19a8bf90a5214f418d8341101621244238553094242bc40388910f6613bc8f685010332050c5f78c0588f63012489c91317d22e2c94f8bf0a54b11e426a814b0d9a14b4245522388f6488a8cfc47b233d4a8e02380bea53f4a7c5fa52a1901a0d1a94fc53d24ae211c424880b068e09e48f881b913dd383618f834098072f9c18f8bf893fb14f4706491397d22fc42a58b8b0a7a14a448991a103724a7c60189fca53f152c8d081b90a7a495c423884910160d1c94ec27913dd244e5fa8335031e244c5fc487390ea21ca94dc53b0c6a1d8291fc6ff0bc61ca2607c53b0ec12fae29e8bea892b0dcc24a4c098a921bf43bd4c058db248fa601c279068e202c42488470aaa42bc9208437089611046048c03181e301429c836d0c6a19b294cd257240b211c424880b068d3836902925692270c6c2a08b8b122606e4706491382ba15045c5854b035e244c706c9ef17e209e45f5d26724ad244e2a086ed019a2e2c4898bf103f2136492b88471092202c44283450e32177410a820b17d6020470651ad8a8646b2942c715111f4a1444750c58a82431294bd2730e2947b62a091eca52b1cb494852938a9605a40c781b6a5231b248e0528f87ba1482946c51d081d4a2e0a68024a5130edc26651b389b242bc36691b2a4ab14f4293872d24a91d2e295874aa50f052c29686cd23894a16448887ca5071ee442488968e971cb4376847909aa1b1c3a552818d921d3a923d2470e21431686281a2a4ff1c2492dc54924b549f6285850d061149ee23c86c7091547c62a591f0a3330ccc8cc52798f8a068a93bc42501b946ae8d58342a4eb138c91352538a8a494a3a5c48b105e20cc448884910fa227c44b87110ede19cc3a55273a1ae21f2938c07f00f60092937c6cd0e2949b637691d2a38314f426c852723811ffe44e87fea4d747f443d4837913a20dc25752698e061c1c2c45267a4060d12932c50123e5498e2718498a4c31af438a480d901e203292fc8a3104f21d4413525d8c6a11b4206525b8e6e1dea91bc543064648da92cc6c90e29495e26c85290aa549563b891ff0aa5494e23a8560a167152c19a90b2a4a3136c927c5d70e31153e26b84450a9d493623f8520a497171c2f95249811e0092923c4a907554916299924388d2156a919c313246547362d381e6a34706648d191cc8653152c19452378e5a48dc049524189ae111c2a84329865242ca91fc539093148f644e889b23ed)) (q (ReplayFast.packedGroup 6 0x112c2aa53638a524d8a9e2c31d02b214f41a053af8a524ebc42853c3896a156a9e0c78b0c4143f687e81cca77f1f740e653bd8c6a19b29ddc89b107d436686c92a4a417482c9cc53b98a7618d420342bd891620d43fe82bca76f1b1c38a53b589d617b41e653b38a5a4ec685793af908246dc9b153ada3ba1d3a9d5c045017d4ea604b8024a74f1cb48ed51498c1645229d2d32908394e8e0488220a74342bc9cfd265107d4e762298430a7370d8c29053998a4a0b3a9cbc65f08594e5690590aea727430c3ba46138c2602741105391808a07a29c7c6ed0e294e362b78220a71716a437253898b524e1e30285888f0b1e1440b8366a70b1d0c184534381864d0c20d5383818606829c0c1e9001207f2331c8190fa1198633186610b114de63bc877b0c8a0c6c9bc841c8127062404953418c8e1cb48fe93410ee6030418d81b4a6ff06240d1537d872613329bdc83d0e314de641487c703494dde25788a0a68f4d1c0d053758b4642e49b9c5790dc14dc61f0840ea6df22149b6d2170aa54dae35986e0a6d3023405f5367907a1c529b2c38708594b768db91dd25b94d8e0c481988c4f18c431353618df61aea9afc4b7099606129aec63526b711b435653598a3a10329abc37b0b5610329aac063040119b6229866c8faf15ac3eb53538e6e4d4637e8778a69f1074075868aa69b0aac35d534b8df24b9a923c81d107a491a9a4c15303414d1e2558418a68b191c20e841b09564d0e27f81a0a68347f4411872d0c8e1dbc254841ca67f0d9435e9218a63b137c29c863508ca467c1b6931ca67b0db48e2533b8b8219a294bd29709154ce6322876ea66f435c2455335899606c21d2c81d07494cce28d840ea6631cb4990c6ed26414cbe19a932d8e861dea995c77b0ef20c6c32281a708364ca641387c2a64f1ce429053258e5a1dba991c4ad0e294c86323876ea63f010401d840aa5470234951531d880e102c1f0931b808602fa98cc3df0b114c5e95286cd252d4c5627e876ea62714043b85265a1ee47f49328092a207137488153118d7a4892987c3e30cb210b2986c5fd0b1a1784310884d10ad4c2e39693098dda1dba983c18f036d4c162bc86dea607025c5fd4e258f82209471253018c2e1a2297fc6ed0ee11cee35e873aa5fb0e1c21752fb87c2102297cc37f0831491e36385d7248d4bde1ef852082d7139c2b1416582d6059297ac4e70ab54bce3ac8520a5e314a42a9818925df20fc87b81a0a5db030420d52eb82c60092974c6ed25cf1cb43b852e5831e06ba96ed29f0e9d1ba61ee842c8dc71ba42b886e290cf42ac433828aa55713fc20c529d859e4364245525782c60502920c7370ef91e263c48784a46316cc0f45213a3620a9a8ecc7370ef1475605580070f3547161c383cca37b050c9135175807a010424b512f80c2133288ec377243144160a1849aa20714c42ad416582ca009287ac6d3237943561ae91029c4b14fc96e48918a5a4712445c52723b114f629e9230911314f4909460f8a96183a440c53d21a921fe29291d490f3075c8ba4875845e44ba437c26d255521a629e924090c309b494e41dd8b3e077242ec52f2351214629e92568433072c10c441183aa1042151c2091c49073e0e782a29093083487a480f83aa44722abc1c9220906962a181a483df072c0f742a78a7a155a152c1cf0549086e0e782a683e7072c0f941f1839607c20e6c1cd0435085e0e6821686cf0d741b3436986ba0da20f0c1c903c1106629f8418891711e4245448788f2121a246c4790919155629e85548ee315043b841a98a8606a20d0c5430341069e2a181a68ee715043b9476f8a821dba3bbc5410eed107e29f841e883b14fc20e44178a7e105a20dc53f0835077e0e481de83b707240ed47fd901e1ff23d6c8490f591ee642487b890432124410400790f2001a3c8c8790f211e0e44587829027222c40947cb91161f2a426c88b10c11f9e43a87e68f5721d43d544af910212ba41ec88110fd1fe644087f88a0722442814803900621ba41dc80310b9206640188188f4720f43d14793907a1e4a2b5c8890ad520e644488688f4322243d0456b909a15aa3c2c8510ad5140e41d8502895f20e425740078f0a001a0fac1cb03e9153e29e854e8aa305640d1c54303450b3e29e8550827b1ad409e82cf0561488e26f853724451dd62a08774a163150c85844958a7212528e1c549238548ee2a2923a97db13b45f651a18a9646828dac5492369166e01b859aa2fb07348be517383aa45ca89ac1d322691f4e0ea87d2a5c7173486f50cb8a92432a0f5c1d103d50dee1af837a8d7711fc35d4141890205020f3c1d103cd07a60e881e883cb07440f2420183a608022b0c5450ac1157e2a2855e8abb15142ae455b8a8a156a0fec1d303f907ee0e981fa83f3074c0fc449d88f6127224bc47b092d126e23d849a885f151c21745638a8a158a1c9c361072508860ea82208863151c218442d8a8e10b2219c547086510d62a384348f0315243c047798a921de23bec5490ef90ac60eb82b0a15b075c85641b58a9606d20d7c54b035d06c62a581b08367152c0d9477b8a921dea3bfc5490efd4b2e27292caa5270cc4949527f8e6e3022196c32d24fd45ee0e9917aa22b08ec88a50c989ca432285dc54b21754b860ad8184836f152c0db52df8712133296ec1a109fe) (ReplayFast.packedGroup 6 0x2a4aa78c06303f153be5908c3901862812a76c5fd0c4153ae1908323184942f620a90bca9d3017c0fe54e780be07e23efc7df050d36de02f8db58b8e07f26cccdb529ce36641088db6a9cf082c1018da69b6b367c6e382071b695396288850528092e4e2a38549173e191c5c954e380a601c2a70d16f2975537e26b8cd8a9bb4fd405354db8a8a152c0e354d989ae4e7aa6bc1fd00321622a6ac79d014d534e02a94b4a9a3017ca67c5cd03f9533604581cca99701540fa54c987421782a63c0e301b953162a385490cd5530e30181cca98319eca5fc5b70bc152f607b8284a977015ca5a54b980ae07caa5bc6010f921f7410b54b58b7607caa59c62f0b1152c604680d8a95f015c2dc81f2a95b151c2a494a78c22529a0cbc1890a52065aa55c555054e13c424f8418a73313449cc54a98df2134492a54a78b9a19baa52c7910fd9528e0f985e1294320ec3ed549f8b9a44d20edc03103b55276274855ea21b00cc1b3910d0151526e01590aaa93301a4031842ea92f182c1209172a92b1664a499107a20e1882916c6050b9a1a449165493806242aaa48c5cd06be07545fd873901360274a47c53b0a41523602b85b9224b0a1489281f2a91715942b48620a91320643ca548781120732a42c4e92907070c91d548186fe10e420c547f89b2135c68b547d89c214e436c92188cbb19741c6842ca8f714dc1ee84530c660ddc20353278a764c9aa3cc3c50b4a01041bd54778b4216a4394547589ae10e4167543389ae50caa39c4d7054d496e271807f029e06127a4cea31f5608dc81a4c07848e512a196c53b065921e64398844865b51cc7a4925b0e6e0c4c3b285810ae61c1c1968879180e0c4c82c547383aa0c4c0eb8304a8e30e542f74e2d8b5616bc3b14a7395b217645394e1f94f6175c5394bab9756175c5d24e1b9c3e084410582151c35387e70f8213040e38b27c6d4712071387e7c68e1ea8e33f241188eb6a8db40547e1822520653fb67e18eb1046240ca7a4c3130e6e51b429d863b0ecd391670b8f49040a3ce2717ce450426081c7174e459fda08147225461a8c23f22a37c1251eed51b6189925b0e061cdc3be927f24d218143b3946b8ec614e43725457a8d6515c74c822d1d0d515e1179456a8d73acc7e2822b202d51a6103820b1f55519e347918ea8cb16b40f4529d89a24a72603c53b180d4e2e3d7884aa41706ec0d8510189a2482a603c2a10626496c25b873724fe4e2c3b3946503aa301c1af849728ce09048805467862605dc1ac546585420c4c1825453851a514aa31c4510ab5518675b822b2031517e0e289fea8bb16c40f3545b83b21ff636687fca8b33f0475782312061515e11b8f9ea8ab01140f2545383820d62603c31324b612dc39b877d24fe4e2c3b380df180d440618987370efa440418440df8a721b7406f9218a1a7434c0cd47fda54a052c41a87fd057d40ae15a8f28a01b3ed474782351fb93ee680e903d044a08a41138fcf21064f6475d4f8d841a3e327d4c4d90bb227ee4fd85529f3b3e747d4902b044a3ee27d4c229045a3ea2801c01b02a13e76806900304663e72a28c08f036602faa27d21902a1513636692c2a89716b40f35449808605420ced3f5215506560ca84f50339170e2e1870c8c6314e431886dd0ec1511e20d84f1059d03560a1919e81a703540698024a88b1af491154438d5a1094352544180921272a1fcb3d0de22cc2a1ec3491eed50ee024804d092d50e62bd85810cd150de2b78668a86b0c6c32290caa793056437884d906464f249cfd39f0aa5493e23286350d59484e26c84452426493aa19c527059d13de3e188270f82150c061837f095e13dc20c543189ba14c42af542f89fa105aa16c83d24a150ae8fe876ea85316a4370539386464e4c0495427a33a08028cfc4df233d0f5e2ea8718836b0884308860b0d5106ce0218047092d059e2eb90a28193058c0648163036a06cc0b383d6a84b49a43bf53d9808a4f62a11c08d01b547263a191c8a84320ec3e8541f831e06caa0ec4b909920f4a9cac46707a115469ca8550a8370e3c067842ea83308cc7d054178d9a3e22a0ac57f0dc94f5637693d483171be492a41638316058c0d854138d9e21faa08c8430aa5503e3318366a81b11cc09852578316495a447c715111e1d4aa05c53b0c821d9aa04c5e100e6501e3c9885aa62f135498b54058c6e1d9a943c4d5250d500e0c882b0a717496c39b87030eca4e2c3b352eb82ce4baa9fec53327f94cd6286850b065e4cd4197877aa80313942388562a5871354961848aa7ff18dc3b153fd88d615829fdc4e508de158a9fcc06d079d4e969d281a8a7ef1b8c7c453f58f9a1e6a64fc6c90d8e327a9f9c63704d14fb69f693f527e640129fac22504623a629f9c22b1d454fb67d593ed1f3d4fc61128233202d4fbe1169034a7db089c74353eb80924fa62d881e8a7cf13cc2a953e58eea4f8e8ff82ce876b0f1c1da84cca7c317142e184cca7bf149424553dda4e6122a9edd07b20b20ad47e453bba7760b3a9ecc5ad04ba07a29ebc6ed0de228b29eac525252d4f4e96391a8a4d71b24396926b0ee14f4638a91b1059d4f3e0618e00a79b002c11053cb88ba1582125c24b22354e36048938ca79313d427990c49d8b087c2c44e6389aa1b1c29592968fbf1f7c3f54e019cc638040788ec4a78f))) (q (q (ReplayFast.packedGroup 6 0x39476d4e1f8dda387c25190ee993f57ac64f8ca6a5bf1c2c96f55f384fe3192af8c279172d57be38483330efd223e378888eabdb0a44a06536786421bb4ab3834109464d9c404505ba0b63c741598fceabd7327c3668d22abd30f8c93455e789ca115c2ad55e58bb21c4a877d0ef0e29578e13f8346abc3436c29055df86424ba2aeec83d26454cfe36486c7183145de40483469a5313748bb4ca19a523284656516386c2458a651c27317f11ce63648ca28c5b1ce4316471b8f321e3a1d1c83d103a1c6c99f83a2a79709fc63745598cbe11749e585590ab5576e9068778abb308947e455d78b4217baaeac1592359574e190831d19a51e3642480550f195746632827b172d573e1368346ab9b1b1c3a755cb864231aaae4c7070f01571e36e92248c7b1b7431e87688c5b1d9c3b286d50c5957162ba95c38b0e1b82ae0c131084a049aadfc0452b014dce2b69372ab7b15cc2c286e09a5332843668d28ab7715cc2bd85f08e1b15ec2c2870d14e556e62b9857b0bdd56de9f085ee99471b1c6514f938af60d842c083631f254a5e26a9296ab6b0234ad9c05d01ad5036040940cab6336cc6b982b31b9d56be2ec8f82ab5b09c48264e5b8bba01bc72d55ab8d221de2ad4c56f0aee17c2ad3c04903d556961e485f6ab470124a3255a1811a035aacfc6b10dc215b4386559d83f207ec033919cab37092c3b3515d87164572acccb931bd1565e0e881d504bd56561918c2caaeb175c84a455f865655d42af55938ce217645d5527b89aa49eaac8c5ad03d5563e2b7857f0dc156360618418ab171bc43768bb8ab1315bc2bf86deab0f1c243bf44b389661482ac2c6bd2539560e10e830aab0316c40f5526b8dda49aaabfc38f086955f61a68f76aaf71cdc3b35579870e4572abbc32b219555d625b932caae7017c0414ca18d8e1b2465054158ade5052ab8c341235a201c28091dd250155be272845723c11f163e281a6a1e30c8470f84a321e155b64378273171555ae13d8275171555a61398346aacf0c848d6850123d9387e3768321068a49e44028501113533de87b91fd034a140497f4c8d991a1b243638c84991b32343668cf694e70d8423e84cc816f29cc2ee8e1e816302c405b8024a5c3138c0a692e0aacb15bc2bb85f4aa7f056c0a0553ba896079c2d88760a55f12d4957526f810254fca9d48dd80ba00ec04148db89aa49ba468c8db11ba009203cc8d311a2009203bc077000201e2389c71309421c6aab1c8f111e60092ab0c15f00fa061297ec45b25f9557e13a833eaabb1c2438182b0a9af074ca6b5495846e5252a46c20b2919556e294939eaab31bc47d453d589b24f52445c6cf1115369e0918da697272e4c5cc5557844e521a94ec52525394fbe11293eea39f06248e755418a925502aaac72d23ed519e2e09466a8c714cca31520b82ba482aaa9c03f03c907760e481dcaaa31adc2bf85790cd21ae43c0474b8a821d2a194c15d06511d4e26e8752a8bf13a4a2f52f58a6a4bd224ac4df0929553e26a91daaa9b191ca178772a767052c9d949f78e5a0c844fb554b8f8a0692aa4c54f088a2114439868caa8f0714a18432983760ca2aa2c7070e0648ac906877ca2bb11ec8ae554380c20ecc1c951dba50a14048ed548f831e152c39e948eaa8311f41b084ef0dfa13327cbcf97129e1b1c4ac553f8af615cc2fa8e350be13e5e36686c91335390626e8531243111c61af83610af615cc27284710be20f32714ce411c5208341098f96aa7b139c849c5330abd424623395269ff70d7c2c2857309c61b8490c4fd9a122410433b90929f27199c21a451f8a3e1d9a72cc9370c8e251a720ce591ff608147ec4e3588e6549a151ce1b1c820a8c7c9820f1c6954ee1af836109da0f4aa9cc7712a6f12b40d155358022007c05f953388da4ee2a98c2ff0a4154be2a4847d06c2546e384951aaa5b1cf4290552b88a64ee2a94c4e3092d4ee61af83632771549e1af83612a4b020427683cea72f11847d74fe986be0d8c29d8635081d3ebe1b18361272d390670d8e411f5e08147f453b586be0d849da55238a4a434c9cc552188da02faa8fc4e1092d5476277847d06c21c04a8dc1610999440688081a2aa3305742665517829614b48d355158dda46ca8e2c45923891d4e29884968d1309dc344474d8e9a13cc3a946898c3a1a226ebc4e9236937465e48b0b06462eba65dccf9064632ea6b7cd6f1bae12146e855138012002c07049419282250c2c453818b8e169c9c0551183ae0754186424b8122092a892c6150b11375602b91249093072c4244d459b7636cc1028d4c9a87350c6a24dc59b76372c1018209041636cc6a695051bc936f66ea8dc50466368a6d5c4d1273d366e2d393909ab348148574d539b36354c1168d589b3708ac11b8dbc9aa335446cd822f1b5537066e0822b1ab9543e2e381fa8d5f1abc10d4d579aae542ea858da2aa1b08441188b8aaa1708c46e255098b8e0b4c0fd5507846e379aa82c5a72a0700fc0f455018f9e1e4c03854ff80e653763c987ce9b4f1a8414f4d498d3a0a7a6a1cd431a92083c6d34d438422350a6e3c3c90105367ea6e81e09a8b367c6a282131b8d53f62e3820090eb165c43a42a58d5e04d415254fb8b8e53e602f8200a9ef18040e64d43842a350a62bc64718ad53d62e681faa77f180c9df54f38c8e) (ReplayFast.packedGroup 6 0x46dc41e881d101a1c6425684a903420eac060806d243534b619083d724a6586c635888103120b542ee84db0a52214441f88411086212c87b91b7107a203438c84ad034203041a3826b1a59220616a88812c36177454f967721e122061eb961b05aa494c54b967b0bba136c4408a9e95834db4405489d868246b49bd880891031bb4440871909e64dba440c6ed1139125602481e485ab5214b3182d52c362a5c440870f05ca0f5c24a853906ea07ac040847b0e1e13b4959814302c2572c5608d8705a62fae70c8f3f040a3d2a560d67117ad220662d95fb18350b56b31961b05aa214441f90f715823514428883f21ee062426c84ed01022fac0d281a304d603040a9812f024e061421b80a1028622026a2d0b5064230d2560c4ed01020584b19818485ab0b546a28ac11c2b3d1c1a04ac1abea2b026a2c31d06422b0216ac4ed010205840c2814305aa35143768e149e8f1364b264e15951646cc54a4d4589b2570c5588af310821494366933685ab59ec7a383452cee59ec1eb849502c2496c0f5870f24de29ac04092e108f605842768d871c2a0b4c16a8d4522b93d1e26c88090a7a20f425694450e293856135826d281a2a0c46580b09b0f361c7a38e14acf70c8454f521ba4360d1ab3cc159063a069ab3bca6b04f62a621bac4ed029e0dd27a3cf3522ae08147a35675a15e2a52b31d663188d302e6059224acc759d4548966313f95936402880b23fa485cb265675a56a2a44428883f21ee42d4613567383ae074c16d567186821bb48f6966f900e46dc94f566d91120d0243cc8790d15494e29a9252acc70c8462656618d7a34a236ac6d52699597e10494d2acb70304866563583ae075418255c390a242bc579534988ce58d290dc26b24354b6e39b929a87af0f5cb2f4ce58a5206240408c0b030933665e0966d190d0f5e38783d70d8e120c9fb43d7842e5214ae18cf1158e136429381892c3e20fc420884321ee46dc41e921d269233cc1eb965919b10f5ea428cf109b2119c04084ed1efe04a421f80c119ca068496d84ad07ad4d26ae18217290a33c456384d92c3e4d2466c8843107a3234b1d8bbea69321048db84ed2cce4d22ae1c70f2b86596c10b9660ab5f1c3c2fb8cdd2b5e2eeaae1c4672b85596eb2d9618ab87467c0a795c2acb7521410b8c3d042e521427196630e1e11b40b0925b2b86596c26d966f0a5e587c420884323ba20f495a87130bba46a45e4566f8d7a1b249138c870286587c42091b726c5589e31c829104d1570e91193952c4e168cae1565bacc6521410b8cdb09b24ad4b2d566382c2496c236870f0a6e3fec23d9485042e598c46a8aa314e2149c3649627158658ec442921728ea2b142a383dd28f6197486d85212ca3506c8a9562789c614dc23d919f06da0204b13814d079e13048b1808f07c25942b36d2a524e65792b35d2e1004959a62d585a92431599e0a19362accb1b24904565b99c646646405349908246dc41f90f70a5e0624040965b030a03049a4482990521f1c0d05663842e2b22b30d659186d597e10b8c42acbb11cc1ea565b88e6487409456598e1e17dc7c196578bae17745e156558aee190ab29c885242e4d9ab28c46706da1022b27c46d0261490e1a19243033534b6696819aac9b4f9c97f5357a6ae10229e5d3cb141d592e278819aac930c74b23c15924f159168d78c32a1f711ac87d564388da102aaeed5dd068159068d78c2cac7f443c310561d88da04b2b00c59303c14ede26a93b6aadb13a4b00556b84fe0d0a437c86f2ada55ac4f555ff814a066aa0bc275068d45d630e874c86eb0dd48ba81b32876013a2acc5590cbe1174284850b085a131c3bc4d2d814204b210bc2171a5a30829b3c4d92c3d34b6aff8d2ca4f714ac93d4d2dac3a308c10bd6171a5a0c8410b936713fa2a729b3c3211ef21bb457b818906823ddc9b391ed100e0b9c27991b724c63db2696c70f2c3a585c10b8d352c7e1b8ca0b8d2cac7f138c5818851275e210c0a1883d233e489c5f18d1b0d7a58ee2ee8712a72b0db40409394842f1c3c364961d0676585c7c486e32bfe14dcac793731eee365c6ca8319044658ec26c961f23822104421884b0e561cc48ee883d101a1d3438a8713068e163434086ef0c42217c3ee8839042e193c7ad8f8705ea4a3c337563d84f20d1ab1dd5cb2ae158e625d8520ac6f0db41e85299a4460db40408467253158d605d8130ac67050c9d7563184fe030caa547b3a2a61ecab17c4510ab958b68968262874b0e94421562b811a04c2b14d209161a0d02b12c6e30a36142c9b583772c49589e28d850b24460db49b596258b52101ab11d2b505c9588627e84f12501587e2938552ac3b0cecb0dd2b52c331c3c17253d189b24f42950c83d0e25221e9508886ac2f14cca4e56158bae3dc2b09c80d106955c63648341101220f4991957109ea46b2991c4a326455776aee91aca2ef0e8c13f9176ac231084266537b895a4dea8c0c49723024892b07c8731129583623986acac173da470c820f1e7d582613f8a02ac0f29ac13c89b6abbb202425195dcac0b490c1a343a38bae136c41e83a309524942b01c27b068d580623a8562abf7135436695faabff1bb4190872d23d957f61908c22abf7062444855f98d9a3082afbc31b068957d626c93c49c3f0c8470f50ef82be457276dcea91c86)) (q (ReplayFast.packedGroup 6 0x57868d683410a024eb69d688069137226c4024773a1ee47f43b987750a0254da9f3c5b10dcd14f61908805101614f48fe921727ce129aaebc2351d0d570e3679174ab5f20fc2aa557f8b521b9aaa4c72d0ea15516240847f0561516e3ba84a92a99511e1c6842e9e6f0f74abf4ce599ca3cdc66e4ce5888a3392862c6f9218951162709226a8231d1c32c9410a837006400f836101ae10ba955c82321ee030c0d381a509564aaaa08c54707ba114cb1c86e8a81b17ac2f28588868b0c741a253dd87c2027a9cdc47d27354f5622582a6a76328bc2208cd6a6df4dbc517844b19b94e762e58668a72b3e9c7ee822f1d1d4dee223843914614dbe223844514694d1e29391a8a68b11fc37242a9855254fa9a1c3dd08614c3e3208768a60343443a852bd8a4a121a950c3dd2c7210d294cc61d0ea14a3e30e9076a4e70f74229840ca4c309cc13c8b8aa4bb0f749ce488188f6151c1ee84530cba2202929c547251d493622080c3243b208c87b850109fa4d1a7e9c379092d19b62a383dd08a6197433686330c520f5a68fc0c3268932166428d1e9efb204c42b4d1f88824d0a643c0c3190d33663229300990f4d0c642c4ab0839214e30e82770d191afe35f8852977b1b1c3884ac587ba113c9b24ac38a8e19741eb49799a22467c68f4881a8f6578240fc45307ba19742a38387261e0f5c319836f0cd90f5e2c490db24990eb60619346832f1f0c87b8827107e511a070c3d705aa521429d819701c201b41d68c87103e05e4a428bc10bba2b244408cf111ab1b3495292730e252206a428bc10bba14ec2719227092e1af41b2925306fe339c1ee90bf26dd207ea428bc10bba25e44bd806d017602cc08b80ff15922fa493881d90ffa33c4271814d244e125c35e836507de494c1be837f19b10eb638782e501c205e440f83ad01c201fc036819709b60e541eb853b05aa1c3c44085f72cae3f4c22288d51586436461d4ac3958a29c246acc85215e48744218455103a4af4641488182c201fc2368635217e4ee4205851d07c20dec2ba92710552050240fc88101c2045c1d68197072a0b5438785f72cae3f4c2228f7c875b1c3c17280e102f20f5c16a819701c2138c23d806d09b614ec91384970d7a0d7c1b28bbd158642fcb2b871324a6220c1be881f075a10dc2228f37081a25f42a3862b11a942fe29d925c958703840cb84db072a0b543878117110217dcb2b8ac3254214a4a084bbd86ca136c1ee90bf24a617745388bbd0a520e9621c83a528e9494e26d871321da0ea285fc3df07ba143c1af847b06fa0dfc4b888d49103065c26d80a124c22202070d48501c250327e9cacb191243646794f37888a494a070c2d5032e03849b74ac5958e1b349cc91b12c752b0e05d80b914e22b2c5518be903ca11140ec8fd281c31c3c17283d70c6a11b40cb84db0a760b5407081890a52154c41f884321ee208c41e8ac30252103406083d907ba0684a4084ad2a8a2ef2561c0e10a52065c26d8ac281c30f5c23693b90c6a065c1ca853b05aa067c44081290816103489685150a1e0f741f083df01c2002400b806500c623541bd85a514e2177472248d582c2138c1bb84cd0e0a42fa440c3d708da4ee40cb853b05aa02ec05980b9154623545388be903ca076439e8f37158a151c1ee941b004a454c4404f3788723cda930c1890a52434c2a9521d872a3df49ab844508720f746744cd9885e339a561c553108246dc0c4921c93f7175caa44197ac322b0c4fd948505aa065c6438cfb19e21b3466c8ac8832f4dec04084ed02c206140a18467158627ec16a84d924c206242948553107e210442190f7236e20f40cb80a1025203040d084ad288a3ea45df90d9174549865518acb158e4f745384ce5887e335a561c70f05ca27eca4282d502c24dec04084ed030a050c5618ce517d24ad493092991782516c678529989da1364ae15261a7aa2b22672c0bb2bd92b0e2768161010206140a1948505aa321c642852527622a8a4fdc9fb09c61c3c94c89fb05aa56ba4fdc70f05ca0b541eb853b08da18d40b0925b256a575c37684e3290a27ec2ea939519b61364561852924c127ee16a83d70a7611b431a816124b6138ca4289fb0102488c1b692e10d7a0f3c203871307c221f48b191b712f2339446a49fb85aa0f5c29d846d0c6a058492d92b52bae1bb4a428cdb09b227ec56155d789c62614671808106da4b841e7840707c2458a924c4bf02be4922ae5c38d0999436686c90ae93f714a44fd55458bba1c629eacac715a22a8c36693d4a4c3154c4208843236e20f493085392a89570e2948553108246dc6725545acce48929eec4d90a4a1b349ee95e4a88b322446d8cf293e717644f9540d85aa30f28fcc73723f14dee16a8c368c631cdc31892b2a6df0e54b2c53378d7a4e3a959d5450ef5494e21c8ce8a4373cfc1018f4aa2bb47b4b378340a173470caeb90b90ec13d1e11b8f649a5b11146964e378de249426c3c445054d34b641f947297a3200c3ed48818902148216acd2d1b0e220416a8e370bae52145e84e3785aa0e543878e371b0f34b41eb925311022e5a696c70f110234b4b1192b7173d351619083409a5b29ac440c2d5072a1c3c2ee8e3705aa136c2ee888103122274696832107ae494cb0d8c6b086e22040c482d50bba136c2948851107e2104421884b21ee) (q (ReplayFast.packedGroup 6 0x18048a8570f8c0202240568b73a232073259bcb73166d5c360eb81d5061d5c2e0ae81ae835313dc0d4570984fe28325bac26d173121be4378be916ea2f0c13b89e696eb09bc1388a34967b2dcc59e4b37966e2cfa04cc09901b52dce5ba8b870d9e2dca5bac6c90d9a2dd2b2ace7101ca3842afcc39f22192cde3638b36aa371524a8d512f82be44ba69bcd371e5d367e11b85991b3d3e6e1178f9aa7e315b4b2a4d379e9a08ac7384c8d991a342467a86cf191501861db8061072532866508d3719561b3c693533fa67e57e4630539d899a18349ce524982b649225f8cbf127df4fbc5fc9617037a2c640e28a8317d246bc95a8be6a7df585c0e28be9037a2c64541918509322fda8c2c32103121cb48f684ad23593f162f985f10e0246127d5c119020606ba7cfcf9f27e24fbc8024f9f9f563f141148f9ea37f1a5c8df57078a76023a196c32b0659560e01291532b05196632c9364a74b0dfc21e80c327494df603d808102e64df2958c52d25615c16221849eae0706e4859570189de1bf40ae854b037a5274283850b0a1a13349a88609035d5bfe0de8562adfb06040b884cca99700aca65916f21555bee1269552a2af455cace56f98b3208dca4956f782ba06f4972562f8a6658ba94cc52f253100f601e8150adeb0d241a8903c95832b041a1536d89424db2b79c6bd10b95bc697b8588addf11449a156ed8df20c7c8ae531380d207f28dfd1bf0e7e4d42444d691107d14f6402853d111247f42509312add741dc7e496e9845a4062b73c73d062a1d9ab72c3210ee648bab71d21710a15b863198588874b135c1bf83a48f0b0d743c256df85061fb43c394baa2a3454410c512588fa11fc28a851722495b762d2837aa99b1804a6656db87360d9a2b1c4e90ac5113633a8415089912e625c82d703fd5b6615982b71e79455e16b9156adaf200c32856cd811253daa70c639081507fe0ff820100ce133282bc2b90aad3ede1e296cc83bf53840ef4d4984aa352278cc0130016020a78acf331ebe080c7a24eff9e2a3bfc7e382b71f6d3c5682b8f15056a3c6282bc2b90566415ab6acf691d9a039c73f56d38cee53b2b68c67529d90f1e39383c70bed00163ed87e503e600140e656cf837e5002b66c5a50be95b2e0e1949c80fb13b48b1802500fa0f3a197c32f06595b2602e9422ad8f0714a4e56c582be06e406681aea5f70204276853706da467c2338375079e05348b180b325f5459e1169166ad871a742fb56c1840a083c7f556bf9dea0acc7b656bd9f923c6c1599058ad77393c1cf906a8e3b168c38e86e0ad735ae413c827d187d5ae6505827b14095ade00a801b01b55ad633d8681214d52b6004801502a252b2977c18925de15529a4c1c101020a349a456b3a36e21042aa56b1a25a07ac2d383d2ad5f1364978538ba71603e2b56cb9704da2fc2b55c335031e4cb486584cb260606dab54c591073e01dca448366ab23564413281e4ad4f05e45f556a5807e564e2d381eaa5e7120423d81508ebf1d7c9794babab262eac2ee8c92ad475a8c8268679208d5a8e33e867b21295a86029802901ca01cab4fc58d0b720e8433f85e0ad3b1644b418848ad371104b2c5699a54a052c41a87bb0329575e00580da9e933d24aeb4d8b831e1d0c9149303061522663dd889923510c9e5f88bf5064e2c626c4cd891b161482b4bc1d91e655a56aa28dcc91371cb4190818924f20d0c256889aad2713641535691904647f420d566182865982b47c4e30a6e4602b46c65f26a5547e373951f0dc15a2e12181e4ad130844a495639810e02aa7a4d6391e9208c47595639846e08cc75155d79f8a575c7a45315a33a4df21d6c82321ee0eb292fc5390e6e1d82642c47b08fe1b9a254c33b01c1106e20e841b09524c523bbc5a10be912ae220849f107e3214b1c41a7834e069425584ad09fe140420f925f0eed5a1e3a18778ad0b1c8c2d193730be95a0e3ea881306cd43562cb90d4ad0300a42c6967f873e0d9ab3ec24728c94dbe071936f19b6112467d52338a721b6491951ab863e46acaaa567b863a05643de416b88ea05aab3bc27f240b48149e351d38942474a5f2c60b22e50c9e5f284d9064e2fdc9b386c9108620f49049676864f2a0c19384d9065a2fe4aad9676864f0ca458c832706562f9c9e48bf8acef0b745f3566f8a52154ab33d15324a5598e36391c0894f0c8425352dba41e4b6a253d1fd21ee129a643c4650bda18d4351449f904643dc64341978f86065c413849f083958e62aa82a709e258e2b2cc5270aa959362209329a55620fc994511d8db6138488e5561862647ea9efc4d127bd0aa60c882a8a57b134495e534d8e0a4d3246ec0ff11b952b62769560a69f110c9a7545188f65142923c4d3248d435601990d493ef149c4fb5491a95a524227bc43d09ed43d687a9222ac331aac1fa86a48c2b0f7c30a558d8db2488a99cc27d0bb603ec1d580c106fa12a499c84348ed30c8432387728cdb0f7439e95110c6a114ca08866d0ed216bc56150c582b24312994c0c30882586415384f509e2127c0d293292b1958e62518828ac6710dc94e4c8589ea1552414c0c31052106a3c0c0c3088258642aa831b107e1e0487b88230c8a3212b11c31d1861586e93295ae894f06940d38501094d51ce2239472ac3311042aa92ab107d57b62f383890799) (ReplayFast.packedGroup 6 0x523cbd89235128d065e29481890882030c0cb849f1ea55ece06d9292ab7713b41af83612b755ec62c085850af615cc4a057af8d8e07147c457ad880e102405d8642a3a347443a857ab933a1b1c4d7499993321b1c4d457a99cb23b2abd3c441087e230abd2c4e506be0d8423195bbab760f32bd1c6c712613e068d78c2e9d933e0476486470186231aa1cd43913fd5e867ee8ebf04564092bcfc93f01c223b2bcec0c31ddd39de9ab847588ea39dabcdd019207208a483b54e188da02eca704ffb8a6e3feabccc47d06c2138ca8d579789c614e424b579588ca18e4b8b5439896e50e48ec50fb837e43eabc5c75327d639028cbc74f23ba465a9abc35f00220d8c00f8533248a432423484dd26ae101c31c80bea1a7029486948e7887210fc46c978511c9237ebc588df0a5e14b4473498986be2624a3e898caf17149cbc55793a90a22fabc8c0ab2a6b4464a7b4fe9aa6a3fa2bc7c6cf23c9585e0de9616af1b0c6c903578b8a521494468578982ba5502237c46f27695e1e2739244af0b11cc9da578386be2674a3e89ae91cf0d7c4735781a36e5dfe403834091cf2694a3e899691a30d7c0088023003e0064468947d11cd5df639e939aaef711a49dc418b863e062a9cdc54b031e4e6abbcc5311ff55dde2a284e714e505a6380854b02d229cabbac4d325095dce28b85110999301626b8c048cab3da41058f4a8a3f143428f46538ca615a432a5771849a5172bb7c53924315db6299855aaed314d42ad569d90061f92b40c23d052d1e962fe87a4acb3181c90f55d789ce1ca2ac2c23b2a05555e3009556977b134c2eb8bbc9bdf039c6f7543d82a20024aeb4f1980ba3c6406d434d869a50f2aa8d2172cb14f4635e93d0a943136c8cc545baaa20ac2a26c53b24a550be8fe91b7253e47da444c43f0c8e2222917c64501825bba3b2c6d90ec945be13f831f22de48ba586c6f104fe49445868344a1731cdc85c540586fe10ec323942f26114ef63359052834f110c0d3516fa3fa208c323844328b513ee0c491ac834f0c84323841b0186069a27bd16f293505ae0df816a8353030c0d444af89ee12bc27d9382866f0cdcac353a58a665b1a22fc45f1ced4c56a1d93e8a34b1bc4b3c815909ed44fe89f9314834706249b191a50345457e38084cc860f0c1c18750f98a764ef27b7c6b521593d6622395849eab132c39b96ab031e0cd4b8193070efa0c3c32f96b72ab93d4e0d0883f09460b3a7a7c54929ea567428b93509e830b4ca7a4f2d838605aa3d6c7ad0679220629b888082f705ec0b684cc9de306249424e79829614b4a264e778386158a736c4692205383e0c493a49923136c27b44858b421a3c32142ed85d60bb48b641f5890a07d411797690446324479991091edd324679f9137221239da5d3c5b90bc2528487c47a58cea16ec20a80c70ca2200c3d2448583ea08bcbb482231eee121479f8bff226e39e23f9c4e3243112167bb81f5045e08a4bb484851e5e44dc73844859eee07d4242822f044644dc0f296fb03ce00246f7856d03fa0a947364485aed23cfa152c39f005a5a720fad4051ea63244bb48f2d04465d9c7ac8597072a07940f38009001a012401f856d0ae2169c7788e0f1eaa12148af881122621fcc0fa8f59174e08347a0820105820b341528f4e974f488c5d34e6f9cde215a8afc03722bd5016bb48f2d2463013411192309cdf204cb3f4c91aed23cb41118c9117fe3d52648d7691e5a088c24a976d1c1e5da4796822322123d4c1cf8ef128aa39bcb40881122620794006945d03ce3d642b88485192207d615b8f4f05620b041668f4100aa16e410681f49923324429b9404acff00b4b3f576daed23cb4bb5c2232aa5528e10385b900ae528ab8ec5b900ae5c72357c1350d5d46260469188aed308b47ad57678446517203ac8190f2a01d2bb2c4851ef55d8e2dc971caec3131c394575f8e521c0437d82b09a930d446a4575d93721b244e4575baeb639bc1128e6aaeb708c41138f2c9ea3089c7a857599cfe3da41138f5aaeaf5d5c11a822f1e995d5e7ab82271ec95d567388e7b045239bab25c0c30312029413980f90f4e1ea41d691b72c9551060e180e08f87442424d477386421dca20dc7c7114e1f0c41380c30c8e106a1b4c59f06d2198e33181dca80b0134a204317862e5012ba9c1c702ba4c1a9ccd2eb099906a60ac86f9064606a220ec37f087a1072444c88927315d461ec948098071bf4601574f831249e41a184ad100a201c8fe91b7253e1dc2ba6c529014a09cc9c557338a765ccaba5c53908f61b64a3e91430ec15d2637e932cae8f0c543b25745887a4be2ba1c6fd265d5d0629c852093ef06244fb573f8db25c52b9ed0f726fd5cee0e191e2ae73063c0ae81b903615cde4368650ae6b05740dc92e4ae671904b73573183120c840cd87b121ee47f49bf84ad25cd4e2e9c58554ae5f030407395f7036d5cb635e93468f5b1eb4405572b8ada17043738728ae5313ac1ea5727884a19aab92c5b12b4d59fe2c8967eae47063c3a1833506155c8689887dd21f215a410c571f898212d426484bb27c20ee42f9571d83e652842ef55c983f653d4ae4571b8c6e5b9ab8cc33524fd5c5e29b836d080d4a5e3769296ae2b50c40bb8d288d73551485686b90a415c4e9f6825f17d14a5e3669296802f005c00e80daae23))))) (q (q (q (ReplayFast.packedGroup 6 0x5a2cb6c4317919a24bc03c816901c20b7429f847909aa0c5c1bf847112d21bc40ac8837105a4a944ac4471af5e01e218bc4d503122634942894c854f175c85240e180f20384153847112562454189873d0e1e16142b9863728d60c5a238c0e104463fa2153c0e12ef60a9a20dc5352e350b562749768854f01e40b482a7126a0d7c16a895b11d243649d7899d02865e5a16ac3211c290a9e95a893502d223d403c40e18e7a05a403c892f054e106c238832d01c2267c4bf88e505aa14a446197a70f024ca4384831d185d0386238832d08360a9c0b48079125e0384254897b11ae22fc26c84ab01864bc432281592bde2572254c471065a106c0b482a700f21604070892f0af622cc22186692bde24d4994831d124511c649b892f00f205a420d88cd128e24d4323870f09b259bc255883f104647f4a0288b324de24b220dc2a70b0215ec20d866508e212a40b4819f00f224bc00f801928be261c32380e101b222fc0618eca8953517c4bf44718b0215ec3328169033e01e4497801f003211c425480d91186030cbd4447182d20cec2c0857b0cca067c03c892f003e006407080d921920cec070870f2b723b242eb8991034e230220dd439054f05a403c892f0e1a0a9c482841b256a24d4238896711a6510445b844314e511c603c8169054e241449a88ff030e1c3c378831d21621f0487b883d100a25b4472956b24a222b423888d892db05a48d7890492975e644ab95fb132d106e4a582a7133e2394482853502d224bc4b6898b2d96106c4618a73ac962626b9993ee92db43244cf494b8b0215ec3328905054e1c340b48079125e252c32389a7219205a40cf80790e1e24bc00f80192b7226442eb944101b2231c0618ee89297252c4d390c90e1e56e40b3899092970c8449a908511fe0bac83c4905854e1c340b48079125e16042bd897f12f624144c386650c8e25fc38790c912da56e40b3490591fe061c95a895d0de20564bc99383219232444b642a7854e1c340b48079128e4ad449588f5abea248a153c70d02d201e426c892f11ea10fc153883f0ed224aa47ac76d12fe2394428883f1cb21dca386c16900f224bc47a84d9120a0704bd382a7107e43dc411870c920b0cb44a34901814a03e247ad45f12691c36bd389371a3e22ca20dc43b087a4d5c461416991da152c03c870f02ba106c0b484e9238e1c320b4c1691269106e20d88ec914314b40a59296904b2094450940482d323b419481689157161401182b11f2e1cf4189830882d323b420d8169115601e42a5870f003e00640ae84e32f661c32455c1690836152c03c870f02ba138c0dc91f10e191f1e29c977c82d305a49cd872b2efa250c498966300f105a6291841b031e01e4497836308fa523c0b489430e5a5e8c8e041698b0a1c3c2b986df130e22ac4ce89af2f5623a40ae8f8902d206e4463446faea6507a20dc335031e4cbc26581b7003e0064b8180da80f301e4476893f11ea24bc20d8901120a261c37e97492d0e1f1cbbb831b0c8a11bc0a98f2d11ae25b470788be920b4e9447a490191ea14cc47a96cb120224bc20d88bf0186006403c801f01b223d449f97870eda24bc2c0857b12fe19943238eec92035b1c47a441b927e23d42a2951d083523fe2a2836308fa14d4a96441b8836248a3e3c93f0b0215ec37e86692d0d06960c481a4883724fc20d89470f8e2332473c52b2f1d1f1e1af85810b0a15ec2b990b50f8e229caaa894128fa24c4a8b891a883724fc47a85810af61bf4b4397870cd10d6e221841a80f301e449a81bd11ce0d6a47bc1bf2475239e03c88e7127d23d603c893491cf06e449a84e72475234629981bf21cd22a6b4895ae8ee30304b9a476b81825a4224fc08107a50e1637e968686b7057400f801906b501e649f849f116624fc24f854d00f20e1417181c6870b24bc03c83850032127c00f80d91d991b0e4688990870b030c4764079893e24bc00f801902ba01e41adc0db25c901e61b1847d291e250cbc48079128d05a626884410aaa212c406884123ba435c41f8823090e4a743a7874d006e140427e87310e5e165ca91972f290210641c2878480f30ca4220854d11be155442091dd107e47f42a584ef02ba29cc375816906be1cb43b8831b2ea603041ad807923ee25dc29b972d243101e61af80110046007c00c807912c214dcb79921886b71cb4220854d11be155441f91fd0ede192c3248647108247741ad80110046007c00c88e700f222a44ae954910ba5d342ca86210d861daa473c4d10e5a153446f8555107e47f48fb88d723b6252a468c4652769127e17097850a9a24bc0088023003e006446f849f11ea239c474807906461be4468872d2776135c7a948d18a9a237c6d588d091eb127cbc2892f0b0215ec47a890111fe25a4a99866511ed2406bc193b312b523de47b88ff83120c8caad855109ae42444c448f786be00440118c2f12d2191ca3e896102a223fc4a448f5893e0624bc28947246e248a24fd785093e24bc0088023003e0064482956311ee0b8c47a48ff82963c9a47bc6f90a9a237c18f909111ee0dfc26b843928ea495441f8901104647f4a99954d11fd5e162bd85810e864d443349785093e5d2418d854d11be24bcaa0815311da23349bf90f7107e51d4496449f83725d0c24f832912553d4e84888d8893f47c4491836308fa) (ReplayFast.packedGroup 6 0x6600c801f01ad109e2a384bb084e14823d2c09701ad1b7e333919b22fd17be3c388628ae7180ca69911f03990c061809530894f00a40798072885b015c216444d92b20e6c885882b089910b604387a4869b57cc50441bbaeb634da0b3c18f27090406330935281f7004407d8453020224d407d85810b0a15ec2b98167037624fc9da892d088e0d3445941bb81f616042c2857b0ae606ec253416781f616042c2857b0ae6129c07d88e9128e040449a8167125600441b08363085a19142a385ef127e4ed44969433107e47f4aaa951d124517be29384d927c64c2a0b3c16701f616042c2857b0ae60d361a684a7a77225021a6c01106c60d8421780d111da03ec4748947085a19140608101126a1cb40dd893f276a24b426b88cd2cde4bc441f84ad285506ee080893501f623a44a3801106c60d84216864509b24c2c45292172cde23320b3c0fb11d2251c008836106c610b43228101126a059c49693b5127e136446c89432c3e47fc98541679166040449a8167088e3dfa0b3c1bb116d040673b80fb802203ec22885330ac2004407d845106be0d8c299840906c2439408081bd116d03ee49b801106c616041b0857b126a03ec0b3892b069a199c4978947085a0304068845b11da24b42538d2c869b004407d85ef01a223b4060893502ce24ac1a68937119a1b7c49f979f10a25abc0878843095a56ec41e925112591b7e008854706be51f4a8e89311236545c49145ef919a24dc07d8167125624d4b8188ed06c600441b092fd125a22d441f90f70a8e11f485a89232a3a546c0c0979e869b03ec008845512d1059e07d801102ce116ca934167926a24b449b844502ce23b407d801106c60d8422a842f119a03044af815905ba248a0b3c0fb00220d8c1b080d108aa10ba07dc97b126e24d407d892d116a210c41e8167128e0b8c49f86ed24a10cbe13b890082cf24240b39789127d059e484897b0af615cc49b88b3126a112c07d892d116a210c42288730dbe1c3c2f7892d126a0cbc4a185271166059c46f89fa82cf0cbc4a180c1069a24d4459892d116a212c3d7844b00220d7c1b18617122a10940b3867701f20284207850d2415059e0b3892c922b185c48a46df925e0cbcbc4893f06c200441b184350c8a24b449b857b0ae61c3c36f49098af615cc49b8935116625ec07d892d116a21144398843089600441b18361003e006406b8435125e191419691cb127e1b7e2f785d70d163fec49f85d7128616142b989310dbe1b1c92380eb1dcd03ee49b88b301f6237e13e890881f724d44598937089600441af8361130624fc275897f0182237c4b6884b0f5e03ec22793f8930724d449b88b3089600441af9693109621143d7887312fe030407c80a1089e2b1466c840a92ff4334008497b926e24d4459892b119a14a4b3b497790962034af1496986c615cc2c0893506be250cbd688cd0a6e24c426891db1235245649a852700220d7c1b18361085e23a406089370c3a2454203840b0176143405088b3116e112c19a938b241625a24b6c555126925a6495893704fe22ca29ec3210a7912e626584b892cf00c46cf4965866a362a4b0c02d2d51257e29492ee8cdb14ec336453f807214fa4aec52f2a910da601c836892b7236496d49598b2e5b6a4abc59922cd253e1189688915b167c456494d845253324a5c2472291252637e95d68d5f0adc35744858c0a121232cc0ff2b690f8e1f186588e3b1ac438e48b786c622da36ac7450da9085e3a48216925f3e4c0084905807e560247fc24f1b3523d629b911c91d33ebc00848e5a72e004246cd52b0021235e89a857722e519b6a95866c91a7110c68f48c38a8e4a82460c0bb2c4d22dea0d8010916b135c6c346d58e0a1b52456c03906d522ae0c495fe905b057492d80c88f8705640d147c180764da23c0c74526991c3601d8091022e02fa2afd45d0f8514fe2cf940f03b912ae2cc90aa895311e49fa96f888f300c407480aa88e308cc11a8e6a862f0acc15b8fe0854f14dc7e9426da12611da0b4d02b1e0903862cc949a818b3e1c7bf86751f0901e62b892d28047021c06291d4802315cc2bd85850b0203844a08169119a0044011892b13ee01e495a894681b309b45fe4079925646bc491402380f205a407088cd0022008c4bd89a5235e25944a589a7064255c44ab4023925e01e40b480e1119a00440cf870f0b0a007c2b980192ef21b7ca2080d90046260c4bb88bf0d8e5e72011d4410e1e5de40118a072bf622d2011d441004646bc387977909d24d5c1538c2f133254bc8e789ac854f51049ab80c30b0a1c3c2b997790dbe13a40d397a52b720a9ca9797ab1ddd0a9e4b0895f0d8e0a9a011c4e908fa0d849ab89a9034e09fc4d7967b2a3625a2008c8cd01c201e400880230b0216142bd8573128211c438795bd1236214442091b706be4364948872d253e0c5c4ce44718e1e26944ab954f1ff6265a18bc4e32209008e18b8169125e55dc32284ab1166472437592b500f2233418b8851108620f442091b70a521364195816903121614011857b003207047bc8715056208047b68f4b24c60b0c4a44317926a00462c280e10ae601e438780112ef21b7a008d0c906be39040b488cd0312038403c80110b0a008c0e282dd062e266c4b09237133a1d0c195855f0a1a22ac4a7815105623bcc93e8f6b061e)) (q (ReplayFast.packedGroup 6 0x3dda693cf8d0496405a689c2dd1a253066630872d18be4a4460c4d1385c6344c1718c2b18c60cb468ecc6118be361c60c4d1386522c9429481891a2630ac9cf92371a55344eab08c2b0a521be49cf93c92726135c69386450c8e344c5628d1ca70f554444b5385a36e4df6420966ea6e31af44c345e38c6a42fc356929b07be178a489c0b312254db61fb8268a6af5aacb915267814a0652861c27f24cd129686184a4a3a31cb48e891f298af315c63b530b89d206f40ae8184884f14cc929409980ca12ec29084270131198e33188ac922f4c2c48b534d8ea60fdc8815329a7b204ac01f9590a62b4fb412f8b8aa61f06d480b530d808a564a985c1d703a23bfa982c2a31f3e2e2a97ece4f1f92084c83952ef9d6e41dc1179018a42341547f0820f1cc13f069088fc0a5cf060c9be52dd9f120ae477a52dba9e2539c09352d79f0a39fc7ad88751ef54b56754900b207e21d482852d3a28a52ba950c0550b72502294bc73d06190d861b183608a131424286809e8cab19547c15015844e40523c6c39f0f194a1681c8e999d3240623d1c0c70f461fba937c5670ca1484680982252061405e80c95d920713f9e25a97609fc74f340f44f0388e2498a749c6a90b821ab2748cfe3044a3f9a1b0c361242200426fdc6cd15e537ce6f9820b041237ea6f9cdf3042a3a4a6fbcdf71d2208347524e99844e3ada466c8cd1d323c0c1138eb29e07405c74cc23504523a6277dcf031df51aee23d9740855b161c3828025055a1aea931cb8b1ed23d2c90d820b17fe3e0a90dd21b1ed1495689b81e5007e049a923d00b0466409291dcfa722f23ed2908c461085d0086007802102a1483600a800902a13eb673d809108e13d1e27191d49e233c447d64e7b83ea3d1c73d8f649eaf1a9423995649e8f07d47ab4e7b844a3cea238cf4708e23cec1188e7a9e8f3cbc7a38e709d2f22dc74b51ff85ba30428fbc3dd0cb9475629c9109262a5dba8e0d315243145e611282291fb9401e11282311d413e6e8e08fb49d4f181434791789d2f3a9c74b82371f353a5e742822d1d2d3eb68038fac827f04fc8b64f039df208a47814935811224d4b7c51cd8036003405f51c1a01608ac754517fa0a240ee11b8ea8a03702947545007a07608b480350038016400a7e6ce8f1f6a089c7d345e38bc646ea788cf111f9a089480d4f1184525062786c5b127213c2e1168f109df33c3478582331df145ce0529698a2cf09ac806823304623afa8a7c56d26092fde5fb914984ee287a89fcf8506aa414288fd1cb065617c489d87070efd44767228207041a382a882c579229d261e39e897b8a764c3a3ebc57103d51bde29c90c68de725ec5c745ff86a23dda2a0c53709c24862281c5950fad129619092e70de61bdc252872d0a8214bc0c491cf1136261cb9887bf23ba140c4ae85ff0b2a08d43eb49878312261a872c53726e1116e22d8668a1635adca1e50938dc64cfc7c450918526593a804c6ed285a20927d8c743061d2dd613a8b749d4f22dc7d8900904563a9a7d0c52b0e5a1bb436391cd276d127e26384b7093d3cd6110861303261482798d7572ea912a611b84a89d733cac79a82c31e613a6e09c81509d133ae474d8fa1045e3a2274dc237045a3a6a75cceb91f9a08ac80d50358a72571a815c4eb0dfa4b5a802c52f25b93fa61a98f6882cf0cd40b34fd380ba10940858f929f5f19cca764fa58b2e00cc1b34f978ce64c327c9c09701b53de6626832116453dae2c9821321551e36106878c9ea70224102822b0ae53cb629d840c8f1b00a43c64f278206508a777cc850e513ba6270837a9dcf30f4765cb271836316c6169517152d3b260fa8e7b1eae08ac79d4e9f8a6e494a746c4e109993a0e29b92d89cef14a4b5981948e830d5c7bb4369873e0da239fc73f0e824834a124e59a6d20024a114e318f62128cb9e4e158072219a707c2dd185d36e62fb907293375c944cd4dab85c2288a4c5c98b1c61265e7a289971ee1369689f82da9b3f5b1496a49af991a26ba6c5c4e9248900661b0801111ca006432f84349b0f136436496532411351e0a192109a835644b894d37a2ae0b6a696c5a50b464862695c4d909a234aa68fc00d0105336629488689923280413f8c1c9317262c7f84a73a4e206124fdc5cb072526be371907a9353138c8c049a789d246024d2c39506d1267e0bb9180933b4eb4af1473b8a5e1cac28591b723ba066439d874e933744b42d8951e93330124ac949978baa083410387291c262414799498d84f22e724c5c2131f1d261e190953725cd260e1a091ed26da202a4bfcdb91b5e08146a5497b973e0c8c582496d81e202ba4b4c0e71ba9257e4af8211041e351a4afcd41042a369249bc203126d251e10594ae926b24d43e4494385a653c223ec47f08fa4e224a0c5bb03e124de1058da48d5f1fd435749358fba53da498c81710ca216ca4585e0925b3df42f0492b8f261fbc14049238b26081c2dc85e09237048c08b8262922b19f414249098b421a6c2f949018b8211fc23e85a1270d23b634988e98c0a19a246fc05301d601ca459c04325e512ce3ad88b2896312c4259444d81da1132216c0e90859233681a8ea3045e401245bc8b7046208d41138fa4916f22dc74682251d3d22de11482331d0522ce2d48c84908b15b42b7866690574004852820d1cc1) (q (ReplayFast.packedGroup 6 0x2ea217fc31924c63c0c3e98f9e80c33b9c19d874326a2197c00884ef0dfa558c394920f265e5d247a0865b0a92509403086930d320bfca2e824d05220fee0e3899685ff09aca1284ef0e521af418d833b07f6071c14a833d100e435c17f8365132e094c20543fb86760a4418c83fb126e36149734937a23a3d121fdc33b063205f497e42ff8a5a4af4246814b1671018677386fd265e0cec3a193510cbe004427795630e52483ca1297491e82196c18d8549160a0184adf9581120a544c17f95ab04b604ac0e383fa85ff3b9c19d874326a2197c00884ef0dfa558c394920f00c216c448295a7225a1524ba4831b0cb63d049978b0505fe23e4a0e81c70309018677386fd265e1d0c9a8865f002213bcab18729241e5094ba48f410cb61524151817d00c211f497389371ec63cbc1038f4280c33b9c0b9817d0dfa4cbc3a193510cbe004427795630e52483ca12865b0a921ab417f806108e6133449b8d7c960b509419d831928ba2c6c151847d02fa4b9c1fdc9371ebd0bfe77386fd265e0cec3a193510cbe004427795630e52483cba48f410cb6195c18d86710a922c6c17f82e905d60fecadf9581225a16c40048c8507265bf447c8b05126e3d847b28e7110ea3d3249bc279139d0fee35680110e8619c42a4826308da071c06e83eb07f60f5c290858b1af235f46c68d5f126e5c7217fc223265e19c42a494cd05fe09a4ac085b1120a0024a898c8507265bf47b88ec71e8a3d7c7098e7501e2523217fc2ff0d5a1d0c2a4846d038e3614982c3eb07f6148258dc33b0632517498287d31e92481c58d5305a60a55960be8f76aac71d0c9a897491e82197c00885e90e461a3c34b8c0305ce0be4a9381e71f3e2e2c7e4903904063fcaa93c261261a0992a66c2612b7e0992956c6fd070a4cbc32b801911d723ac2c4401986c600628efd1df2c3d3b9e77392ad2aa253342418457165138c60c48e30a55b3b9c9569527256a062413f80e30676592414e8c112ad63da2956d52704fe038c19d848308ae0a747b492ad02962c72718d2b11c622242a93d52703124ad419d94852ac60a74b248f69255a052c50955639922545cb0455498ade558aa93c6fd06761d0c3bc848308ae549caa4951d2ada2784ab2845f284715e4a11556dae76478c4e8829d2ad705dc0a58f12aacb13bc37e89e10dce5cac0e18949280217caaa4c4570dfa1d0c3bc952709de1d24aa485790afe558ea318668aa9313bc37e86e72e56252486485f2aa4f15b42b7866908be273aa8ec27b1609534e8648b6688af13bc37e854902ba5c040de96ff24025b3c22b85070a1a13340d783b721624c2a773cee72a3a549caa482e129a630ba915d22b26a155461708c2eaa9b09e45cc554989a214b4b8c8553109620341a393cb23b63242a9bc9e123b62742a95ca03216a273aa93d51d1dce549ca955533a82630caa95c4d10a5a154c425880d2a5649fca98c31b068154b65099413145554ae5009413141d549e2969676aa3b3b9c1a6833b053a3da4956814b183553b64ed8a192a2e289aa70d19d2269534e59494cdaa2e3072773cee70e861bf4bc6877aa95f008c90e45198a3206ba773c33b2e06120c95a8ee6a8d70cec2418ee6a5074a0c3a6543d82961b3c1a39439a00a201a477c14b11dd31f666893b318f950b65a48b3128262d2aa12cb0f162a2c1ca09c14b2825508e2bf8668a2df0c742a84c5d98ba313e62f92b328324ee42749423284a5214503942d164a06f46318c2b22de58bc627542da8324acc9dc9423284a2c94a15c1bd21655096a208a0704fe59ec6155423a77250649599423238e2c92a11d441140e4ad413f8c630642069c62781892dca48bcaa540cd819a01aaa0fc33508dd506e04c84cca8334acc61d540f838255b2a04d62b025d4fe61c4866ea7c7146c28e8308a6f3030c1bf843d26f1465e29786c9232d226629788ab0d922262959d3a527711cfe39f92b28d134a64b078688a777223494c434fa0720d3c83253b98eea316a9d6d20326cd27c63a189f0a73703d42aa53978a524f1a95bc0a504e6490a861d0c3278d46c6285851b08111dd63ba8a949a2706e48f84c198c96140a3bacd13256e1dd25f7c6292dc11dd63ba82e117de4ad460c8c6297df4ad461d8b2518c6317c8f884d910a21bb40dc88431096281c41e880d2ad21c545f78b778d7a261a3bac77516ed34768d8920896ef34742948c3b164a2ddcb819397140d4d7629490d5acee30ba7aac22d20a1261e18a89869a3b3d5468e8c2a9eab30ec5bb973316ea2c925bbcc6318be4ed44fe4b759eaa4cba4adc7dd21a91dd63ba8c3b12b6318c615923518c1256eba18b2491f318e49cd829129c202ec174962c8eeb23e43ba93ad187523e63ba8c3b2e661cf431a8a070a760a5424c953b24c22c946e48fb520a2523c116861320151dd661d97330eea0a5c24c8b751ed206e4592477598765ccc29484990eea5c6447c895a8eeb14ec39e953b08da1cf494d86350e464d74351826b0c8a1dd45bb818f02ba06e40c68fab17f63b223bac347100a202c8fe92170aa612843ba93b5863e30aa9d6ca070a524e5eb3b8c5ca56f344c95b45e388da178a95bd3ad272e30ec95a8c5f256e318a9d6d397187630ac85a90f7107e214462f539785c24e5a9cdd4e1225a23029cbcc3b271346bc6154d2b838e) (ReplayFast.packedGroup 6 0x282260cc31f14051176508841d82ba13bc2a581b92e725cd420e86372e3624dc14885070e3e1c8cb0684cd0c121a9220ec33b0932063c39e91fb0a7618d4174953b1cf63eac764416b8316120c20e815d037a480428681af2dfe11749fd816b21623c6498548e78a0e1454207441d85c2003c718841d18f642bc41f91fd28265554608441d91ce48d461643db887a4be420e83db183138c66358ee718ed32b64a28ca381f60092598cca3142127be1298294831732b40c589ef001e43748808e3105c22cc2718d73b05c238c2880cb2f1846545c1708c34a1bb062c95389eea197506c9494f6181a25cd24f7c9ef195b003c6388c1d163655424f7c9ef001e3d8465682e109a214b47b88b1b27662c7a7b8cb1d273e3042656cc1b164e57446564f61984631ac9d98b2e93df0b840c5800f1ec23dc4857884b101a27bc8659603171d432e857884b101a2c6c95c8b8c93df0c6c18f9739182227bc0a5831526e221fa7b8cc1b16363d961708c2c9ec331ac857884b101a3d0a665c33b063e53ac58f49efa15e212c406852d0ff2557c86189ee8ff30cec18d831f08de280c5f380c108965d323f3c6f92725161e2e590dc84734fbc95392f50a5a332c2c38b41029628643da87f904721af47b082be84734a9c29a87610c2e4fbc0528a190f6e1f9c7b28238999710dc5a6964b08a2332a7b2d1a716823d860ec8b1696634a9cb99827f0a5a326462b8b310296581450c4c5783120c8462b4f4d88860cbc32396910f4d38c639e85351e9a2c6c4e98321195a38c413a86bd2e8e4fba7a6ca13235e27427a2ca21145a545c4f14cd399522dfca8b8cd298ff0c849034b3996722c6c5a448f78a7648821b7c3212e9d0cfe48b840b081a0dbc98c418b867e31bc19f818b11ee003c507827f18ee31fc5968c21195b0c840a5974e98ff31dc8e38c7b98f630ca62bd2b727dd229e22886e8867f062c47b800f067e31c445391851651229e8dc91c7063630bc6568c9123550cfe0c588f70a5a31fc396833f04fe226c8d588a7163a1b3c4ce48a7a372471c18d8cad18210cfe19f89cf18ae280219fd1b9238e3d1418d88a7195a2034648833e98ff0b8463f4f43ac062e7a78ac4cd233a4c4a63fc18b11ee003c508827f1e863c54b3d8c7f114a2ee6403960317713c5678a8b409e8709fc8dc831b0686201c4528c2299330c7c9f78343256e2014280923c9433499c9f748a5829632620c5c2e1001e23dc0c588a518dd239e6688b1b194d2296452800f11ee062c6348a0f11ce14b486148e7863e30ca452c00f11ee062c0078c7683173d0c0c58c2f2aaa46ac4529217215e0d320c5c18b04fe46ac61694131821062e47384d1031654b2473ca1911ce289a7a2d55514053d0e6388ee7148a32a478ac27f28793b9ea098c229d8f0c7c9034e718b4a17ca6c6d555163d32b629686cf23a64e9a47bc2e111ed122e9e9848a994b168492548f791ee30cc00788f718ee31ee6108b1b82965bb247bcb1b18f623dc0c49237239e1b3c60848f78e5a139c8f588f7163d31ee0078c7b18fb46bc61a4c7b965e46e418d8c2302961b3ca1c83409637003c58d82e1029631ecb76953302965bb466888e7185931ee635941318ed315e36791ce96372c6c17085518312315c190855118f627dc63e45518aa248dc6534c57995245bc63f4b1b963a344cb9c973503720c6c068866b163632946178caf295232b258dc31b1f0e315c60d8c112952308a246c31f2951003e58d800f256a1234a8b8c30891b003c246942b165524de18a93fe891b2c6c246800f126e357e9d98b2a926f2c6c0a58d5f001e24dc24690af10fe210435e91b7032a35f60528d79930e2fd249bd703126d357e0078b1b18ce504c6394c998d9e401258dc00f183d2c163678d3292a7254c63649979702147cb3d495384f62e6a49bc00f1419245e31f94b291df59ec5954587863a062495b451fae1231b2246c00f18cd0fee22892d885ff0c543094061866a432a010c335031e0c3a007cee72f0e003a00ecf431ec60834708400f9dce018424180210b0e15d4170833b0e864d44ba4831b09de1bf4296932f05fe1af439186e7001e1a4c00e831504d60cec2968295067a201c8db83fb0142490c0ca818911dd0fee135833d100e435c1fd83652c850fee29692bd091a052c4a9401d8a3e5442007c63503aa1ab400783152999003e0ea81d1001e007424c95211d2d0bfe3a193510dfa1ca43478c0f06761d0c9a886fd0e521a5c347858703aa07442ba865b255a062417f82630142066c3d890f7216a247a17fc1d503a20c647cf891680c33b9c1709749063613bc37e95630e521af403082ff04d638c419e880521ee42d49038c7a85ff3b9cba4831b09de1bf4ab187290d7a0cec3a193510cbe00449078061126e4cbc7a082ff2b56265cac0945d04b6091ca89932907f5265e19d82a302fa18e418c8f14926f38c49038ba885ff01840c48ee706761d0c9a8865f09de1bf4ab187290d7a4cbc170974906361ab421b8e3105fe56fcac0945d0b62569c482951311f2071c0c28153220232649e794ec85ff3b9c19d874326a20b8432f801109de1bf4ab18729241e0184356843703121af499797491e820c6c296935b038e0bfc4cb82e904c6028449b92432a4609e4a7649978e521af41348997014224de0c48e312a46)))) (q (q (ReplayFast.packedGroup 6 0x5ac252890311ca31f22f4c4e10db617a439448f985c205ac252890311ca23e40b58b2f135a2cb4294872d130528fe29e8340935b2c7c18f8b2e91f32d045bf48e585c223943fc8c2d03125d2418d964711f25ab2472d74906360e1432d865711ca2c9c29488eb8682202c90b855309ae2c8c81586d30db623aa481c16b094a26b417089031f0246bc48f8b8f25f6580c51f8c269207290c17088c52a3a0d1c402880b23fa485c45a8b2d1b1a2b0c48192fa918b2e144628b8295872da491a8b4494872ca4596951d15861af4521974906360d0c4038b3f81aa401259cc14f054d2b0e9118a4394865d22522c30528060c2a521c31b16460d0451fd203116926b60b58b2705c2590222bc77508ad26ae9b181a3236e128c9be47f9831214a4ba4831b2cd9115e1708b71235e33320b5c16b254e05ac00781bd23de318417084570ff2318a4c7d5e3185d2516b5b90ba918b48d461747f9a46a30aa303c1bd23dd10660de943085fb14bc8f2416b85fa05ac00784190e7a13bc0ae89450c0e11ec29c86d9118a30b44c887f9185d25e636c929a8ff314a450190c3130e1fe2462c18f0a962312303c607128b2c6c9dc472b863e2ce41a146c383b23a1220cc2fd02d6003c9dc89790e5610641708c3288331cac20c82e1123d10664a2872b01f60574170853711ea138423d818f0a96302c5be84cd06fa1064613922307121b4c36144198a6e13842a5844719b2210442591b723ba203442e86bd1852511420c81432e5e06524a2c9450e57063c91a898f063e14a423d96ed23d60d040a1872b1016485c4348555088214dc929919f1a1d263e91a8a0e92f33d9491a8c68928b0b8450148d18d3241ba463c52924091296007877509490bf60b5800f11a20bf44c8815d2576231c29489450a721f1c39e971912f259dc4c749918db22c1a4c7c4e108f6063c2a589ab11ea02645be84cc92f314a40ae8143067611bc972831b02ea0d04403880b236e485c0ca855501d203cc7024945ae322842463d71918d5231638090ca8d8711ec47a853721b65bc217ec00f02d626b44688a4502ba2314ba184e1031e152c17e80c1118e10dc22384410d863164440898f0bda4cf2463c53711ea138423d8c7701f625144408b7d18b213341be841885fb234429b88f502ba14a4ba1818f067611bc972831b0682202c90b88690aaa10dc22082fd07ba4334a08898f13222b0a17ec9791a2205d417e48c58a525d0c270847b031e152c52788c5118e23d429b888102ba2df452184cd06fa2cfc0608419086e10e451f9223233e0db41ba83890da6053403e90db17de312e04790e4883314a42aa883f0832210259fd743031e231c46288811486057419d846f25ca0c6c1a0880b242e1554a3a8437167e28fa5bec6ff2472436c97b441990461cec20c4b3f8bda467c1b6817507a12916ba18c6a935b003c0b588d1031e152c59f815d148a31ac294815d09c211ec0c7854b11ea14dc5be9677135a26ac6054b7d8a5259dc69d8d212d36212c406963d17b91cee23d84ff07b21cec2904a4589c211ec52288c5118e14a447a853716fa302e929874721b648e4ae54b7d94922914521843f0aaa212c406960313d92cfe37e9229066a063c3a1970d0676507c270847b0a960574bc484cd1613172c304853721e92346ba18c6282d723440b5800f16124ee259cc805285e201a58dd2bb02865bb2584c33b16124aeca3e804b0a9611ec0c7873d0a7214843e3815d03725b140a6912d031a00948a183ef03aa5444764831509312c2658485290372344c8d0831b1636260c3968c32963748d437c8529068245744058143242e2fb42a984d718952c260dc91a106360d0440291fd219e555463448918a1a061c605460785c230aa1b9c373093512960078c5a82d723440b5448d8a96063c39e974a85fb17b4b1b416b801e05740dc818d09de152cb81816b1b2a23d429b925b03d6063c68997352e725b14ace8cad029a4b84a9f8497288a042407f82e705fa0be48a194cd1e0508e623395ec834b181c321416b8eea3492007c00f047205aa0c5c3212e62226c073827f094a06920b5c00f02d6307c58d8b2b031605ac8e38c30883b4fbc1398c9884730c840c4816b183e5e04958418b82d6062c11c8d5f02d6307a11cc18b215e21048db816b0472344c60f8a0d0296504c8eb819518e61af46be441b86422caa11cc16b1862062c763800e831705ac633400f82d6003c63a416b83165e1c11c818b02d6106c20e8c7f04711076170946a88370b84246841b083a2244a354b078e7a4a6a448c52d06761344857884b101a573c24c89370d7a475c0a58f7088370b8420d448d85c22c2458d8b06883b2cfc58d8b4a88371d24a16848d167108e60b5818b001e107439e82e11122334cb9d841b1e8a498411c4891883a2cbc0c484d10e7a308c44885518d7a4a6a20ec2e12f0e334c2a8841d171115465be855119a52df666a951719691546a09855096832df491a8b48883b504c5a0416b8316003c0b582e1083a3b9c78c90af1096203471892069e333b9c20e80e30676308c0a5873d0c6a5ccc94d82950d7a1c8cb1986ac9dcf0b8420e92a706763b9caf88c7b1836052c19e8807236e0654052973309313b9e9538c6a9c630c7cb1e8b8e98f70c7c616445d84f22e7a20ec45d254e10741708c19240e) (ReplayFast.packedGroup 6 0x275c8fe95e7266227620ccc1bd0386066415586db04fe192c59646db93c228ac9e5967a8c9759ec61942ab8676003c38782aa88af175c26d83a883331d0c007870f2ef214c426e854508f62ce40cc919f06da488c231814d02ea0f3cae2838b0f66458a0ccc45704fe0cec007870f055606f40cc81431a521af413f800f068e202441e87130bae309c8d78b22833314bc007870f068e201c40491b7200a20f40cc86c9031250fc9288b3488af0cec007870f055606f40e18a03235e273a155c53109ba151423d83330e12115c155899e874b0e8c4124375a2125e2a007c00f0749005e274924518b9003e3258375001e005c07181350db6265a1bac135001e005c13f88ee85fb030c29781892bc6201440383ad243a46dc39d899d0d7a224200bc2fd026a283487d801685fb0dd48d7800f801e0bf228fc52f03120c848e7872d0d7a34a40a191a288370534154418ba36e47740cc96610e99003e09a800f18be005c8e38135083624ec49f801709ba2cac36d8c6d0316147c50695ef0c8a1b7462a9705100a578a36ec74309ba11eca8d8b390cb9147ea428016831704d4639852f127a24e463a818b0a3d1b6e73680168a3f005c09a94830a3e226c526465d884e0e3c8a9464b8832005a20dc135001e317c3de8017254e13749228135002e254c20d8343100a31b4595876903125b94aa5922f18a9192631a85e988ca1cacb8b4503a4ae1b6a19ec46d22250bee2a3870b2b95005e17d833d0a5204d400b87c7083628fa1fdc2ab08ad0cf609a8b2b002f0e9429b8017031e11ec19e813507f6494c1ee947b08a6504439e87450cba3fec49d858887f704d462a401787f60bec29487c70bd24a4c0608d1302c20e94271833d0ce204d420984410022005c2aa974d11522104324864b23ba307c09a893d12724a4c0c7854b08f614dc2818c730e7a1b54a478d7901320f7c36e90c08a07257428191a887f717a468983fa8f8f17a43dec135256a31d2281c6c50a051cae1f0919f06da11940a6807c8c63063c3a183352e1a1f1c318441f86fa191420f46db82ba06e40c68a72874b04d40078c5e867b04d463683a50db60bec19e81350a521cac20d83430a7a2caa395c13512a51b6e2f482fb026a344c28f88c7141918660bb91f08bd304d42a0c33b05c9115e0b08d3687f704d450643a587f604d495a84570a520e9222bc13516f646bc66743fb866a1d0c0c7970d02ba4c1cb818549001e04d462e84e308f60fec29c87c70a420264a8d84cd0e060bfcaae90ad128a40d4af442ff8e86008417f816687f704d40078c5d265e1c0cb4783a782ee42ca1d2c3750312588cb364375826a2caa19ec13518e90bf609a8c3085f704d4633421b8dfa17a4369821a826b0dd4bc3813484371bf43a195da82d709fc508413585c204d20a9d0db060e162209ac375074a05ac09a8153185e42d487b8805063a14c4b658a0b2a9a0cf20a9d1af02a6086c17d827f05fa069c273836f02864aeca318cc885fb5cfc66a42fb8a625b2cb9f8a2a843712946194153a35e054c8c28c3482a7062429886fd2e921d0c3bc91032d960c6c501827f2c621ef40a990e9084230a209acb29163e04d4b9f8b2c826b04d429884e70e920bec35e82fd04365b2c457421b8a5e14c4af1899d100a201c404850109fa208c8db91dd200a20740cd874d0286028430b8753233e0d9410d8b6885f714bc3a485310a8a34a4720814306ca5214457827f0e560db456195e3100a201c4048823236e477440e8891032a4a7c39d80a10ea2185c10dc21b07f62dba10dc44906fe4be420b80e50ce60e9a09ac4a5165a5c5435e85310e865d2418d96cb0a5e5dfc8db91dd200a1d343a7861d0c321404397819b02861d4c881853108f6139c2a2946307ce14840a187530a6211ec2a2830105d60bec06e8ee120b240640438135039a1f843fa821b225a5af21d2c2e1001e4e240b5800f16490dd61ba83a5132205ac0078456874b0b841d244e19eba3d9c15a8f2e874b05ac1ba800f074a13842a092bb02861b6c19089aa8db7129495d81430db630bc9b191b717711b6e29492bb0286469a2a0c54116362c7a2a0c4a5165d138625292bb028659045a496ed16fd1296a3e92bb0db2138423d85490dfa4d4c92f872902da43848ac43a58eea3b2a1bac2e1094a05ac00783750a820e943fc88e50db659144fb8c3490d346dc8ee874f26c61af48de4541ac820e9659387750a5213bc45888af11d623cc5a588f1169a21a441f8841104646dc8ee91a90d7a489c91185411122050c5618365110206640ca8447168e13fc97c80e5074921a6434969b168a23145a348eb8a5222c44758b89063e5bb41a081431016467c90b886916cd23ae29488b1246a2cba462c5ed06da4712457c8af13a522c61c297490cae196c18d801911d50dd6007816b094a4ee41ba88c5116123968d78a2d13ee28aa462c529116a1b6c86a48b5a35e280a458c16b094a003c9dc8375185a0d34b3d4375964e14a41ba88c51162274c5a68ccb218522c62949677115f278c91a89e086eb2c9c1ba85292cee2ca21bac7430dfa1524593852913ba0dd441f90f72a550dd629b88af116211ec2aa88b5087e275c4ec90ef06ea599a36dc529031242d43df91b7033643dc41f939b2cf5129617088f9094a1b6c4fb96448db7461463444a591f2)) (q (ReplayFast.packedGroup 6 0x63c0ae854b08f6138c29c80990a42133417f86eb0e061c5485693108db70c949ae87c710962034421883d001e136490495e30d7a261c5f94325ae061f1c421883d001e136437b90b30f8e212c40686db131d059e19a9703064a2dd492083150cbe4cbc0b389452ab90c9619290b28def280c9048a010d92283a192c7c7108620f442091dd001e14a426c819f0db624846198c11123a4a0444892590d921cc439783250dde1c4c3a688010b1a213a36dc7c7108620f400784d924121af499f84e302ee489a0b5c34d0db61f1c425880d033e0d1c438816a8db71b6c0ccc1992e711b6e00787c7109620341a386db108620f426c8b31062a18dc61a8c230de248248d986bd0dee318a438c0e310691b6e3e38843107a003c26c8c351846599463b434d869a150695a83a6869b005c1a6970318d511a632f894522e10e9e00b8c6a869b005c616801708d20d341a38809107a201c00786f10a8231949288c471836003c3788017262e316c1d3919e8a83005c0078c0d1a62494468a8ca9002e34c409a800f262e313c2a097331a69150600786c9167d11a62348017185a05741a0831b260e03048d0800f002e1bc46358a091836005c49980fb031e003c98b8c5b0c6231a4364854110f621f441191dd167e588462388812e8a31422a0c00f002e4c5c62d925909b6311c0bb919e8a3f57c45044469802e30b400b800f0de231ac2348c690c62316c98b8c1a88d3005c00786f1101220f49db8c5b1836202441e8807002e003c3649665167e136c62342fd88da18d435342bd862a18dc37b41998636224200bc00f067611a4a20887108d2062400782bd002e066409a8c0118ba14b462b8321130e1af4aee42bd857a147c95a8a10857b147c36d867108d20af417e451f8a824ad428f45418db611a413f967b0a81221e9228cae8db713a415e92451839140621d84198bae1062234c017254e14020b5c16b18e1005e36d8017230a11a2245c4d50d8e122a438c2bd140111d613d8474906b0d045088b2f06365ce236dc0170a3e4ad436d47bb8c3a4a0c38246dba35e150615e8c108a3f0af46114017802e11a615e8c20802f005c2348501857a2c72234c00f0d8e066409a846888eb221caf2441d8de21072234c1bd27ed10764438714802f066409a8016857b066409a82bd1136005a15ec00f033204d415e8469083a313c46a93170bae176437884750a0206f40e189e3256a274a280c5351bae27b48758bcc88eb003c234841d026a066462793170de223542eb84d502960af423a94852a6d11d623a81bd1a2650aca008cc688eb471ca15847488d30af400781990dda4c5ca428a06883b107429a84e9057a4a9cb65976908d2277223aca4f27ae398a20ec41d057a066400781350a3e14b4952928710621404449928113c211d45c1451f940e11d462e441da38e0d0e09a8540857b003c0cc8135057a313caf1961325490af6071800f033204d400b84d50a5a052c36692a5250e0af441a8831030e1404150880d0f76224c9408a1906861cf418a953106110d0e27486e3068649145c1434389d206f4b7b962f21623bca0ccc1990686107220cc6470d1621c441191fd280906660cc851f256a003c19d84190db6510450846dba56a2cba0ccd0c90a3e4ad40cc86db18990bf617e8a128a3f003c19d841d288222d420e819904fe59ec36d90c9184d107620c9485139e066420c86db21922c8a17ecc912cf50666864819909ba491420c83431651066626e9245033230bc95a8c708333137492294850832147c0cc841d068627720ccc51f063e066426e92450832261c35e82fd24ca47a217ec00f05fa2d8a28fc19909ba106492288f9236a05dc28f48f9a35e2e1228fc19909ba4914a42841906765ccc9a691af27de0a6c4ee851f203523ce762830a8db7112436d482d837220b2478c20529951d163a28b3c867b02cc19e48ef8b1a3eba475c3511fd123961168934889b00b422644a9810e12a22afc4950abd11e611b8478918f19e485e48c597fa003a25cc4bf097122c6106969e80431d0c01048af80563daa3e0c0ff0f8122ae01689589153164c4a7489babf6003a448c9fd001d20969598ac68ff3138c59c43e388b20f8a3e3c851001d04d638781348cb7196c32b865f002216223ded3530cae196cb4680112375044608892768f6713149244479810e11e23b4c59329451d163878b368e7716dc7cb47058a5e22aa36ed3af001d192e700965501d637ba0ccc1992861147e13f8b2889f71ad44d4445d88ba0d1a20ec31f001e1bb420e84f323d90a9e29885450ea634a4153837726e6563c1b7c19307c20f5a153c53109ba151423d8d29134e0a9c38286b502ca369217ec4db2c510aae0738e04833339b40de819905560bf469d8b8306870c84007967106821cec27d42fd855606640de8b290a3e31c2155c199055630bc8d781bd165106668818463037a066417e81c3141e192c8818437031209fc00786dd06420dbc1a192790e77050c40484a31a5220f499b46dd8db6346a325d103086e1b6ca6942fd8332440c21b81bd0386137432586dd28c6432428f853109ba151436d82fd1a211b7686481c3037a0664007864b0a5e440c21b8b1d0d921b6c4ce872d16d11b6e007853109ba45da325c5310c96147c508464b8a5e003c4e889e30d9246648d484db111a) (q (ReplayFast.packedGroup 6 0x134c1bf864709120e7c9a747398c0e003c39c8b3316b62d4c39693a706861284269888d169e47f43b786452f0e2d5c3238ac516a11ce6a429787037a139c299962f0aba10dc39c4607801e181c5904739837a057411183190f76029400796f71cb21ce23ddc00f147228c451a872d26824eea298c0d90a621ac239cc773110d14c639c85310f762172443c66b1d691eee00781bd03862ccc5ac89d522e62d4a39cc5310446003c18c8c8d0dc63dd400781bd16662d645ad954f16a514c6a1884e90446003c0de81c316b227540528531001e275460090c928c62d5c5a78b5104ee1402298c00f16b22ccc298831916b614bc39681670d921d3c18d88970f7206540cd8143030e13ec4d48d290d660c22358c0d9113a1ac463545e98ff217a2358c15705c6517c27495470d6232d465994850e7228843dd88868d63517caa386e3256607140a58361116a1ac44629485149d2316a428a4d14924a9496395c28d634acca0782dd0d6122d611180e3014a3bcc73e91cd28911ea60c480c3065e1e9c3d483ad236e13c4aff489d82ae0ca459742a78e8240e206ccbf1113a036415382dd18d60c44aca88a5aafa419227dc4e309f64892451c189113649943d8929e913b0664153c989054d226e19190c49123322ca208a1490e34a1c6204861801e30e242ec4e913fd20d60078c36901b432466e42a781b20a9c09a93ee874f1bb41d346b1949a4f5c98b42a785fe2034170880d02ae1504297800f1b160a9c62e814b274e122c26990c919bd0a9e007853128625b2c15383fb146d0a9ea1884e90312003ca3190c9054e33ac1ad8d02854f5de4007816729420c6c0bb896b054d0fee23d84e90a8a14c40b3831b02ee26a469486b107f5209e65f9441144520360ab8801801e2004621435b86b6191c9c188d3095a209c451932490030624007923718491f1e19181668ee730fc3238c38874b10dc26e846308a20e9236ec3dd2e2d0e9651783a514611b0e86d88f28b1f003c61d4541801e310a28fc5d72585128e0078c3e81b303645f8445da33e020a1d3c4db0bae465a1b0c6cf0d9a34f21a1c6cf10b90bfe0078c12842f003c62040d9842e03641948b26842f03640ccc00f1879059e364816682d75a9472741678a5e49b20abc00f188905569a588a5113d036606c8135862207147bb40d9ac2e003c590402f84063f2200bd1092c85003e1a192b5005e04d400795fd1121003e09a8343005e2244190800f256a0552007c01706864ad401787c7108246dc29481350312066c05086dd0286003c425880d068e09ac44883211136318c5cf84e30a72036424b8bf9225a0c549f94017826a005c1a192b5005e22441908155805e1f1c425880d1e8631c200bc343256a04d4017800f0f8e212c406834704d62244421883d108247740b3801706420cec63b82170d92071c3a687130c2e17545cf960d2c763de209ac15506864ad4017800f0f8e212c40683471082435c9528157108620f426c8167026a05ac62e85390e7a2cbc594938f04ea1af4ba38b1882d7055c007802f0f8e212c406834704d6210486b92a5108620f48db883f23fa13640b38b2f164a1bb49c784e30a721c6435e92250baa0bfc0a18b19253e55a43b789cf0c8a0bf20abc167163a0d0c95a802f001e13640b3815723322cb20abc167165d05560b38b1c805f06640b583610642062400786ed002e47b41a0956722ba577427987350e66201440384a302aa055c0a186bd0ee633dc8db889d0b6e066c2c7802f010e211c1d3889b12aa25443c443a7932626543c44361864246140c4800f002e329c44d96712bba348c0a186bd24e90cc608c811503090af681682b31f69067e040965c8333005c0b38b2682d715040b380172c822c9a0b3c167033e066468982bd171a05ac50042bd801e1f1c421883d09b24e3c35e884b101a1bb419d931723320d1c15e89e5140e283cb5c853905fe218215ec52902d659dc4c69261172a0af45cc41998f8e212c4068199066238341a3827314050cc61988c1911210cc600787c7108620f426c938f0d7a14a43768891063e2f9c6089317233259dc9da8c33057a30ba17fc3150c6e431a0cfc167033e0d0c689854b002e117450480a50446003c376833b18364c5c1a38c5b100e138c8ee82ff0e7a14e48ea8295172e5144361419f833e059a192c01101a20d84497419f833e005c1a18d131411067e0cf833b064a126400b80e3001e1bb40ae854b031e4a4c39e831506620c2460d931718b611ec271853901320b442664325802e038c28f8347100e477417fc017001e306c63486c910b9067e0cf973317e1067e00b8c7b0682003c00b8c7b100a47f49748c6882cf059c1d387c7109620340cf82ff01c65c0c41a42ff85fe1f1c425880d064a505c50543258f8e212c406956885ff1f1c425880d04460cec19282fe8def180c02a86db8b7607cc5e8864e8853496cb3543a7874e5c0c1d38167256a0cd419d801704461b6ca0f8061265e5aac25e870300420ac44a28429291d1b6e18c935688bb09cc504434d8a6e5142192c743031e2dd419a83192d560c2a0b5c2791189059e1a68167256a05ac6898a1085ff2cc41a3416b8f8e212c406845c82cf0d340b58167064a0cecb818017283e1f1c421883d1082435c00784d9026a1b6c17f8c5d254a280217fc7432e06) (ReplayFast.packedGroup 6 0x3b844a687d3203124f67e490390466041421293ef08ed24ee81c90771f921664119802b041e12ac3e8878b2da641e43e7881707ee41acb3f90730b8224e43c982610d123b8407594e2927319c434a86210bfa41e249ac1751e3524ce0868f76925f1a5444c444d889a41aa000c5930b72248c42a885722621f2c0f9800121552486390891d82e61332481ce4f20d65aec016859111be501ca6048fd97ca3b8247dc2d9099923e61b380371e3523ce01d81171b8d235633f906e91a716e42f0883b0009231633994be912b225431047bb80521eec38d88de916f521c80c48b58b5a0944a8148a584764c0a451d1351dc12286079910c8217042c041489d87320d9a44dd0190112530a44cc5c12589067675b8029207203c47e48f8d041e167c0ce80ae912b180480c48878732221a448c0af221e5b42443c591221921c62c695f88e730224043873920312176a37906e90a7047c7bb41c383865002418c41515c9209e12892fc901b3d4c7f948019c9e3f2497e82050b42492c7f947c7840e41ca2e1c6b70b8507fe39081fe8f77021c07280a68f6f527c7f947ab84964f6480b47a7859a4f6a2dfc27504e630bc18e89dc80b716fc02d81f28e9708348394739a92e3b82358c6f92acd1a2621290de8c0f574c6808323197914b61028b8a8a3f5aec83944f1951e122e13f89b6891353cc54f43fb8416080c104907302d63f221d3c9b7074b030c549437594c629942eb8a5a869f53447f943438d021634bb141a98ae215fc32141a59df63be41128f0a832b08c4799416784460a6a0aad669034903e61048f9881b303e460d819505c606a40ca80f90d6203640aa82dd0446059c7a3834282cf059c1a1d2b31142319a0b3cc670a720ca439e83132ac2059c1a1834f2b36405a1a7c34b07f50d0e29c847b06260d0c1d38eb68687558439e83290a72059c18983fa82cf1fe423d88fb11fa2de458792fb033209c45b0850116d505560ca82dd069e1ac407c819503520ca41d2848902aa4acc06c82230a6e4bec1a183750a3e3ef40ec8bd502ce2f4a1bac53708f6088c1a590171bbe0dd21a7c6b101f206540d48329074a12240aa92b3069e11ec06c82230a6e4bec1a1834906a2122c278851f8646334466794a1198913c67e7903d1bc23ee411982f705ea45b4841448b9d763a3c19181d9176512264b189a10f8e268a0aac52d0296122437c931706460554699448999a2122c667434f8d6203e40ca8329074a0364111847b0a6e0d3c1a183a707f7565483243a786960284111950b27da0dd63098300869f1ac407c819503520ca41d280d9044614dc1a18349069e0c8c6688ccf12c6466497d84db19890d3e7e782312de906a60ca82dd06ea06a40ca80f90d6203641899561069e0e9c513434f891230bc13b9595069e3dda1d3c32311490dd60ca82e306e90e9607c8b2686eb065407c83750652276a1bac0f91836036435880f9032a06a4052853b04460e945bd86ed262e4acc189873d09c60d0c58781d91b460d3474341a986ea03e450480f918d2036407c86b1035203e459383a5865206521bac2e303290d0e27181c5a21247020d4cc671132306a0ccc45507ba59449294195833203e635880d901f2517c0ca82e3068607142749485259658bc0d48375192e32748048cb086eb1cb494c888d112e47f43dc8705143a4c8450b41a9838a13a4b1792cb248a52141a181891956324c50d8c9b09b606a4707434386860714274962f259652141ba83a5149629048048a3c874b071427485330aba10dcb1784890f520b746644375838a4b2ca42852f0e5a187494c91d1112e1ee438282dd0e5a28a41d38a24868713a49229485141613a492284891c1d0656a2f9547038a13a411185332a7a5214965962f0aba10dc0ca8343074a0ca41ba4343832a13a49228329167506560e284e90a66157421b962f259654f4959852d029606541a183290e8a2e1c5b386ed0a3d0d0e0a593a706861d2c269888d16ca34340ae9340832b071427492cb248a54f40ca814b0a5a4e9c24584d31a2d0e965fb8cb1192e140464e437593a21cb494c889510e61a24429864716da175c5af419586522e0a07cc6b101b206541fd80f925ea10dc273800f2f0e520c228973f06ea322450a8c8301863d321bac00f06ea0e94503814b114636aa1d2c00f09121ea41708cb886eb003c51a84892aa103e61fd80f91802003c6098c5d0312003c43840f981f20b5626e948281f30fec60080f91802003c51a800f146e14d41d282d481f313744ff80a501f23adc6a3934c81f3088c1ba84dd0a8a003c39e834d09e203e426e9463146e28d451890c9145e459c28044f18eb639041fa82d481f3029426e854504461cf41a680f904ee0a7c75440f9814a1374a31873d03121514007880d19d2030c21e84f10f621edc1d687ab07b203e435d82f5116d13c606180a5031257fc27883ad0f4e459c07c44898312499444d87b109e657fa1fdc48907f514c609d944889130b8440043fba90a088c18c800f135e13a4bb68533293a088c18c83750ff20fec7e480a51d6e0ff405f907701225ba21fdc189001e224451b8a39246e0fec41341958d62036400785310c0e1ce48f192f52e7606f421b89d516662d4c052852d029606543d887b50f6e208c41887ab10e65e1c5ab827701fa118c2288b4f16a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x393c7e4856b1fe60814535456ba0ee05ac7e4822d203208dc75b8599044641e42b5907325fa19cc2c08ee103b60fdc83793430d4620c20edce4f03b641aa2c0ceb7012208842bb91348ad705ac1119077045a406411b8eb7012201d411085810aee15bc0ea90791bb6377c8bd950f1dc2203c0fe81651e6e01a47e286a120de1054549416ba0f241dc2fe807502d641cc2db867311de217c43187dd1072442c2b586631c9e166c80c917d298619447708089082601747938eb68b37561411d85b10b6641ec835859b092a3c6a331c56b20f223bc432879d10c6442c42f91312cfe41ac33188491fe5198e03a9115221240641278eb7011200a4056456ba0f223bc432879d10c61f3442f87dd00ea3f244578e4f0ad640648be8ee10c9e16f475b464f806245822dec05d1e4e2b1446e456b91de218c3e68fc9115e393c42f913100ea15ac7f982072df252ec75b8ee1047e1f022b5cfc9115e393c03a919529ce134c75b80312c020b340bc96bc89a708fc9d1416ba0ee134c0b5807511fe3adc01485bd04762ffa269d07720f201d47e484d31c9e15a475b80310ad616f6b8790188b2b54d4056456b9f9201d483c907709a6393c2b48eb7006236dc7f9856b1dc2021c21680ad20de1e6c35095a50f9a1c8c0bc907b20ae3c6a2b5c10900ba3e4c5628083263e1a84ad282e3053915a67e485990bfa376c6ef84f7203215a4770917d0fca1e2c0c196d10c4241bc33888f32b4a1c8489745698b32017446e88f3072a0f14837906b0acf5b4401c881506cd13de08a803b21c5134e7e4859920f2134c75b84f71fe63f24015859900ea376c6ef917b0b8e3b840fe950f010e0394034806712ce224483786a11f8a168c3d344d38b3241e426990190ace3fcc27bc055040a16ec27b81f28acf00ac2cc917b1dc245f43f087e50f9a442c3c581e12da2255c837874907ee41ac45683670d9e0e54b42907a89a701d411f8a8280eb559403a43ab820e3dda1cbd12d20d50a16073948c80b341dc83983f700b20a1411187d32f350a162c690390d0253447f9820b0b720a1480c831f848a1f4a02cd06b20ee41cc81c8dd91bba41e41d58ff309a6082c0e585b70bfa0d742c686810e7623bc1ce839710be218c3c59131107215ac42c87f1128207cc32786f50e66177c141831f00b24ddc97f43ab822e00fc83b805f01060e541d584d384461c34bcd43ab8b1a23bc431910b02f223e2085c05d02150b161e4892e850b18049e0800483df1a0c0778dd5050a44e4a45405b9f9200e483b9039046616642ea85651fe6080c255853f0cc61f243e884d322621e2cb69907900b609845c5405b886e01b46ec8ddd1fa63b8402b94b900b607bc2de83ab103620dc16382c520ca0be482c456580be23ca0cec029010e5a8438d80a880eb40e40ce80750aca088c9ec85671d3101c63c880708acf182c2d68fe28acb01d40ce8e4f2072159c83780f727b23adc01480af0f361e5c3c887dd0b2a159483982150742129c3dd80550f6e3b822b2c19d00ea40e4727856727b23adc014906f01ee02bc3cd87870f2e1f742ca85652032521c2b486b51fe6015410481f28d6b1a3c2e08605293e45642ced0cd0cd1159603a819d2072393c2b393d91d6e00a483780f7015e1e5c3ee85950d1e1e8412393031dc204ac2b28053010e3fcc9f7820913f21eec21c80c68b2b3adc83c889b20f240e4727906f01ee091c5f28ee102564d0c20a89f48acf0fd41fe906b1d6e00b407880af0f361e5c3c3910b0f221f74b3f90730ace3fcc02a82092cbe41e42ca9019290e15a40f9456787fa3adc1fa906b0b8e24241ca83670ace521c603901880eb0674727903920ee01d475b8029046a03c4057879b0f2e1e7c3ce88590f221f743c587ef2aae40642ce906f08161a0ca4586b520e6163410a94c88d6b0134ac9459d846a0d7c83c80f10b2a41cc34082150509165607880290d2a17043448ee100a615947f9820900e115962e085a725c643342f9435fada6165c2ca906b20f60134ac04075a0ee067481c807504465e6c3e99079221241ac2cb8e4f1b3641cc10a81dbad7659fc7be88c480eb2a0c81c8e4f00ea41bc07b80bb136d01d683b819d1c9e40e41fb906b0b2e01d46cd90730d020854b5d89312cfd01d61fb906b0b2e06747279039048a4064300807520e61a048a3967e80eb067405d90391c9e076c83c83f720d626dc727802d0b2e40e40758ee1293e3fcc02a820906be0e5403a836686bf24bc0ce41db87ee41ac2cb96d310be218c89887dd2216597cb3f8ff320e6171c6cd824520322534451419d9c9e40e47e4802b041e24e447e8eb71f1a0674078906b015e0fd42d5879b0f2e1e7483787cd0f0e1f743f788a92936076c83985650ace167483d835f0d6a41e424288b71bb64c0ca488ee129723fca35ac0f112290d7e1fa906f06be40e447e8eb701e23e347e4820f2b2e190448a90790b82245c35a96bd0e46464247ed0391f92083c01583fd080641bc835859f073614fc1b38223202e20643ca88df11f924e672790391f92083c0159077046612ac3e7879d127225b475b4939a07241dc7e482331c9e00ac10784ab0f961fac49c906f0d0652f249cd03920ee3f242cc82331c9e00ac10784ab0fa21e2cb6990790f9e205c3e487dd07ee41ac1b3967f072a41cc49c893b127a) (ReplayFast.packedGroup 6 0x4064115864f27ea526a088c00707fa3adc1fc803d0c0a01d43498ddb1bbe0904a4b911b1e6a3b8404d873d2cb20672057c06d007a001c03a85cd11da0f74057949903f902be03a8007007a1734476869307fa48b42278eb71dc232940ce40ad8c42443c21a40078ca2001c83980af1fe601d401e907700723adc01480ad1dc2021c0728111015102b603a803d20ee001c83980391d6e00a405688a5203210d4088c79b0f0e2122057c075007a41dc003907300723adc056949f222a3b8480c808b01ca21c41cb40ad800e41cc01e8fc9015a4bf4103834e815b01d401e9077000e41cc01c8eb7006208dcb7c87cf0f3a193c05680af2032021c770811120de03cc32841118d32044434497270b924cba01cc0391f921646022824f03c905ae1fb8051854a41aa016c06d0b9a527c0fe91091dc2014483596bb2cfe00b440c879500e6038c07688d1053100e60e490190c0208b401c8e4f29a23fcc10394d11fe616e40e49019045a18042c691511dc20174793842520de19fc31088630f9a12ac01a86f48073163445787cf0fa2205c3c5967f0c4241ac33f83f720dd001e83b803d00ea1a5c2e0816b1fe600e475b8007258a16f403a803d0b4e160480c822f06bb02240148594800f0d7403a803d02d63fcc01c8eb70d2e41dc7e48237040a393c003901904ce180432787970fba086477081090531001e0b58ff306ba3f241028e4f00ea00f401c8eb7006241dc11b85c10d2e437c2c88ee1219a015c04385f3015a16943cd800720d5164686f83dd2336042402e8689012e0a7406b840d06ae4cd21aec075007a05ac7f980391d6e170434b907706ba3f242d392c50b0240642c885bd9c9e0b141e2840a8b230154014836f0f3610d22c0c23b0c223f8a21ac089045e02b21b7c39522161e447d284a720d60ef4837435d80ea00f40b58ff300723adc2e0869720ee08dc01896f90f9e1e7432780af015a406404390df1dc21094741906f081603cca3c8e4e8073170434b907711fe3f240e490190c0208b41ae82051c9e10d47708057011608643f0836f000f00e40034435822a1a5c02e88dd0cb2459414e88f31e4e0f1490583dd0a1a101a1aec8ff1f92072480c822d0b821a5c1ae8ee12e421f2407081dd1c9e0dbe83583c51ce10d7634b810303bf0a740e7c3570bfd072630884d282d700f42e080750d2e376c6ef94f503fa01a40338fc50ade2114334870907ba52641e38f14828f16dc72783fd080641bc83596bb0cf21644496967e807b051c839807502d600f445a8e4f04a24f648848eb720d65aec39c8591221a2284071906f0d3e0a620a3c07502d600f41288bfe807b05ac83c80751f9200f41b79073039e3fcc0a38ee1292e40641158eb707fa100c21a906f20d6205c33c839910b6248a0a3cfc906de41cc0e78ff3040e164c0e4816b20f201d402b94bb0faa1e6440984351d6e1ce4018819d0152077c074906f1eee0fd4835835d115a1e0c0a38934886b164c1fe840320de41ac01c889c839f41e41b790730b6e3f242c9803d02d601d40e7901904563adc1fe840320de41ac33c803907320d9c40888171072216c46385e11dc216f497e41cf86de41cc01e8fc90b0205ac83c80751bb6377ca4b8ee10496446c3098eb7010a026c018819d29d2539c2e882c1086a198c83780e9110e1054054906b0f36450c53a87f50606076482c81cf0deb05e478d46638d3e048c14c419da0e6393c97e80e5033a0e84b5d83f520dd0dbe01e8fc90b0205ac83c80750d3a0dbc7f98663203208ac75b83fd080641bc83586b503c3078472746b58b3e00e4102805507365a0ca5a466380ea05ac7e48581007a0dbc7f9869d20f2525c77080570cc63adc39c80310d6a02a43cd87970f0e1e84a5d80c7040a104c20a8e4f20de048c1e48da7078e0d5c13646b581ca03a4727906f1eee0d5c6d34663849605aa1b7c5a10d3a41e46ed8ddf22f6171c9258ee1072a2b14008836f203208ac0458eb707fa100c837906b082a00e42cf836710221e843318e4f2e3e53ec0b08fc48cc7014c07680c686df460c2e381d30b421a74305921f29ae543c8dd8780807b3f2401e907306de40640b585cf0ca3559472745cf915e1f3c3ce88170c9e59fc2b5436f9f9200f483985930b0205ac83c8075292e3b841b78ff3040e52ec3ea87cb03ba524c2b5d06b08063ada1b7cfc920e6164c6ed8ddf0496446c75b8013010a00c4056879b0f9a42ac97e81fd03f204ce2e782d703063c5201ecfc90b0205ac83c80750d3a00f480c8603171604cc7f982051c9e078475b87390ad5078608a8298826705ac2d080750d3a41e48bd924b1dc20e548be87e10fc6442c3ce864f1d6e100c83580390b3e0d9a01ec07502d63f2483c94971dc20dbc6db8ff300ae13dc75b8739006202b43cd87970f42001c83583f520de105407480c6800f442c3e681c906ba167c456800703c2120c0998147007a3c6a1b7c16b1f92160403a869d0c16487c29d81d50b42377c7278b8b040a20047f98ac50b8e00441b7911a8b0305ac83c80750446095c1208eb720321ce4301856b96e6193a0b5c07520ee05ac111856b0b02406411695531f911606111955320ee3f2411b84f71d6d15ae0b5822320f241dc2b58581203208bca2a8eb68b03393c83b8075222a3fcc5ff90730b1a083488481da8ad7)) (q (ReplayFast.packedGroup 6 0x17047db906b2d4a2e2c7e482690a7e0e5446e428da0ee40e40ed8b8b0ce2001c00786a920f20f24b6f8ee10216237401f82688007076c5c5867100aa044483c869520de03dc14587ed0fd21f343c887dd01c23f24242839506de01cc75b8003048a53dc80c41db844608d41198eb71b363f2205fc3fb2071013611180be806b54fc9384017806a41dc7f98eb703b6005c026852d1f921894146910928de102a296c007001e08dc01896f917161f3c146879317862f042968e4f0212048c77084a920dd14b6071805500e6111442e404d83be005e003800f006a3adc83b804d05220a4c5f48237002e3f22026c6710ad21c3c0ed8007001e00d475b8ff320ee16447e4804d0a5a41cc2dc858d0bbe215c42688130b3620544f3459b8b1a001c052859b11291646338870f000e003c11b8783171641cc14786a10bda2f044f3906f088e2eea2b4c1db000e003c01a8eb71fe641dc2b485cf03be1d045e1878f1c9e164409188d520e51e3e01480e3000e003c5e2881b07961e3c3cc88131f4a41ac88482230476406404480aa8b9f15a40ed8007001e00d475b8ff320ee3f2411b96f917161f3c3c9881901c60a345e2881b0b9e0f2e02a83ca9037001c00783952cae36e240cc1df0ad3076c01a8eb720ee15a47e488190522005a40cd077006a3adc0ed85691f925594026c6711d6e3fcc83b80071c9e00a402690730b1a18941478b8b22120294b5d92a08c4b001c0078b90809b3adc3508625009a102a312c007001e1a842d3906f03d203cc14789e68ad319c4003800f046e5be42cc8b8b0fa20a3c3c58bc1178a5254312873125222e8a0edd0771fe600d475b81db0ca2081410680291f9241cc2d38f770ad2038c092810d20de3b84043842d20f2160480c822f2f2120461ab829c83b700d47f981db1022194240ac28f2aa5204610690730d4244b420545cf90a6393a2c8c5a72b4a173c2fb958520de41e41e290190cea21d483545698e820a72296c671000e003c7f986a10d2e169ca82906f20f25614111828f0b7617f480c8089039a281461e87e508825b5a0edcff303b63f22218c1e703ca15bc9e642998a1645020f0c50b266500e62869358806b00e401a81c9047e41dc83c81e102060474770906f0c26105433a843118a5078611f8298806b00e401a8103023a045483b8ff320323b848378e4f03c20a342968fc911fe4424839858d041a19fcb5d8ba68a5b08b429641e19fe6001c00781151c9e15a47e4824f03c115a61028b9089572f0c0078a7a806b00e483b9019039e00d2152c2051c9d07867f988ff221241cc83582a503c100d67f98007014209ac14f8223049e3f2401a81db840a194201ac00f17862f044f3852908964e2c73b9721006a1f2425540398072072411f80071fe641e400781db020604741498ee120de184c20a84311871076e0e4907920ee024411f93ab017e3f24023803b0b3241ac727820503b641cc35086b520dd00e62c885690d2e41dc01c9072901f13acb9491e127f115a63a0800720ee3fcc80c8fc920f2003c1168b91040a081c727856920e5200661e87f5801e2a5a3f8c0671f891f5695a94f48f77045401d95728f4f1e9c83483a11c911e9e1cc839b1c9919be2e686110d3253d40fe8f41059a4ad49f194990cdd1e560fd81f90ada00240f447838b72164c2ef942129251cce4c58733040e083471047819d9e08b476a47339f8639341028ff08e3711ec74646f587f21524ac3877f096e567222cc8dd08b25b22331d589229e19ba0bfc0ed1db105be0bf816f0999193e2788a988b2b581c54741ff8b2a07fa082c1050d5917fe29b8d2c8ba315e42e4972a8b9f169c89d45bd8a964e622cfd2eb036d104695a84108b2b03dc0788eae890b17042d385f4807b00f472580ef1c050e9e1d38a52886b229c25a946287f312f428b8778879700a403941ff9bf203d472b41dd83ba37e40738e0283bb03ac0788e64833b020c277912e8223449cb2f40af8b8e1c9c0ff40a9846641c203ac599220e038201ec0f701d63b72016c0f710cd007e0758866800f01d401e8007003e22d412885ad1c9e2ffc839802d041a07a47f98009299d00b603a803d000e007c1288bff20e622d472793d91d6e1ce4014802d1fe6015405783f520de03cc1d080a90e3601ca057c075007a001c00f8251116a393c5ff9073005a01447f9401f807a01d400386931bb6377c7e4801f010a393ca688ff3040e41cc2d0971f22b2519c1e58920810b3f24302869300da081497e88011fe617048bd859c803f3f24003803d00ea007c727811120de021480c80af1d6e00c4115864f0f361f3485581dd0b2641ac83983c522b102be12b81150d260a62042c007007a01d46ed8ddf0482525c125911b015e3b8475b80850a760ffc074848520d6221c8394111800e00f403a8ddb1bbe0fd41fe83f920d63adc05790190456193c9fa81dc815f181434982411e6a1cf43a188450c85007e7e4803d00ea001c349806d015e3fcc02a811120de007c80c819d1d6e08ac32785cf0f3641cc3c885a10b82129c1a7c3950be5067602a802b0d26100c12b906b0b3e0e6c1b388190f2a01cc0718f7706ae0a6a00fc007007a01d46ed8ddf03aa0904a4b824b2236184c7708eb7003e026c0ce85a10b824c9c242411180da3f2400383f507fa41ac75b859f0222) (q (ReplayFast.packedGroup 6 0x3f2483b8103207208cc02c800105062e2c134828d207208cc2cc801f20f219dc5cc428da0ee40e42cc8233003e41e433b8007001e0a32141c2831f9240e46ef8ddb041e0c12141cfc920ee166481c8233003e001c0078be9050609a200fc007001e1734a4f836f1dc253a43388e4f041e00ac00f4283a0ee40e41198599000e003c83c867705062f0c146c6a50d5245ec1fb85651dc241ac72780eb1c290a0e16290388207000402c81030cde0dba081c741020504ce11b8eb68207001c0078b9120f2000483b8ddf1bb6040c33886730cea41cc83785c72a1e0f1c25c82828207000483c90771bbe376c08192fd29d204cca7341039bbe376c2e3917b1b6e543c25c8ee11c9e0b6478a80050e4e1a848c5844d20dd016683b8ddf1bb6000402c867102060a3481c868108c241ca146c10300b219c483b8ddf1bb6000423090730cfe41bc3a0946f0539040e02c8671203241dc0008fc9045a040c81c82610d061a048379073000e003c5f48b8b041e393ca7d82df2b490a0e16c8f1482071d0480c90771f9208b402c8671000e003c5f4826701760a7202cd019000e003c83b8001051a40e4bcd8103293e3b844a680590fba41cc3f48283042a1942081c28d20ee040c81c979b000e003c83c805920e616341fd82830fd62134b6943fba072377c6ed8001042a0c1672780ef80be05cc16e8183284d0166000830500b2377c6ed846080b30a34bcd9039060a4064003800f20ee0004242826507f6527c770894d0fba1fa414380ef01d641bc727869500b1121681c90770c0244248358597090a527c77090ff12991216884906b20ee1a946cd88751d6d11862d383ab8756543a182d077203200047e4822d051a40e41308b8b058b083c1088304851b1d04081d019000e003c83b800102060a3481c979b17d20994230949f1dc225343ee87e9050e03ac0778e4f20de0b1402c4461800e003c146979b17d20fec5e190391eee05f472782152a4e41ca1fdd5270d490c168398db71c9d0a36000828d0b9a07ec7a08304851b040c80c800108c23b840028007001e41dc1fd8eb7045e2fa4148828d0ca11186a788943060b0b3418243fb91fe093c351811d0529040e83b90190c02001c00780011f9208b45f48261020617341fd92b503f5040e003800f203241dc7e4822d17d2098413385990c020004081862087f73f246ef8ddb0b9a53440fd8e4f00ea4bf434b88450755040e83c9077045a217c43187dd0f9a45f4770810322f60a7483986a308b222bc727410ba93e1f540958461294d00f601e810b1c7d0f2e2e385a70bea0b84a7d43ab8b8e36d403487f086df17343ea919a851b03940164285ad3a231a0f7c223044107a62fe86da83973b7c1148ed482ff4514b2f416b812209149d5410b82fe40c207ac24f272102fe39b940a80ef0384a1088b080b700aca8080e0805b281400bc00f136d00162518a98800727140078a348003005c83b8ff32072000c02d90730d02082c0028001007e00b45c580771d6e099405f82851dc23f4c0859079072a1cea05fd03904163adc83b868120de03d4a4689eb07563b8203bd03920e6082c5c5800320ee1a0400280010b1a0164122906f203207bc300839511a500b600b8ff30006016c8398005207241dc000803f04465e6c11a81e9271a3ada000d039041641dc3408007001e3f241198b8b04d2000414183950fda23743c389471dc1001681c820b20ee1a044878007001e2f0c485858d0b72393c0168077171605ac83c80051d6e099407880290c2252349508ee107425aec83785b32e4e49a48e4400584162e2c02a90770d0224342c685b903960114122958120321d8c83d8601000a2f6c35f976280ef40e483b82232f3608d4038ceb7271a4e42016ce4f20ee163481c8681000e003c7e480bf046600ac016906e80b7005c7f98003207241dc1fd80711c9e016c5cc86830cee41bc162907880b701c472790772072076c1fd8b8b1f9209a403b906f07ee016c835407783b607bc1ca83c50a7e41aa038c003000e40e41fd907703b6003c038807720de05ac83c8899072a0ef4835930d1d6e03c41e594891f4901de1fd81db001e1a0c07b8111051641e43f688990f220e5403b4071a0ee40e40ed800707f62e2c0078fc904c201c407083950f921f3c3e59131102e1facb2f90790b8244f42d2906b115641bc3448ee101d60a020b5c677022101c602a903920ee3f24130802b01c21f243e791310f26597c03988df20f203dc77085c10d1241ba001d03920ee19c4001870f00e241cc35686a50b721634105971d0bbe3b8442a91310fba0a340b58fd300b24064aab8eb6851b21247274071a07241dc003800f0bda076c1fd8b8b00e2393c146869506de5a94134436fa0de40e483b81ef91ba07bc770407187f6076c338811120f21a5483780f705161fb43e6910b01c222ac1cb8fc8800719c481c9077000641cc35686a50b72082c038816b00b23adc11a8b8b04ca3f4c4b48ee082d740e41059077000e003c7e48233171609847e98ee1224e251a038c671000641cc81c820b1c9e015483b8007001e05ac75b80f1005208d414580710fd905ae356816b20e502fe72790770b1a40e47e48233115e2e2c3e88269107617841fb96ba800740e483b8007001e02fc0ed80031c9e0a3434a906f03de3b8483b903903b6) (ReplayFast.packedGroup 6 0x2a8452a8aa7063a575423d8281030e109c5524037868e202441e880723ba435c007852b09aa1b1c93d808b276e121c3a6841d0e261cc439786ef006e165c46785d70f090cce384833302c259ccaf7864509d254bc13f8743001e0d1c40288071012208c86b91dd107a0d7c1b786c92c421d3438985d50bae19fc1cb839f21d20df420b8ad30757118cb1b439f94be5c1457043978baa003cab78a9086df2a9c52a847b0ff243a4b82865d15490d7e007852b09aa1b1c93d808b276e121c23a874d0e261cc439786ef006e165c2eb88c90f090c7eaf792930c8a4bb2182c31d2ae10b66007827504fe26d216bc00f09150a7e0078341068e0c8413f89ca85171b244474289868e16fc1a04283907a175c22483a31bf61c4a140c4432555031e190800f0676238c4708afb1556000c37682732ad2387c87891ed2dca201436086cb0e6a16dc063884f01865cda104c00f153107ce191926a82ff003c4d889b9028f0c84ab84111801e2a7a087c00f1535042e1908a52818f0c8467b408b8a565732043c00f151902166f88dfd045a37d2039c00f14d500a60078a90800f0e84a7f88ae8003022c000805112660a72000c08b00a20a5c727800720de00a483983a101163b8404380530002088c1288fc925fa22bca6e807280530e5c83c8e4f0116014414b800104ae031c75b40079c9e022c770808700a2001c00780010052042c14f882713cd00a6727808b00020ff475b80291dc2021c028808520f2042c14f8223048240648be91192c71042ea37808a818f00042d08ddf1bb609041289019075620347e44085811601447278007001e0004141829f13ce09440424087810e0002045d03900a2393c003800f011641cc10a8b90811700042d0808b1bb6377c1d5408b9c9e40e47f982090c4a01463a08050810f03b4072811080a3393c003800f000240e4045867100a2083c10a8fc920e64f64347869b1d6e41e48378059010e3b8416b90191d32180c3ef9486810f4f64338800f00a6021c20a80c70f421fa41438c071d310146045903900a2393c000810b1dc2051c16c949f22f61aac08789e48217022c33890391c9e001c00780eb021641e414487ed0fd21e443d0817f20e65864481417f80a6000434d906f082a01cc063839b010e15aa085c0eb00a619c4003800f00021a44347906f20e60e840858072828f03c407b81119d6e0ff4837410b8f261fbc144408ba07201447278001021641cc10a808b293e0b6483c867b0382051c4f5408ba072393c0859073042a001c0078ee101d6022c83c85b70cf6240c14487ed0fd2216441c811120de0e8420a926f298104461fa80008117393c770810b00a217340008605207203ac0299073042a001c00786690cce104c045824b08223adc11180870f464532045d039000e003c00090190116031c3d087e9063e0a02085c0511bbe376c00085c70b4217c416f80ae80a3393c0008ff3021605fc14986930d3e1a7483c906f20e608340f98ee1292e406402881111d6d07ce07689e482ff042c3388ff31c9e001c0078001207208240bf907303e641e4b2f91310fd20a240a3c0f1028e3ada0f9cff31c9e042c81c817f20e616e4104867100aa001c00780010d2241bc07b92d31dc20d7c0f9417f8412001c00780010d1e1a6c83c817f20dd014610680010e723d4c2b98fc904464424028410b8e82042a088c00127b2095c8c48fc9008e1ad4835410b9fe6393c003800f000240e4104828b20f216ecb2f817f0fb641bc41d830520e619ec088810b0b1616acb5d94c0860b40e41048055000e003c00085a106de042e00083fd02160002145cff3073e393c81c820900aa001c0078001060a41cc2dc835f078e41bc07b868507420a2ca528072878f082402a8007001e00041b7c1f301e20ff475b41f3a29607ca182d03904120154003800f00020c148ac906f072a03dc1b7892b00e7000425380731d6e00ac9ec8fc8873f393c81c8209000e003c0008ee101d60e7c83985a1072e41e4b2f817f226241bc3f4828107fa042e942810b1f190e7e81c8e4f01d60824003800f0002251c3ec91310f261fa414087ab0446393c75b8f8d2d424424b5d4397800218148ac85c10b3905fe07b817e86df40e4000835f84464c0c18fd01727b23a62182c605084a4cea0bfc67d02fd0b664a1835883b71e9c0ed42d7848e2f92162c605230d0a3616b88fa850718142e0845b22b10916681800f15f503fe07f96c883ff152418041dd8c0e2d520edd06d1c960e7c83340e78c16039a085c2470c163f8a081cda11b8608c46aa40e78e7a3cd2038c2271da901660ff8e3f1d4603cc818401f8c4e4762000c00100b2007c085807105ba53d2038c001003e016488a903920ee41e433b81031732000402c801f222a40e40388ee122f644d4839856d042a393c01f81ea80e341dc0008059003e445481c9079000e003c03882451d6e039c1cb4071a22a40e4003800f11ae4424770906b00e2039e2cb8677046a039cb699139050d040e83b9115207241e433b8007001e1a94354917b03b6040c7708e4f01d60a0a085d1152072001c007828d0b9a527c1b794e9063e07740858a04851b445481c8007001e41dc83c8677187e41dc88a903920f219dc003800f0d4a45ec0ed8ee117d2091475b80e705070a1c3f5884d06bd040e1e483ca803f)))) (q (q (ReplayFast.packedGroup 6 0x10a61948860864b120c29e40cd8652003c0668c44831b3d8450240cd801e0ca419280c3019a06e450240cd8a5e0ca4007858f140a063cb62815d031a4b948d080cd24b610a446e802502f2042492b82e705f23502297c329001e310c2688329001e4e9c60941478652055a061c329001e311419480050652003c29781470a7a11ec37c84ef031e05749cb883f01f6310c8fe9325074614dc47a80c28a7b003c61d8c132826310a297c329001e2814194800f1ec2311433581b90652003c3b98f8686c713b420884650a6e0db4911836308125894bca834c8a5b4dec9d840cd97da05340408e3502ba06e492d84e3031a20b406682d309b514ae19482fe842f0ca410b4519a54a304a0b7c32902dd14060a58c12819b00948b180cc89f3153c22285db10f1051e1708329028d0a9e47582a689e7308c63b8d87186913c6339904489b7152ca7885192b3912e6b92912d0092513a257d26717d1129e25b87032301128e30090ff0399122e23d8e9e890f2514a2d448589b2214435e8d1c88eb18dc148846d01760a642f1446189b24662192c325117d022e42091dd0115116613e82a6874719c41d14417840e1e0a08bc11708b10d8e1b18416884b000c839441191b2104220ec58d1189067e276819e847313ac11c43cba5660f2a061c5471815008e0618022882f1fe439544118ff219221fdc20d25410c1e3a38306855b16141564099898202621e3cdf31bed0eb67488f8e874b14bcaff4347868e202c90b9674864300146228c3b111230e216cc32105b10e0e534800f16b90e068069167207644fa1bfd16722fe40321bacf9b200e3f321b9cea1046e3e9a1b7cb55001e29821afc50d25190d16001880085b3201429e90f723fa13d4279953885571344a6f402183ae0754010429f8a4a187498090ae8537149c8ef428980061fd2141c27315810a069d68346848b14bc8699366841308c479e41a783ea3e120c5c4df06e505fe3789316828f003c61240c78d9e2aaa051c2ab1bfd00de77a97651f11000e29996cb274a00b401b800f274a13a4a318c39028e00dc00186fd018e0624051803721924e9441a4003806e003c00193a5188105be0078a04828f109c01b40c7841200de9d28037151d028e3a19378806f14cc9d296cb005a00dc95a846109d2518c92280a315ca2adc13f8159063a0e943e240a3806e1184001853309d2156c21b9245274a4324051817f100a09fc95a80c72bee5d22063c3451579028e0618743256a091456c8c2f0dfa05649bc84ff265500de9d28a8f0a665b2c4db846109d2518c92293a5152600140d38a9e800714cc9d296cb005a051c0518037050214cc274855b086e518c92293a52d9643242a2800f03121cdc001870f21725ccc5f480a504ee1ea46418cd7250e175c1418c5c814700dc1408189028e003c29984e90ab610dca31924524024e94b6590c902de1d0c18c822301460eb45188a15117a22e451c977506ea281a051d2b50312150c007870f018e33b46418cd712de25cc65c852f2a9e1b2426d85d706be05643788c5d0e26465c8db818b200a21ec27c872f0e62066c30d8145029220dc051838107061e22063d2b502fe21ec44680c30312003c14484db0bae4de406386eb18f233043648710851306240078ce1190214bc364874f0e9a13f41b7416f806e0a040a3800f0a6613a42ad843728c649149d296cb2192000e0018cdd19d2030c063816e8507514414d8ea4850300dc104c00f0a6648049d28b20828f109c01b40c786fe136c2a181590de212bc7124037806e4e9454740378a6613a42ad843728c6491490093a52d96432401b80c7028e294c8649733256a4fbc1448805101220f410489bf1c6e26ea104d2b502fe2b4c5868ab682ff4aaca1a9704828f000c5318ad915ca051c0b7d2b5185d051e26d80c32349031e01b853309d2156c21b9463248a48049d296cb21921044063973327de0b640a389bf138214044e54147882e505c404883d05061bb40d3925115a5031e86485332d964e9490084e9248a518c2ad8437082200dc3878aff018e5ccc54340378e1e14cc274855b086e518c922949d24024e94b6590c9028e4ad40bf820908ea1094140803702de0fea0bfc3c9078e29545338a6314ae09fc26d86c90839051e2088147053e27240bf89ca853f105c14f8805101247f424295df05070a0c56f4485a3fa208c56e8ae7280a2c0a0a3caff15fa051c555447593922b745868abe88c314cc9008a5288230f24531827f0821116e580800f1a111136682800f15f9109e2a680d8831714bc0c54425801e13c220cc00f1515105e0078aa5034e2ac20b7c1750a8a11ecb4787530af21c0caa1816e882329a452e841914b50fee00783cb140e2ae45868ad487972d4c0078a5e8793275400789b0878f2d3c0078a5a875b28bc00789be8757036c32543a38ee631121cfce111ec6084c7974397946e281c3668a1482ab11ec0aa436f88860eb443d932306de1c4a1bac6c9031214bc2eb843b0e260e8c43d887d0f6a224c802819b0e9e05240a294ae86df19cc414435f8f7e21f438993230bae2d3c66b818927050cce9648a2285030824007810f136e1d0c007827f06660d1c40288071012477441e803705021b243a687130baa175c339835f2ade0eac1cf435f801e2ad41828374850309fc1a38805001e) (ReplayFast.packedGroup 6 0x154c42091b7183e052c0c6887f0d7a25ec5fa408b802a347a010d2b30116052c0108529282621fc3668c73256613448e582e1059d022e61080df0116030c069832b0e861df4322865f032e305a069d2b305c6308c26885290aa621040698c1e81173084061808b02ae307495991cb09a214a42a98843107a307c16e8c1102b20aac978965b1829055e04580c3183a037c959844b09a214a42a9884b0f5e210c40e883f23fa308c39683dd02ae305410b8b8c81174acc268852901be154c0618189107e0b7c8e58c17249a022c60f42df982e30741ad8c22859f30cc9cf8c7685571bc45de4157958a433432280c102ae1dba10bc06f2671055e25692f081bf4acc06f821702ae436450641579402037e95980df27660aacab092b301be134416e81c102ae1c3c849415782ae307c8e58c228557037c95993b305560b7495990af108620f42688c1d182227cc5c642ab983e085e06f92b327660b7c8e592b301be13440b7cc2302af556c60840df85c6030c959814b002221fc3668b2a80434acc010801128262c72069d1dd0a521b1c8d440cd85c62e02061c011163900865968011828e00443a1818f0916034a008c0d3019a030c194854b0a521534007801101c6051c0108631283e030421484410aaa20fc41180df02de0d8c0ab416f81a6051c3a1818f08f6152c1ec85370a41055e18f9481190232dc6c38ce081bf14a400884290882155441f8823065215340718147283e030406980cd0e86003c010818f08f6030c2a5853706c61484ba88cde8023034c271847b019a030c00883290a9a003c29f86312e06507c51c8a37142a28c406093671b0e4a4441f8a2309fa208caf7841f2a35034e06680d301be1cdc968818f16ea0cd4b818061126e0c54234830881bf030c0088329001e342c67c90d9191d034e194853c819b03340a38743031e122c0a3932f0e0e018495a9703066a063c86f84871f6103360618329001e31740668d0321b23222066c00f0652033422580c318ba134429482cf1082435c23740cd828e5c0c0b740c380220ca400780df01c6030cba18985019a1cf44c88c8f19f2052c069929b1eb2338a061c18f01be038c0ae83290a9615340ab80c32a821bf4a0f802124522c2438d40c382ae037c0088329001e261468380c30db24aec0a19397108246dc4c384ae82af051c19497190a79051e008814681bf0044194800f01be5c6462240dfae86037a069c5ed2e660a549274011831e004406982ab02ae038c10b873d08224c7418a951085570044069821709da0574194818f0a961cf435d876d001e467c911848b07be0f84b9993eb0cd61dcc5f482211fbe409c11582251d82414c7d5834c82af034c008876d0652003c49380cd2b1a0e92069c0d300221dd42978157219a14ecbbe84d1031e0ca40078927103e30fc225832e82af1dd4857884121ae0ca4007846f0652003c61c877501a642bc420852f0a7646dc071852905c2309437c8157187e5c6c6098be9031b052c93340d38eda0ca4007892706410046192801108f61db4194800f07ba523c0c6401180220c9410b873d01c6063c29d83dd24a612ec06990f90cda18d4229831524e64a8c21740d3801e0ca40088325042e14ecbbe873d031e494c25d848101a614a4155815d065e230c94993070c8a0c6c9f286f918490cbe294855310961ebc19480c12e66003c5f4832f187d034e1ee853b0a9a10dc223936f085e25ac87c863501a6011c96c4325831e004419480e3001e14b410b873d0a9610e435d83d9064a14a42aa8843107a21048db883f104625e42148c371882135ca4086ed01820e5c9498143184a499c9048b7717d110e6194800f18760c940088439042d11be28c8c40887318d439e832901c6003c2968c0f0d7a140494e43258a9a004407184770652003c296876d0cd61dcc84d42178eda0ca4007818d924e0332008c329001e249c0c680110eda0ca4007832113220e920c6c76d01bf0ca4007892709fd0046194800f031a1db41948529001e3394008897112d622ec4be94752e6a0e8c3b5883e802310e42378329001e33942a680110e7a138c23d815d0a960c9406f8a2f146a11dc51b95b72ae9004621c87f908de00440c792bb029a085c0b7446f8652003c672876d02ba14a427f897112d622ec4be898128ea06e49a0883e88731db4194800f064225c44ba88bb12fa1dc4444439789c64f449134321864210e4194800f140e28541cb91f48873344c19482e486430ca4007818d02de10e4066873d031e5cd406080cd0a76057427782e10372136c04080110652152c0078b91064211d4237953b12fd11be2f6853b08ce321c306880e88730ca40078a05019a1cf419497350182003c61b853b0022003c61c8c1317220c8421c847508da54ec5f481d91fa9085e0ae81b91b3d055e268854d1112191c21f80c127ca0c6c23740cd8652055c194800f1886033410b92950a55022e294808b0aa514fe1928a3a89ff003c19480cd074b2814192cd1305c90336194800f188a030c0668325074a063c1edc0fb11010e96194858e864b0ca419240cd819a030c194800f064a0b84621800f0a520ca461d801101c619c42a6872d085211042aa8c13124a24a4612883f1082208c8fe91b723ba4d2c3a8874f0636185c362846f01820e942f48c36874b52041ed84ff0749)) (q (ReplayFast.packedGroup 6 0x12e6585800f14a112660918125255d115e2878d97024a0464796426d82c21c2c3fc84e3108e053422082118afa15ec29c847b099a0e4401283e108ae454c3af41f189c611ec0b082fb0e1615f42bd87f90a720b741b181f125be4f848ce84cd0b960e4410888470fe605dc0a68179004a0a8c136940907ea115e39e876084db586413684ab05fb5a8c82990a30d0a426a108c16108f6138c38581f1099a172c8ce93e10a720d8c16e82fd0eb61a941088fb520a63fac8269051040e19cc255421182c211ec271870b03e213342e582fd05ba4f843ad86a5233a14e41b1820309565ad485086772145080e151817d243507c629c836305fa16d4160874908ae1d6c10884990b82379c6e58db31b7637a42cc86770bfa08cc101861f0bde07c224ccde71b9636cc6dd8de50b1a08cc4788d4d02fa365a108c5cd0b8e1a946e582111b65115e423844182ee365a184c249274501ce0398b9085fb0584271847b05fa467416982cd0a22144c18442fd9bbe0b8416e84b91e8e1c2c3fc816109c614e423d92df27c213341be85cb0722110435e84d509be3d2424c8b8b054601b40bc8083092e0bf41b28a89150a2a1cb1d90ed08ad137e39e87f908f6138c0b0870b099a0e442be857b0a72023c26344d58ff212e423d84e302c24f8438584cd072211042be857b0a721d5426a8403011e4a2c24b44d58ff212e423d84e302c24f8438584cd072211043aa8f470afa15ec271853908f6135424b9153228513560bc82a31f1a2e2a220cf470a7211ec42387f3029a05e41518b8b0882100c0739314888315f42bd8f491226110225cc6410a7212e4288876689731fe423d84e302c21c2c26683910c8215f42bd84b904d2098404884c78836009225cc53906c512be0088800895b12b482090490cea412a256c4ad0cfe19e482744ad89e2410a253cfd90cfa1a0c84f44878cf61a1484b42119bd237941088b9288eb1d6c23a44779aa6354223ac177108d11be6e08db2878f36cca838d5c803b554c0f2944b17fe0114466812711ae00741e382351ee510e6a258438818f2ac485790d1018d0a7e36386cf1559031e3969347053e031a234ce19042a3e0a22ec22f2015116694a8a8088833d248c98f9e887344dc7984429854e05563a4852700323ddc0aa84cf09be587c2fb88411f0646dc2fc8189033608d4a8684291f0905566cb80190abe3cfc1188233044a39fc7c28f5b080a0bd40aa4429a8963cfa20fc5372cd104ce83b81331f91104679f8f85046e39fa1ecd387268d0e960c9821d252d034e05d853701a50e7e29b87f2872f14e4316436389c644b4a1d95810fe50d6e22786dc81473b6c05180eb01e2399a1accaaf0042329a19fc67f20650cbe550832314a90c9686d9153004a0c2415786c2864305340a0431fa52a28a2188c2dd17410b7e16e8a6e85570b8c16e8bb4851f004406c425d993e319a0abc51d0a1a102412e8406826b0e7c0ab8e0b042a3ce207cc2ab051e5b0407c4019ae6604d400c41fb83f6543cace856d0dfe3bba167d03d1ca603c475d42ab851e38ac1018e38851f390cb608fb4842f0fd49b641f3a4d24cb20cbc5710561063635b90ac80f307ec0fc8579002a0ac200cc329003201e400c82e305ba07cc0c68b2f165a06345958461163906360c6819703121cb491b8c11252230c20f9ca53153e2a7454d8a8d151613640f9419798664f24639418d89e631d203cc0d9152d0066195831128a6085c195932d0e060c448e58019051e065c1ac40198032472c5cd83110656472c95a87432b921df499687070e06291486f821700f21d040c6423997a6030c53e42178032472c10b8c66831b138c3a185490a6e122c0c684a7032205e425c82a2831b1fe411c818d054508e63fc84e308f605e4897845c80f3472c2fb84df00f1085e0618a9a80330ca400c4157873e08441078e168033055c95984d5256a006410b8ba9161e29e47788bd4842f030c5368a6f1b0e29fa00cc32b256a1d0c188932d0dd6131c25b95c902ae4accb1a8217051e006439f835902fa08e415585dd1c36078cb588c4685572a5c73c8c1a853748442d3882a84734acc06191b31515085e19592b50e860c449968703148a087c8e586e32566135410b8c9f047242942ec8c6484730cac99686eb0e861df432292b52b92472c2ea911f0b4e1694a338717110621cc8008fe118ca080c3459055086e134c20542178dd64acc06191b3042e2aaa0bfcba9176605fc53c42178a4a3ea20abc329256a0c4419596352396055c14780190e7e0d642b8819782ee5a3a0abc31109c601e410b8c2f04722e3c2ec81971f060d5c8264079a3960cac03c8157223e42b493e8d2c8473085c61791cb062207049a485f70536176411c429bac2a2ec210bc3110536085c1558c1d18de361c63242ab8556116450442abaab214a42938a9c85374d2410b91cb0bee08e42ec85dd189108e60e08f82831b56040c64217971a2e5c6c38b9c832f09f4501418d89c644b43f9849b24fa053c3eb90ac83172eac5d68cab0bb632520abc5f7223e15b40ab416fac6a560a0abd11f231a062a06fc4d70535034e1b692230472119c369833e8187030c196802081874acc26885290aa6210406980c321ae4a9416e816e8187134429485531082435c95280c281a7008495980df05c60c4c39e84d10a52) (q (ReplayFast.packedGroup 6 0x14641a482f524160b7406380ef83b23f3c14f8fe0816f03ec09882e3003200740d494292896070416e80a900060d24077848703e21d0c3be877b0c0a12dc93485ab083e127c959812f03b204fc05b8fda827f00640f881d901861ff42798d2f04e23eca098c01903e204c41bf81c1003a0b7417180a9026204fc00c80ef03e24424a2e92552aa6079c1cf856d26aa0a6c65082711c863fac106904c827f006429d813f2212062e0f0953a827f006423881f0826303ec098808100f6007405480b3017244dc00c81c105ba0b8c077848703e204bc8a981d9006a0bbc91d4131838202a400e913700320b7417180ef026904be00c81f1183a062cad640ef890e2ffc2fb808125f652b4a7e80f881530b8c00e81c1015217dc04080ef0376119c09840ef803204bc0548bff03e23d24048801d05c656a411040a9825e006421880fb025e121c171801d003207c41578091027e36f4181808124e2120407780a903160764a348f8e81533f0c05490328607070409a42af825e0b8c00e81c1003207c47f681b50546235c09341b581025a5c0c540b7816e2bec2ed8ada827f03ec0978487038202440da807b00fe49c48a98481006a0c0c15783611b3204fa1b0c403030605e417182dd06c253e4282856d092e1b946b792b2836b006415188d706c504be00c81f1036a0b740e0812e86c303ec243807b01de120448941b5803207c41d9801d05c64fb413081b50377463c2fb838908060ff4a9241b580320ecc0f883ad28d251b2097d4e70701007616e812f036a007414983a4825f0a4c0e0846d037604bca788293037606d407c41bb837606d400e848705c60a4c0e0807b03f210e41b0801903e2519c73d443981f602cc9388481017201ec8a9846d0526366401a86ad05e604fa1b0c293010211b417186ab06c21ddc354436181f60a4c236807b037602040fc86ab090e02cc938815b09020b8c00c856d259e17140c18dc5099906ee0da801d037506d600e8293038200640f884390765007614981c1003207c429e801d0a7a0b8c0da432f865e2ac20dac29300320d8412580910fa606d41104361852600647c681f0853f4acc3a2851306c20a7c1918abe806b03ec0bc80348a7b0b8c14981c1003214bc29e911b012e587229ec01908620dfc0f8452f8612024412587d3036b3d5c0da41bb803207c40e08293037514b66728cdb19ce10ec67d452ba1764a4c8b845258006003c5e0800f0eea4ecc5854359800629445388a8114fe479c53c425d80060972063d2b30a3200640f8800306b2031c55444c3897a130c8b6451981860362289c00325660a7c1ac45119fc208ac761435586aa006426a81f08a0316341fd416382c60b9c92b44ff81f64fc432185830c0a48aa27ecdff046a390a279d5eb160913c6001921489bf105c7f7449daa3e127226acf5b1e7e08ac73f44c79e7e3db415a8f88898325dc9ea4499841a3872243c457001e232a22bc1d7124d0c5e34f826682d30c5c0b4434b83aa0744acb93ed03e109861308f9f03e1075e48c8457069600640f881d103a6075c243890703b20d4c75c448786920d2a22bc2dd123d0d2eb1a801903e207540e8834b202d11064c381f0883715b4a1b43c381f607549d442ff85fe2a2a1d9d44b03ca011413243a58032405c0f8438183f24b6c3ca80631f3e0d8e1fe812e867b00640f8833d06aa104219ec019070207c2132c8cd04ca07c2193c3fd2ed9099e133945703e10c8618e95e086171cdc3b242d985b23512136d6bf1e7d07c6541800f17d20b8c54181f115064fbc007832717d10906396888a83e300445f8419f900a202c4119217295505be1358487094d035e1d983c30999025604c809500ca035a035c5390c7900960b084e30a7211ec0f8802525be144428982dd00d60c540b782412dcd05be18582cb252d01ae1c4857d0af615e42bb8297281a0a540cf8296804b0c84136802505ba14e41b1806b03e21c2c2be857b0ff20584271847b0e7a106c0b782f9053a18dca728267099a023c891416f8e7a1c2c2bd816f07221334a72829c864307c416e806b052909b616e806b03e20c5414a402585ba01ac0f88295062a0b7403581f10e1615f42bd87f902c2138c23d829d29ca13341c891530ff2058423d84e30e1607c416e806b053a539426683910afa15ec19083a5004908460088a8a83ef53bc00783a680d70b740358539028207dc0f88641052d07de03586350a72050639e876680d70b74170853902c215f42bd81f109c611ec3fc81412d864f842e285c70bee143c20d8291067a42fc0129271231201aa0a0c16103e21c2c271847b0282172c2668441108e1d6c22b41418e160584271847b042209b426685d303ee144c166814084db0844423875b0ff215f42bd81f10722126426380b307c23cb2108c5390afa15ec23d87f9029a07dc2608391004a08443ab875b0926312a108c14d02c21c2c3fc84e3042107de136870b0a720d8c0b0857d0af607c43fc84e308f65dcc26685d303ee009426a876104aa18d414b44d58a26143c3ad84ab02461eec08486a32d02027a255cdb31bca084c6a6426d8e1609b43ad81610afa15ec0f887f909c611ec22b84cd072212ac0a68493004a244c87244ab82c211ec271870b03e215f42bd826d0eb6115c26683910ff2126435184ab018a046479683e1098d) (ReplayFast.packedGroup 6 0x48dc50f409384222c740c48529003202940cd87b121ee024c61145bf8032307413b82a6895b00640394307860e1632253c5ad09fd0f7e20584090b5a0f7c1b941af835e2b8c21d8ad6835f111421f8ad2835306a40d7416f895a05bc34084a68b7b06ec38d449795ee2be491a8aba890b011401f812a8903003c0088cfe8693004461e41a39d5639a415b8ec2828f3c4c81682b720a9037e24096b708460a2a066ca99183a00141a48147019a12145c280c30032007427189dd014a037c5c183130e7a068a06fc72d01bd121606680050692030c16e8c2f0032121424b8d3b003a292438291b71082467ca398d18892f0624294801924ca4b243d895ff003a291a242c00506920b7461780cd018614e495d84852ab6133ca3f836d092d1216002834901864aec16e8c2f1a72121442340cd800a0d2406182dd185e050c06685bd13564d8c19191b7108248cc4288d388b7b03340028349028e030c00c801d09c62774189873d014a068e6ef834d1d6d033600283490286051c0d18b851706118406641a3800a0d2416e8c2f003a068a192d2bb02861f0a111c22306490c4611183108317088c0c544ff844645521d9c22309fd07c611183b280d701ac0f840fb81f607c2069c0d303e1071611181c485370a6c0f8415782ae07c210bc21703e1006600c81f08b6f088c9f84431844610c2073c22301cd16d61119502817f02fc0f845b3844651522cfc22326350d36111834c8387070c0f8459d8446446a2cdc2231fc5165ea9381f08b23088c786458f84464eaa2c6c2231e69162611187c08b0b088c8e645838446487a2bec6df03e115ee1118e588ae7246c0f8456b844621ba2b4c2230e19125611184948acb088c5f2455f844645a22a9d73303e1150e1118bfe8a7f088c4b2453d8446184a297c8c103e1144e11193e88a07088ca3244fb8446568a058c0b103e113ce11193808987088ca82449f8446366a21cc2231e8d10a61119302883f088c5fd440784464da21ebc22328950f0e111931c875b088c3e943a58c5e07c212dc25b03e1094612881f084ab09540f8424d849a07c212cc25903e10c5618a81f0849309240f8424f849e07c2129c25303e1095e12b81f0817b02f40f84247848e07c2121c24303e108ee11d81f0847f08fc0f8421f843e07c211ec23d03e102d605a81f083cf088c0f341e58446079214ac22305290a5e111829685230a440f843978c7207c2134c26903e1098e13181f0870318fc0f841e383c607c212fc25f03e10dce11186428633088c18c421d843a07c21b1c64103e10d86576800f19e502ee05d81f08693036454c4325a63622cc8018537011d068e0ac818903464d8c19187b1236e292487b88412706068466c8d210182433468c40df8a6e48948cf86bd01be2d8a188c1152551062e884944b28aa062a181c1f51e750b7e4f4801113650abe7b98f3304663d7a110c0192aee195c11042ab9e023bf41618ef6853f184405940fb81f60e5a069c0fb01a50a6e07d8324852703ec28141f381f607ca00fc0fb003d066607d8198851703ec2de423981f6167a10dc0fb2455054e07d815283af03ec10d41c381f6245a0e0c0fb122506ee07d9238836b03ec39f410181f604020d4c0fb25d5064607d8c0282ff03ec8df416581f61eca03ec0fb00f904fe07d83d6816303ec058413181f60592097c0fb22a504b607d8660823b03ec93440ef81f6436a064c0fb0c1d031e07d90b6816703ec2c440a9af424e5411683728043036457a401d803a29ac05980a905ba008400e80110a520cb406384d901922c44617939f17b9032600e8021016602a4061832d018e0b74ac584d900222144153883f1082210c8fe91b7107a1c5438c86bd0cf6211c0a19363253e4c2458b40c78a52004417182ab17b22c4c5f087e7054e19f4b0d40b381520b8c010801d038200640f883290166030c063842917bd031e00e802101520b740638bdb185e361c60e40c78152008400e82e30166030c24382dd018e2edc378921325f62f2a063c0210152007417180b30186121c00c81f1018e0c44378921325f62e92063c6c922ea5b8c44b40b3803207c453d8a7f05be29b453e861d0a4e0322054d485018d008607d802108da0a4c24380a909c60cac39f86330bfe1ab2054c0a9281e0074171823925660b74ab080ee80430474a079561003a02cc959802105c63e8411c4021950200845eb40b383ae138c2368293003204b4059855f025e006498781f0825f04b41718293003214bc07d8349105a006400e82dd052607c43798fb8825b03ec29b87f909c611ec23695610526070400c81f1212204b403d82e305ba05e42af922709f6567cb12937322a60664a9f92e70786355c1a4830e823b503cab0801d17aa24445f18a7f004214a400892fb162a0b745e594d9176d03be010817e8193136414540c7803a2e5a054ca6b003b0b8c06380a9003a0b740008e4f1bb6377c27481c32b3a17dc3a58ff2818f02a400e81c1003207c404082e32aa606d46dc40a986a202a205bc40f023a101a054c0a9062603ec00c8131289602a41a4801d090e0b8c16e81c1035250a405b80b9080603241cf80c701f602cc05c81c10e864724261819124e205449af40c7803207c4063851901dd02de05b801d05c602a40988019035250a40f8944b06ea182c32185ab073e))))) (q (q (q (ReplayFast.packedGroup 6 0xf245118a3927660c8c1928a0681ab145c00b85b3063e031c00885290eda0c4c28c89e114564e7c19184d70f86035451e42dd8a2e005c2d9831f018e004416e831313c228ac9e48a4a85bb145c00b85b3063e031c00883c914464f2451b40c7802214a4243809300060b741e481c7147206249d98315140e009421c86d505c228dc4288841236e066c05080c708210c7e28b80170e920c7c16e831905c20b0218fc5170b66005c049833305c60c7c28b801101264b2423089de8667004419983c88b67005c28b89bd06260ca416e89c9136226ec39691f3113e47749a3975d05c6271a28bc0030eda03644e143438a2e141c2d885b280ab01541a14289a25a0a22323c64704f209f46794647977e09fc5e74643953209ec54745b38ece3212144c2890b660a2428a850707ae103a144c5150a0e0a2420782551bb50a2612c8dda83eb07d49ec864283eb35d46c2809311660c641448d6705de0ae40fa8d930eb63642321c16b03ea3642320cdaf1b66148215ace7d1cd60ad4739463f9dfe091231ec7272a3118e62d4936b22d916763c08ede8283000c29a8140862f0c5c317441988322a8a026c0e30099065e0f281e7001a065a29cc59d001659f2196c6a10d3609a217fc2131b5d091620c821198264e9460d82ff048a084458e4245848a0b8c60f4245848a14e4611424580322a2c0c4832d1842091400e8a008a734f248ff434384160d0a1d3c0e3074d042e0858a8e853f075414f430b8a720c2a31bce9704c50636168818c8c631cdc60487bd03224d4437e87290d1e0b9c3b1448989120332317d28504bd09a67a482688c5b4f848b54627840e38ca312c08f0b1d18866d08dd30466370a085c00f02162a7a0cacf5f032a39d230dc3630815184e0088a708c233a841148ebe8c1f39fc7c282351ed11836b819512853f170414f455585ea0c1a21fc56502550d6eb6893bf10bd0b0612a80190582183429380930c1e0334008941318ba18446858b590e5a138c30988410aaa153c21f8cdf06b633aa309c52710d11846049929526ce1b24421883d2bca2f22160c2c101260064306860f282618442a3861309b24a549b386c9198633e44218161107a2f24b1d871519c61bacabc461380323102308c0190c1a183c62080930022095400c929526ce1b24948838319de20fc421924d107a28ec1488bc90e2658ec2ea960d19c5183e0498acd252a2b42306d2b50c190b06160860d812600646208d8718490d661ac800f178e2c2c5d792c91791016e02a805a8c0f047c08982628beb12842fa46038c0619f434190a68c07426433b909a8bf331146128b212592310a0ebc1d70beb31145908c43184a4b2454744978006125a2f8ca81246a29ba250c00f094117be00c921b00e5173e7e785cf210117a627787288bc705e40be82d88bc30474b4345df82ee3cfa2eec17905450cf619e80dd0c95174e3e494928b9f3fdc20b8eba89bf137c7348f23082e3c2226fc2b31d56137c82f433d867a27322e3d5b1012516fe15180728a5b0a3c2ca416982d2024a27ac4af0c9d116e049875b02d1096e7ed8f23057242920d8c13d05e20b9c0d8425588b6096c12a801909ea01cc0be809304da05f490d82cd29cd13d622d825b04aa006425680f909ea0b3403c44f5812605a4ad8875b0966455c39284e30dc5133e7da8f1305724152263c0f900e512de54784a1810e294a22dc01900e605dc0bc825b04aa582a09ac13500e50f6e528808714e10cee049833b2d290d06a629598867b021c4f3433b9b5e0ad46f5432f801e1dd4678432b8a8e5842190cdcf1b660ad46f642bd857a3c4a18ec169054305dc263416982d23eec1509062860b421c7e782b91e390b6696e8f3e85933f5484e82b91e410a8615c8f16846f000c1508087046e112c21f89d885430a84673844314650a86225843f146108de1508443046d0a9e04993b30ee906be296800f035d0a860018b6b010e339a144cd751ace0acc6c042378006276c0438a32845b35dc6b482b31b05075e04389ac830f09b4049415582aa3e8c11b8e9c82ab08b41178e8a822335dc6bf82311a9d021e1448111256a021c0c3815502230b64088418782aa056400780030d622be20a6c14d194505560eb800f0126000c0aa818715ea0c1418a8af6830f075c18a95f502aa056418e800f0676116c29393c5240e0c8426b8aef0d7a488c56d415585120c740ac83411016485c40287ff235a13d40c38555054e121c9e284cf063a056425082c9054205543a1800f00062a649e3843f0656122c0d7432b8e86075c00784870916034c4e042a7863a05641a088050ffe4f1425082c90542135c267880b242e46b427a8555240e075c18a90f72cf20304007848715e22b5419086bd03222a6421f90cd15c1075e18e800f06760a240eb82a7063212949038a94854f0a2416c81d7063a003c19d8319278a481c26b8af32b1a2b7a0ebc2892bea043a049c0030126306a0aac1d70321024e20c8c131516007400c8211163a024c2a4874301860cbc19584870a6e05548e481b5096e18cc0e2833c82ab006410880930186472c1898c1d06a60a9c0aa9148865f062429480a1069a066c2679384812700741088b1d05ba0c4c24391ff01262abc558832f13724e8491b85bf2c9a2a9c0c383db1549024e8ff8211163a0c4c0c480931442) (ReplayFast.packedGroup 6 0xb9cba483190486093489b8255012619c4356843701de0a3c9838a8f0182510c24b83b30482067cb1e40ef8006071c96b40a781aa0154173974905c20c64121912d226e095416a973903ae3aec841907d045e407202ac0d50632090c126912d226e0954170870f014e03bc4cc85e902ee05e437f86fd019a015416a812726aa051c0e6828703460ade75f86811d790a1e81286812045073684586812111068e1178ffd1cba1e348504147a0a23aa481f822f20150156325935500a903be05380d50632090c126912d226e13bc04980030936073407182dd0346051c077864704fa09fc1a18036839b035418c8243225a44dc12a809305ba068c0e682872d9a08bc3f08f1f0d5e4172143c30b012508be01980892f2107360448255012642a48478f2912b65b32077c31904aa024c22683610d9e42a443a908e814f035418c8243049a44b489b825509de121c0498671247e0adc2d389992b2603bc16e81a3028e009c9b08089016617ec0e687e30fba1e743f4822f014e003c14342b7890e13bc0c8867101aa0c64121824d225a44dc12a86ad073e11b422982d5045e05dc0bc8661241a0eaa117c09305ba068c0a380f1045e05f47238e61056e3822117cf7b10ea3e120cbc093052a15ac26740d581aa0b8418a8197086244dc04983d7092a08ba06acb0706260b84049831506760c940ec8db301aa0ba414b837505da48ea06ac093062a0c940ec8b0706260b8400197491f9e03341388fb5052a5ce416181dd01aa0aea161c08719960e0a15dcad115660c8c52c40d581260c5419281d91f9e5d2418982e1001e0f6c06a93b3197503561ed800f062a0c4c049832503b22c1cba480cd04e23ed414a97391f9e36cc6d88dad05c20cec27783cb07062d0c268814b0df23c140b68179241a035410084611f321c8416182c7099a0aec1be88370fed0f6e18a8093064a07642ef92ba864b2c1c18982e10126000c24c867f2e9212341ed84b9001e4ecc6e88baf064a2efa246d7490626000c24c8315091a0a3cb9c833314ee15ac6ac467f81260b9c18e40d589de15b42bb93e101a919ee03981772d4d19e616a81ad01450cfe33c8683067d19e68368681206119de7589015206519d673a8f511ebd19be7b98f5f046a39d2336ca7f00222f52333d0751f8e08cc81b4661873e400a324c03f0a05105e6bd8d8f1aee105c6a74625964a021c61d420b841601ca042c1d901090d1e2ca8346848329fc53b824115010dbe6d482291b390a9e0498003054e180c043836f14ca0e0ca8a83ca85130a2431246038c922b32153c00f01b20a9c301465d8fe63a6a32bc7f30a61194610388e48c9f0454a3041938232069a04ec193011e148404e80a8884711ec9a2414f987a0044547414d829e05321c9c5a522b5019603283b508460e4a293c18d26bd0b56293800f05a919260498003104a192456843c98792021c5024649aa2a2b22308c2c1159d1286577800f19e9089e18d81e58006128461e8a8f13562c82024d1670092184475b97670c91012611a822720ee409404997672152079402482ef06151926049849505de068a12ece67291a3af2061c0932566097436786cd01862c02313c3530631184e2908641057235c2117c22f05b9180e049800316aa2d6452c90d9079516ce18c873d181d156e04b808d0c6d15560b780cc8137328c04d90f28a731d6c1bf4527802e272a28cc60320a2414c33a90468a2f379c6e582331b650556093864b05aa021c0aa40559ed23e147c18f4b00aa3862288c4171e950da637184831ef60da479f960b134a4dd21b4cf3f1ef6582c70c83691f0512665e0800f14f111fe39e82e905de1552033c06900ce457cace427b84f609f450243f983a2075413043d987f20f6223ec511205111860ec832a88231044199445f823a1de2208c00f14fe29bc8d58a8087f30fe47fa82051ca10fe6109862687b30f647e543eb841a3caa1eccf91041a388a1d9c00f15ce2ba491a8ab68687071c199c61317810cae7ed8f99041a38aa18fcbc916162f1c18f85270d7a586c3948701175d0c7e5e483d9178d08be0d1822f21520c2e83082b71e490b768078f0f056e40a216ac0171475055600b89e281ab121c0dd85e8810b03540428155045e12647c5425f9fbe409c1158ec08437000c18c81c707d6523a06acf951fae083471340859d163a041068084818f362c16a80c701a904b6369812c81ab14cc10d84e70006156c16e80d504c209a42a4974907d60c0206ac38509ce1bf416e855b21ce03540b8832a81ab035410d825f1b16508c4cd42dd8436097c06a82dd0b46321216ec21b01aa000c1a18dc923960b744af807284bf000c18f421b84be086c273832685bb05f4873425f89ce518a10dc33309ce14cc2ad82dd0006152410d825f07d20c04ba4421b8a660354001821b06161b4c4cd421b89ce035416e86fd28ee121c6c58003017e55fc1d285790cd2086a199c2dd01aa000c23d847f066602fc9f3433387f20354243847d0b9a240428390e7239605f42df42dd89ce1bf4a3b8d8b000615241d98535064e4a14073853902050b5616a845f0e86362cb9d80d505ba4d4218fc5352af50b76a11841b0dcd035686489491b16139c3a193512386552489e40c7818e142c40890e6818f459460440178a2e024c00b85b300220c7c06382dd01aa)) (q (ReplayFast.packedGroup 6 0x509c18c82550e3e1c8c0be828b013e5adc06f842b0d45029e13193050d59027e00180cd053a03e41a182d70821016e02d807f804e00dc0dc81b080b700dc013804305c20156189875b22e20c5417782950b0a18da021d581001a0b848b84027806e010c2d881e704aa090c48297252ee244b489b80270e460b8417184ef062a015402d807f02ba5d0c33c818480ff000c0e380ef1f0a01ee7c186811ed1016eba4830f05aa063c16780c101dd015628586b31335010e049807f04da015403d86710086024c03f870f006e1c8c17182e1062a13bcad881fb09be3a3c013800302fa071c02d8e2b2e860b7c078841080ff010c18a805500f619c40bb8f3f00fe39fa04cd743051d01fe01b872305c213bc3878d971f0607ec288407b80fe05dc01382e30126000c0e3829d00f5016e049832b1c5e016c15982071e4501fe01382e3053a061c02a8043004e00dc39182e105c605e403f85bf09de0c540fd4055808600dc39182e304a6015404c81790269026602a818680f713d415e405585c6000c01381c702ee010c12980932e860a3c2ca82bc8087009c01b87230e3e0b8c2778003052a01ec3ae875b0eae02640bb8171013e071cba180a700aa1a941d68042814f000c0e3818f29b6086ca2684cd0d5a161c2aa409f806e0b8c01382950a7201ea04cc03700f61d6c1718027052a11c401b807b0eb60b8c013829501263eb42cf826c80ff152c2a38d43067901ee171831880ab0a54049856b0579010e0538f9c806b4a240ce402789de121c02a829300860b84171803500f617d417080372b0200240fc80270b62079c12a8c8504865dc4896913701c61c8c38f85492d0e01fcb7e8099090a10844fd8395028e027c05781a31c7a408c10a8960815f42247fc81cd2116140472a409f9d2a0adc12e4099ad0e10ac306407fad0e049cae0860c80f713bc243805505260b84171809300f60ce482d810b001e0b8c17084ef090e0154149807b008617e203dc2e32e920154243831b05c213bc7a78037006a0a4c391807b0972021c5c8407b8126079419582b31c5d016e71782b31e0e084c703403589de121c02a8293008600dc38f82e105c6241403f807b02e604bca9f803506320954058821d0c6e0a44084809f0a121454287851b07ca0c3c9ce877906710156021803702861c7c17180552e924cbc113405585c60c640b6817902ee00dcb92872305c213bc02a82e305c200dc35e835902f205dcb92872309de12ac0fd8bea80ab095407197392e6a3d8426d82e900aa19ac14784891fbe3ffc72f90a71c52016a02ac291020a18da021c487006e010c3de86d905c20b8c35e84ef062a5d9c057829300aa024c0ec80b5013212da05ac3390126000c6b58d6d057e3c048ab87fb05860aec0ee82ab0f724d8c5a140af806e0c54bb384870f7a1d6c39186d905c20b8c35e8093028605e40b6920d03f201540ec85dd057e1fec3dc8833015e063cb9c8fab05d20212057c00306720f6416182bb03ba4d8c9ef83ca80ab0b8c0394043806e1d5c3ad875d0db21c8c17082e309de121c05780cd062a5d9c05a920d00aa0a5c0fc88b32892010c2ee813903320d04335930502dd02d6243829301260ce414b905b057a09c437940af806e1b4436b871f05c613bc243854926a649fc080875b0eba121c17582e9062a5d9c14b86371f3a029c9ce815f02b60702053c637012636fc45981a505660dba04cc14b0c49015614b837e806f0b8c04c8055006e0a84049409980aa00dc0b44055806e035417084ef05de0b9cba480550bd25d7c37f818d002a080404c80af2e720c6412a8093060a0b0c6e880a70c0e0b62057c18d0006022c29381c7051e029c1a185f10cd9029e04980a704b5026617080550bd21bfc277975f002a08040c68fe701aa0b9cba482ef006e026418c82550126000c12d8065234205f41e983d507ee098c1358411014f0cac41582b90426382204cc2e100aa17a437f84ef2ebe0054100818d1fce03541739749006e024c00197390102149c1ea825b060a10dc0928e1b05860c7c0ee405581aa0b9cba482e12a8a0c6412a84ef0132033402a90ad0ae215e42bf86fb0be605dc0b692cd0cd203146cb83b480ab024c01b80d505ce0c14ba482e100aa00dc17380990e425d24170954509de01942a5815d27c20e4c24d819e81331c8406a8319014e0a4405782e105ce5d24aa282f305e200dc032854b02ba4c1c31e8099051e2a3c24b8537068d02be1708079006e19ea053c5ed01aa0b9cba482ef05e60b841788037063209542778263014e011c1fb96dd07de489c05d84010d720b54a6d81791b1235fc07b8d3e814f00dc27782e12a8a029c88b92190a0a02bc0bc84c6814f035418c82ef006e095413185ed05c2551417382f305e213bc2438531016a02ec05e872100ca152c0ae930705164c1413d40658126000c0e382d880ab5ce40eb403781aa0154173974905c2551418c8243049a44b489b825509de029c07180372d4a2664ac980a3059e126c00682b10af21bec12086710bda03bc2a5815d0c7a019413dc6090d510906066819f0183000c0e382c31ba209ec7b44037814e038c06a805505ce5d2418c824d225a13bc00185e9031a126c060819f038e3da401b8646833f0a3c1a28347151d030689684ef00aa0b842f4818d0936132c05380e301aa) (q (ReplayFast.packedGroup 6 0x122045c0171c3209540708f8480670c643ac8222802f005c89b803300320d441a980488113015491d808b248d00ce0498017006605e489b8089022609b2044c017006604540899137001a0b9416685ef0093015401dcf5b1e7e08947b44033802e05f4019913702f2024c01d81b104d900ee00682e502e6060c00b817d226e00ec0bc80931e7e09b46ca8d97059a0b448978f4b099a020c1ca83b9070e0edc7c194b11efe3b3411b8768806705f40498179002e44dc16c4017802e05f473f403180aa0dd404c401782f2022402a803104aa00cc00c80170092024c00181c71eb63e0c7c28f3f04da003417282cd0ca23d2a044c179011205f40d88033030d022601985e3012500c601980a100aa0dd41aa803080f7015423e4031814200cc02a837500920a5200bc0490066028402a801706ea35240544017809200cc05080550032095413180170d2e0a7200bc049002e01740188041078a020a018c05501420954019826300621a8412a80a1081500c602a80a104aa00cc131801900920a7200bc0550142095401982630032012414e86710d4201ec6db8031002e409c810842d1fc900c602a8ed71da23b9477680890b320d6a00bc0550142095401982630032012414e86a10ce2005c074817d1efd005e0448019002e027c7ea909b006245f450287e3001e535204fc601013a3f7c2cc963f08f102768be84152d3a194a03dc25500aa40948538eeb213245f420a80e90fca005c4018652809301ec12a8049006601543038f8480f701ec01980a100aa0dd405483510d3a0a5a03dc07b0066028402a809d06ea08ac08f8f3e813b01ec02480330142015412a82630ae63f7485081092132164c775809d214e53447fe82072e42174a04ec28522f9026612a826280f7012401980a100aa409412a8375023e1352024c0330142015430b8637015204240918291009201ec7d38ed72042166425484790f3e1e2cb68902729a23f9410390230b4a0f1489e407b811200cc02a80a10c2e02a4a9a803300aa028430b80a90c0e038c05580311e7d012601980550142185c31b81090152181c071804900aa028430b80a901c608bc7ad40498066015405086170152407c7e88ee30c0200c4b1c87970fba45f410c908d29a23fe2019c17d013a5becb5280a1007e012412a912d03d6162c03d8f691f0a3e0c7bd86010d0200cc056407b813a022401f81eb0b1644b4ac080a12df6012412a96a5013e05f47c280a700f60262053c09d2df6028401f804904aa07ac2c5817d1f0a1804044874921fa188a04cc00f04aa006402a80930006128c07790a90902004404c86c919f9027e04e803f03d6162c896958101425bec02496a501c6027c007808904aa00640498003014e073401980ab0f361e7c885878b06ce0dac24180af2142176c1998524815f024c300868122564292053c255014201540a3409f81425bec01f804904aa44b420581211ed23dec071800f013a00fc05096fb009200cc04491330155027602a817d1eb5012628180488117015491d91791ea9012602a804920a21174754405b8eb612cc31c405580aa0c5402a801900b60034371821d0486092411e848701164ad404e814d0c32027c0bc807302aa018c07c409f82ee027602a801900b60ba4177808b02c20034371847b0486171c04984e322ae0b6c38e823d00e60a8c0be826c8117015400c8085801a0b9203fc0931bda190415c8d7280ab0154042855f00b5015602d82f705ea14f402a85130b62002c0f7857f001a1b84372875d0962071202ac53d05ee0bd417482ef00fe121c049808b0eba0034258805509a615bc2bb857f282a108c0a981b321c602dc08c849304590156045800d0eba14f417b82f505de0f1c35d941503de400c04995b100aa0272045c319010b0d4403fc05b00fe157c02d976706fe016c042800d282a0c22042c08501160bbc3139767030d022e23d97670eb61d7428b847e810b11ecbb382f700fe0c6417784910eb60ba417a8517060d01fe03f824b00fe024c1a9808509f6022c171831305de1b8c06184e104120ad2045c07f010a13ec1a9811100fe14dc23d82f70c161632042c2ef00fe0f5c1a9818680ff003402d976706fe016c189958f061101e69af932c80b7016c218824280b70bbc18e809280ab024c6e68daf056635c2021c0c701b1001e0158006806f0a5c12840358282139c01b9483006900de1fe92f4806b362c9d28003006a1b5c0f381671f1900d639e84f0804f182c1b9401b8746003c2444015809240e2006c2e10036009c01b84ef01263dbc8b8954505de0b9c00a800d02b65d24ac080350db21d6c1898055062a010c39183311d1211dc16194271ba20764042811f0605010e04980031e22069416182bb02960cba01ac02705ce5d2400d8035003a17d201ac0370e460b8c01b802705ce5d248b8815b001a55147b7801b09de000c0e381850e3e022c9668043019a365c11b80351efd010e01380790ce20c6412a80370d7a009c173974900360d648b8800d2b020bbc179954505e2010c1298d99014d010e001801b038e0c6401b802722e20034ac0870f082e00dc013801b0006071c38f917102b655142778f6f030a022c18c825505de035c077401b806e009c27784870a960574021807f00b60b847b791712a8a0b9c29583292e86005400d800d02c6) (ReplayFast.packedGroup 6 0x1a8434b90791dc241bc055842d013a02a2017c003005e40e2030c0030126029c0f6809f012a09a42ad806101f1025604980a7013e1db43388035015602bc04c841300063f2483c8599040e17f404a817920e621b44358f1b0f9a213482b85570c3e41ecb5e87490b461c8c89040af80060a947e440998006026204fc00303da197c04f8697015b1f1c7e4409f8006027a053c0030f6e02b204fc26901fe03e2049c093013e02ac05380ad80063fcca788063066e56843d28266815755dc14a40a7814e027c049876d0ce200d40018fc920f2393c2fe86f7292a02a680c823f1d6d02562fe8094814f000c7e48003013e19c401a80a7022e41e475b85fd2929029e04f80030ce200d46ed90790d4617f4a4a8eb701fe196446e84ed07c617ac0ae8907023a4b3204fc003012600d432f86970d32527c7e4805b20e641bc7f980771c9e026607f805d1f26099a04ac5bb0c99018600183f9022e03fcad988dd0d4e0f8c2f580608127000c1348087011700cc2564057800641e47708ff300ae07a2044c003042d018608e92288067000c1308091075a08840308032810f585c0018559274a03740fb8ee080e3083c2564035800641da00fc003001e1d0c2a4801f006a021c044808b00e2024c13481030c1614cc2c640938006003c00f8035010e022404580710126025475985410c3a362c0024095814a00b2038c743000618bc132809501ba53bc73280711db102562ac84a70a66229c04a96ee8127362c4a5408b810e362c0b34089810e362c0b380030a921d0c043853305120224045824b0c41022e00185490e86007c04380c7011213a41a685330512003c1258c8d0cce56242c64089800613a42998289064e0982043c0350077000c6954035802250ac400401f803e1d0c2a480350112021c0e381f52e0e163c0b3803b049600ca043c53b0e86063ca0f808724a615ea044c01f001e0d2400f81c7006a152429d80031b0a000c0b3867501ce19ba01ac00323f1007e001874309d214d4bb4957b07fa00d4348869f0696007a01ac00309e214d4abd85a9006a000c0b385352af615240739284810f000c19a84bf097a14fc98340858006516203fc0031f1901f60018dda806b00d4211407b800641ba03cc003202d00ee0e3803a80cb000c0e58ed880b7000cb7583ad02650156001928e809f000c70940338006071c157403180063dda010c0031c9d007600181328037000c977401580060052006c4e303660592001c00d0005005e3218a6a8007007400b801900360c54049800300ca200200dc01b2e06008200ec0170032000c257801b801a006c52980170032006c0438a8e8037005c00c80031002003c00b82c100320c542a04017803a0c6439e80930a76005c00d93d907e21d6c018845b05e201fc8b686131bd500c600b801b0806007418c875b27b2008405c853b0e7a024c45986570cba0c848b6401b8042005c00e83190e7a015460785910326022200bc021003a0c6400b803100aa00cc05486350c5618ec00d40318a761cf424388f700964bcc0cc401b803a0c6402a80a90eb611bc018848700364ad42f0811d067623b42e5817a8037007402a80cd0cd6006c12f40178066007418c805501521d6c03d86350c5618ec237853b0e7a005c24380930006116c17882e70c2607cc1ee83e907da0f8406682c9009e06bc04282a900f9012609281a68067007418c853b0315007600e802180920d4c024803300aa000c0e3800d00b60a3c03c83190042022c30140218132016c16a807904e6008418c80490006071c147800d00660154ab48d591016128490b843928e602a456d875b2445026602d82d500f209cc01083190092000c0e3828f09b255a46ac84c11016033490b947301322bcc1e18ade8133008402d82d500f255a4404883d09b2130406683190e7a15449c7402180f20c640248003038e016c14782d5001a00cc02a809300422b2457c95690dda202441e88db15d6022e21c8475015101e618a800310020124001800d038e016c147861104aa0b540198055011618dc89680790132136402a827909824b5204cc255051e005c02a8acd04f23aa4828900b06ba390a045c0490006071c02d828f001a2a6c13580490006071c02d828f001a2a7414082c080f300340498a7d08b229fa032ca9f15364a5454e405b8092000c0e389f101090126019801700aa39fc7ad8e19009201940728ecd00b6135479f82551f0a5b343f087cd2df222bc5f5917b1f05016e0198e7f002e3864024806501e23da402d824c80cb0b5485983c880b700cc0248055052a5d62024c05500320d44bac403380ca012404c805b001a005c0498d951b2e00cc9af92af04da06c409e82e7099a01e427182a680673cfc00b8e1900aa3d6c019825304aa0c54b058f852322180403a867106d100ce6cb80550066069a032c0490132016c00b805500ca094c12a8f5b1e7e582c7c294b701150196024809900b60c642c281f50e7a303c1f88403291e0e7ca248064813309642c893d90b65016e0bb804900b6026400181c729b6003404f847b0a6e54a41fb83ef062a063cb128520813f0c54371409980b6094c0248003038e024c0bb84cf010a27c4296405b8092536c18c873d0446016c94d819680b70124a6d8003038e063c006805b13de0222024c353003201540d393d906a2)))) (q (q (ReplayFast.packedGroup 6 0xde1488031023e000200dc4690169000600081c500360464000401d9526003c0cf401b80b6006c00e81af0092000200dc1af0002006c01b80498d3e1a740014037803600dc000401b8002064c0d7801b0006000434c80350092008403b81ed01f2029c0198e6f0839006e00d8035009200042d381c50b02016c35080a9013e00cc03d842d03d6026202dc193000101260009115038a016c02481af09e6000a02dc001035e064c279869f00050166244800f03ad01162eb842480030164022840300b60004038403d8382003c571400180b600f40228059011a019400185a10002009c202806121d600a2000c08d008a01641258000811b01649ec804480c3055406b8133015a0e6c11280dc80b700f4022805900b600a423980b0807b011402c802d00ca00f4046858f00c1021e864802880cb01141fe8058808b01640438045014a05ac203803501560294016806501d600ba052c0a500b206bc058c0b700a502ae0588229015502de24f8002814b11b405240ad81de0e6c0564059802a051c02c843f016e029402c40b7816e01640f8812b08521aaa05bc0590aca04ac34d80a588d601c202cc02d01e2016405880b709fa09cc13b80a5006a06e40f8c3f50d3605920f4c465005105962328165005100ae03b802b0052029c01083a100f501de0538021041a027a015c395000619c403b80e3052248c405380df004200ac04f4077838a00b40538021013e01ec07980a9049e07a406f8077006907b60d781648057164c01583fa83d7043401841e9838a095a05cc0b901820e64074405b80b60592001c3d10005079e128840a83cb0e1c01441dd8dc602720e9c4e50051018e0e980090026018c11c4115807e53a42b681ea803f035408a80d88007000c01440198032007a01bc019006d076e00c854083b3006420c410b8032042a0ebc0190745073e00c9156839b006464641c78032071a0e5c0191251072600c8924838b006414a41c18032339a0dcc019159506ce00c8c3c83630064590416380320ce20a8c019188904ee9e1842e81af02c406b8225015504de15180728167391410983ea800f001c0b1836d01660914298831c816700640d7800702c60db41b88397053213b41228151241a400c979813702760c8431680b326c20ab41724163835e058c0108073005201bc0164007835e154c0039685027a01ca003c00706da06bc1cb8553036217b437141b18d46203c33190cd08564442003c1af02c60e5c00341afa46201cc12281d901bd069624986e6834713ac774413183a656740988f14833f006461c4081810200a20cec3d1005106660a38015129601fa07dc0190bf1009601280fa821f043c0bf419787ba4d940144191a57e01ca0bfc0191881005e00c8016805b006401640298052006461b4073803201ca02dc69b00b5055605c80b1073603a20a7c019029d031606282b901390506037802081e300bc07880a880b703e4010839b00f500eeba48385007613bc37e848700b61ca40c8868f05f203540aa814080b7006439180a7007600bc24384ef0c620b842a481fb0416027a01dc48709de1bf4063817f0e520e14ba180190d26016c148803a80b75d9c02d4195803230920c9c019052d063e00c8c428233046401840e780a244a49a1408b8032200203cc019151d001600c800480a70184043401980620d5c029801900fe00c41ab80530032021c125807880fb14ec045807c80f3014c00c81cf00f101f6000807d01cd021e017808701bd014e9d28052831b00d405386730065014e00c976b00a5000e00181da8317000c19f418780060c5a0c2c0030ced05ee001873282e3000c31f4169800606520b3c003065900f6001803c82cb000c28f4163800614ba0aac00303e1054e001834a80d7000c03540fb800603ea0a5c003053501660018058817f000c05f414780064a120a0c0030b2d04f600192fc8273000c2be413580060992099c0031f8104be00196bc824f000c1344121800658d208bc0030b3904460018e2c820b000c7f64103800618ba080c0031d6103fe0018eac81f3000c83540ef80064042074c003205d0386001876681bf000c7e440dd80063efa06cc00304cd035e0018e2081ab000c13040c580063c6a061c00320d9030600190328173000c81840b7800637e205ac0031ebd02c60018e3e815f000c18640ad8006404a055c0031c7502a60018eb6814f000c839409f80063fca04ec00320f502660018ee0812708d401a4087846600d2028c3dd288d000600180510aa65baca3090170c6a04649fe800080a3000c04380510aa65bac31a8166811f000c31783fd04c1014600193a50aa614ec39e9461202e022c0288ddb011e0c42045c0031bbd021e03c85528003000c327800080e3000c00040618006349a02bc0031a4e0e5a029c00300a100ce0019078805f000c81c4007800600bc03080870ce200d47e48ee11c9e01440198295000e41e402992fd01323fcca8486f480a717f414a8074800f000c72780531f921a5c34c92fd20e641bc07680068067000c0438fc9005e393c134803300e240e2017c003005e3fcc95a94e6805f000c043802f00ae022c1344057800607b4030876d0ce200d40498fc91dc2015c839869900b616e483784a91d6e0724b889018805f00bc04cc093012b000c0564093800601843b68671006a) (ReplayFast.packedGroup 6 0x3966ad8d4b01ca358a044c0890335025e04b805d01b502260ac8671225a05ac044410bad4a01c207ac03700e103ae9b3808a818309e40224043808602ea04ec2fd0009005e16885c2801f003c00b4055801e0e9a025c00f021500ae2d5813280473aa40798e428023169c0b3400d83a6137408c4007801e001c00280550816054489681d900e600ac04e804b001a096c2ed8023003e00a40b5811f05b10036025809d00561bfc039812d000e0154205912d01b20a6401c80050af215b42438c850dce123c29b837901d6122c20685db0a1e0f84098817b225e328c006953f273a004402c90a28097015420585790ada04b40d280550816012c979802b0ada068c04e912d02da003c0bc807303b215e417090ad064202b68ce817a813b00ac02a840b0ada030404e804b034604649798537081a143c08a409d801e00ac0ec8055081644b43918064805704b40154055800e0014096809d00aa01da04ec007000a027407a85c1015903d600385190009027605d800702d500ae007807703b24dcc08786c90139001e6c591f71d2600dc003815f0199001e74982450af215b40968007025e03d40b9802b0af215b40968537093905ce0978179000504be0038e930ada011c0978173023201840118179005105ce74980371b1647dc075815f82be01ea097c073008e100401b91f71b1615e42bb856d025a121c09780eb02be01bc0ba8e5702e6020c1c885bd135104be89682450af215b4015c6e700c9001e351840b225a09142bb856d025a121c097802b26e601940bc8006825f15e42b6812f034a0c72015c70f0b9a3a4c205912d01b206bc338856d043a0be42e7817f03464c7c015417f801e172c2e485790ada121c32d812d0ba211ec1bc828b021505460a8840a82eb003c2a594c7074e35820afc43d0389010e007804282a344b4093414d888a00f206fc16b024d02de070807983d205aa022c00f00f1010e13f807880231474287851505f24e743bf400f82be010c008800f018e02dc0a84043802215340228043021d01160bf80111b161c3c06f814d1a521d4c9b985af28e201120a6c0111b16001406f85d709ba05342ff8424829b0534022c0111b16001402280de829b037c23d80110a8a1c3c26e8d8b28e204560b693e081bf11ec00885330a8a1c3c0af8743105e05fc26e8487022a037cac78175023a00940a641758022037c07580b50a66067c26e85ff02ea06720bfc0b702bf109c0084151839a077208bc3dd25b20e042048041023104560758e4081bf03ac3a940dd8ce205aa012c15f0049004600781b301ba0044a0c40dd801e053c0d990af1082435c41f81b101ba0544932819505c20914952817e81bb134400780b7031e476c122407582de00c2035c07500d63baa03ac1c1047d01ae0c48eed11fe01ac92e801c80d7045c2fe81890ce210f40358e051ac63b446b2811500ea081406e80df1da60a34a87406b80d6045676881151dc50626002843708920624221801c838b111c01e41c189ee00020dfc5ad004e091a0dcc5c1069d06861a785c50b821ba208ac5990acd035606a84030205006e00d81150ca9034e069800481ff030407f419f83a602d42ae40e387ba038a02fc05f0105066e6c5800483330e5c002418b8b5e0462012c025099903fe01180fe8313079421940e383ca10ba041c0e30105036e07180da82df038c0e3416b81c6077a094c0e3038900b6094802c81c303840164081810200b205dc0bb0059056e236802c82b311ac016415588aa00b208dc11b00590496092802c821b0434016411f823e00b2091c1230059052e0df802c819f033c01640d181a200b2089c1130059032e065802c820f041c0164109821200b201bc037005905260a483de816701b4059401980fa0662008c0110031009e03e8026829301f430d414580fa129a0a1c07d0b0504ce03e8372825b01f42a9412b80fa16da090c07d06c5020e1ca808282330e541bd4101872a17da014c3d5005103fe1e6802881f70f3c01440f9889e00a2078c3bd005103be1df802881d70db401440e986e200a2070c4670051037e1e0802881bb0ec401440d7875e00a2069c5ed005103362f28028818b17ac01440c18bce00a2035c3c5005100ee1dd8028804b0e2c0144023871200a200fc4eb00510066012800f032a091400c810f09b221446c3884300ee20f403e92090d7a110200cc00f036200940ca801901f601f436c8440803309140ac85290dfa00ec00280190efe0c6c3e1937f028643dc8cf883f0a9e00a200cc549094a001429b874308f620bc47a8023000200642da84ff083e007a011c00f0312115c035883f108243dc8db8023034101ae29493970a9e00b406980288047003c47a81890396072422b852926c6066c0a18149028a008c93a812d00390096012807705c2043c0078211001e4a5495a8150806701640194025801e115c03e873d00d60092019c66b0065019e03381fc817f432484d843b005102de03e80be816b118c01440ad831600d2024c6a70091026e095802c80b30164066400d88f61314006815b0136036203ec0ad0002192403e40b181fe037411880e8815b14ec39e80e0815710ec00e409381fe024c07440a58182024c08040998d5a0012046c0010246071203bc1db1539019606280de80c313b4014405b8242052a024c16f0009)) (q (ReplayFast.packedGroup 6 0x28a006c00700e6169c001801b001a114c0b5400d800e15d400081e300120e041af80730b4e006c11d93dd0352000c02a8ecc800f00c4006800702fa01c2006c0070006000400481e9072e0784473800f001a061c09a81d10d321a8430a8013021e06ec2f4890502c900360b7854b00e60034350823b0026043c27782e12b3a0252009c6a102fa02ca007c14f02dd003613c802e800f000c6c5800500e609f405a806f000e05ac72140078a6605f4a4e4001811a0004029803f03a2000c00a8053098600340368437000e05bc0ae800f028e028402685890026032418d80fd0f5a011200ac2730089003e02986490006014c261800d0ad200642298097035e14f40b7815d06be024c20781b70a460c6c02984c3001a029400181e9073a022c1418044800f001c047856902d1001e001800f000e114cbac80972da9003e001804d0122003a006c07d00ee000c6c580b508a2001413b861d002a031c08785d7001a0ff48244015800a09dc01d400f87fa069a003c60f037e5d62001c0070006056c00280e100e6176c053400d830a06fc05240078baa000c0ad815902aa038421b8007024201dc00e808b2866210c40e8c0500da01c2003c00302b6056408a800302b6001c05d81590216049a003c5d50006056c00280e102b210dc03e807701fe18743468877242e50cc0454003804e003401b80050006001c222843b002a00f2003c00d006e0014003812100ee003c2ea861704d6009c3468877242e50cc0458015801e003401380db006e0402007c003001a00dc00280270156003401b8027000a01cc2ed80c2800f009c00680370006001c00280730bb600ca003c0d7081616940068037004e001c1a740038006003401b802701ae003c20585a50341003e001800d006e009c2d081a08007005400180d707ba0054204800d02124d0c32280370a46003c002826b0052009a00ac00d006e001401380d7002a010489680730bb600ac741818b02f2096c122402b804e003401b8005002a01cc2ed83dd02124d0c217837d0c8a01b41b2800f04d6185c343887710420ea426b808a802b005489683dd010600ac03994cf009d00ae06b802d0a8e1ba425a84c9097601cca70804e805301cc27c808a802b0034086805107ba020c8968122801f0f7400685330ac6043409d400d81ae016c00a800f005614cc2b08151001a19ac1628ea701ce44b40838136801b003c06b802b02a216ac04d976d220610d4044800d28f200a2015c00f00b60054013802b008e0212015c01500b6003c06b8153004e01fc3359105298a054489680e70856070c1ff82c51d4e04dc2e48117030611ec48e400f80b6035c00a8027081600ac753800f017100ae00a805b006a00ac002809f0096012201ac02b00b6035c00a85330136102402583dd0cd60164842402b81ae039402d8015000a00d4081802b0a8a14cc18083dd0cd6016405f801c8057035c01a840b00560e04072805b002a009c0568163015e021604480850dd20e341a740af82c219ac09c82c51d4e0bec0c18136815b005402d80d7013e19ac09c80d100a1027e00a805b004e02140689342810b001402c80b1213500d600a8085021600d2042c0d7002a021420581bf2362016c04d8163059602ba015c0d70816005401580268137052c2b140858a1a05240ab405b802a016a015c1470c1606fc0a1802b0109005606b808100a6051c00a809f0aca026a04fc4c301e102061cb815080b7009c06b80050032016c007819080b7035c0a8815307020e9408e802703725a1a01ac0fb000900ce05590948053544c04d402780661d0c01980d7004e03d40a8802907020e940a9845e8067009c014819701ae03d40a88397006500a601380d701ea05441cb838102a600d407183dd03ca033c0658061010203bc014912d01aa03a41ff85c112023a9c0ff805a806b035c01a800501ea003c039809f225a102c47480ad2582043a04fc0d7006a03d408192e30405025604a809e81eb03d408f803081eb021c07a40cda25a079a01ac41b2846170414f88e9019a102a013c027006e064a013c0d7004e06bc2058057004e035c0d7840b0c5218cc2cd8146804f035c002802705fa035c01a812b11d2051430280e30206032c0f7403581ae102c9188126804f001403e80770c3a00d42d080270a86040a07fc2750089035e05d80d7000103ee01780a70d0a01ea078c6ad0c92014a077c061010203ea072c5070a2a102206dc7272ed9035e0898030819b44b406c40b18876053203fc015028a01fa042c08501620e6408240ad803e03fa041c38f019e10ba02ec05d01050276066800481131aac04e4049a10a40f433e907e808f16ac2d28048807701649de400980e6002407880ef225a05ec8968009007603bc06b80f1001712ac0058de305fe352a005c28d2b39002689680310012046c09283f5024d00260188089225a05bc2a5812f0262002408c85a5016601cc088810f02f613bc17081fa801344b41f983f5008e002c004812f011200c40b7815d0a9601c493981670166036c08780e509de059c03980ad024504c61fa812f0062022489683f707e60f9c1bb80d908f605bc0ae81310a960c04983413183aa138c23d816f02ba152c0d5821f027e46749f0817b00e504be0be80308167396c039404f8166013a091c07303fa05ea08ac12300e1) (q (ReplayFast.packedGroup 4 0x1bc0308019003a02740cd80110a9600a4000807b01e603b407b8031015205dc243802f001e001c094823f032e44940358171035a3c9c009801700490026039800100060664004801b04de411c24f802280530064039800301a605040bc8723048a5a940324019806200a40de817d003100a6000800302de0604bb640278006112c22480870115007e0cd801180ea000a003c001000623fc09480cc8003000c0398001018200ba000c0070002093c03980bd0006007c05b805f004e004404a402781ba000a00fc0070002093c001807900e601bc06e80111a9635340bd80b3021e13bc0e740058102001200ec0c50009006e02b8004803319c40384013836a0012008c6a10009003e34b8004801b1a8c00240098d3a0012003c003001a07a40008007070201cc037801108a600242b69135001e078c02e8020801f036404b817a801b00040028007070215bc2b6800300e6037c2d385b1014e176c2ec80f9021e007c39486fd0cca0632004c001000e0e040068127001e0064000800707020034093800911ce000c6c581e9002205bc2a580730ada004c08784ef00ce025200cc001000e0e04004835f000600642298ecd2e16015200cc007000200341c08127001f05ac001400d801a01cc001800f03d201bc0be8020801f000c0b5800302fa) (ReplayFast.packedGroup 3 0x4c0058001001e002400c8005001a03340cc8039000e000c0188073002a4c7c02f8010802b05eca7a94cf05a6018a009c019003d002e000800f00120064002800d019a001c030807300620044a6894cf00d2002a008c001001e002400c8005019a001c0be817a801b002400c81990002001c006400f8002001c00780090022066404c4011801e00040088027208d00460048042801f0024127800700e604bc09e4009801204a40014009800e00040d78009025e0672004c1af000e000405c80150005001e09785d5025a00a408780210032002400386bd0e26221490b819b01d601da003c00300e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34155 : (runProg 6 (evenMask 217) (s34155,get4 s34155 0) p34155).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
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
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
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
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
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
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6345 := (m.poolC false [17, 63] [40] 0 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6347 := (m.poolC false [17, 63] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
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
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h30 h64 h76 h78 h84 h87 h90 h92 h93 h102 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u28 := (R u92 Z1413 92)
  have u29 := (R u93 Z1466 93)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s34155 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3609,(R (R Z7566 u64 64) u128 128),(R u1 Z3 1)⟩,⟨(R Z988 u87 87),(R (R (R Z4813 u23 23) u87 87) u90 90),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u102 Z1987 102),Z5477,(R u102 Z1987 102),(R u102 Z1987 102)⟩,⟨(R u49 Z2688 49),(R Z6732 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u76 Z185 76),Z3861,(R (R Z7811 u64 64) u128 128),(R u76 Z185 76)⟩,⟨(R Z1222 u23 23),(R (R Z5087 u78 78) u84 84),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5608 u90 90),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2853,Z6932,Z2853,Z2853⟩⟩,⟨⟨Z381,Z4248,Z381,Z381⟩,⟨(R u93 Z1507 93),(R Z5190 u78 78),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u45 Z2311 45),Z5782,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u107 Z3035 107),Z7194,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u92 (R u76 Z610 76) 92),Z4582,(R u92 (R u76 Z610 76) 92),(R u92 (R u76 Z610 76) 92)⟩,⟨(R u43 Z1792 43),Z5307,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2516 113),(R Z6250 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3263,(R Z7389 u16 16),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3658,(R (R Z7622 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R Z1091 u87 87),(R Z4837 u90 90),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2028,(R (R (R Z5519 u23 23) u87 87) u90 90),Z2028,Z2028⟩,⟨(R Z2757 u38 38),(R Z6784 u30 30),(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨Z247,Z3883,(R (R Z7845 u64 64) u128 128),Z247⟩,⟨Z1254,(R (R Z5115 u78 78) u90 90),Z1254,Z1254⟩,⟨(R u43 Z2213 43),(R Z5639 u90 90),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2885,(R (R Z6970 u64 64) u128 128),Z2885,Z2885⟩⟩,⟨⟨Z397,(R (R Z4375 u23 23) u87 87),Z397,Z397⟩,⟨Z1582,(R (R Z5225 u23 23) u87 87),Z1582,Z1582⟩,⟨(R u109 Z2328 109),Z5849,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u92 Z3087 92),(R (R Z7282 u64 64) u128 128),(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩,⟨⟨(R Z746 u16 16),Z4698,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1856,(R (R Z5340 u84 84) u90 90),Z1856,Z1856⟩,⟨(R u113 Z2549 113),(R Z6314 u30 30),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3382,Z7415,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3759,Z7673,(R u65 Z65 65)⟩,⟨Z1125,Z4887,Z1125,Z1125⟩,⟨Z2058,(R (R Z5548 u23 23) u87 87),Z2058,Z2058⟩,⟨(R u102 Z2780 102),Z6824,(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨Z300,Z4016,Z300,Z300⟩,⟨Z1360,(R Z5137 u78 78),Z1360,Z1360⟩,⟨(R u107 Z2235 107),Z5670,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2950,(R (R Z7035 u64 64) u128 128),Z2950,Z2950⟩⟩,⟨⟨Z455,(R (R Z4414 u23 23) u87 87),Z455,Z455⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R Z5246 u90 90),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5970,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u109 Z3145 109),(R Z7307 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u76 Z820 76),(R Z4761 u78 78),(R u76 Z820 76),(R u76 Z820 76)⟩,⟨Z1877,(R Z5377 u84 84),Z1877,Z1877⟩,⟨(R u113 Z2602 113),(R (R Z6448 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3463,(R Z7455 u30 30),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3811,(R (R Z7729 u64 64) u128 128),(R u65 Z118 65)⟩,⟨Z1143,(R Z5068 u78 78),Z1143,Z1143⟩,⟨Z2085,(R (R Z5575 u23 23) u87 87),Z2085,Z2085⟩,⟨Z2827,(R (R Z6883 u64 64) u128 128),Z2827,Z2827⟩⟩,⟨⟨(R Z352 u87 87),(R Z4173 u78 78),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u92 (R u76 Z1449 76) 92),(R Z5172 u78 78),(R u92 (R u76 Z1449 76) 92),(R u92 (R u76 Z1449 76) 92)⟩,⟨(R u107 Z2271 107),Z5759,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R Z2994 u90 90),(R (R (R Z7144 u30 30) u64 64) u128 128),(R Z2994 u90 90),(R Z2994 u90 90)⟩⟩,⟨⟨(R u107 (R u76 Z548 76) 107),Z4492,(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5280,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2485 u128 128),Z6148,(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨(R Z3205 u128 128),(R Z7336 u16 16),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z908,Z4782,Z908,Z908⟩,⟨(R u109 (R u102 Z1925 102) 109),(R Z5416 u84 84),(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨Z2651,(R (R Z6628 u64 64) u128 128),Z2651,Z2651⟩,⟨Z3521,(R (R Z7488 u64 64) u128 128),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3616,Z7574,(R u65 Z19 65)⟩,⟨Z995,(R (R Z4821 u23 23) u87 87),Z995,Z995⟩,⟨(R u102 Z1991 102),Z5496,(R u102 Z1991 102),(R u102 Z1991 102)⟩,⟨(R u113 Z2713 113),(R (R Z6763 u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3866,(R (R Z7826 u64 64) u128 128),(R u1 Z200 1)⟩,⟨(R Z1226 u23 23),(R Z5099 u78 78),(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨Z2177,(R Z5613 u90 90),Z2177,Z2177⟩,⟨(R Z2864 u64 64),Z6938,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z385,(R (R (R Z4260 u23 23) u84 84) u87 87),Z385,Z385⟩,⟨(R u93 Z1515 93),(R Z5196 u84 84),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u109 Z2315 109),Z5786,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u107 Z3044 107),(R (R Z7214 u64 64) u128 128),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u45 Z622 45),Z4600,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u107 Z1818 107),Z5312,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2521 113),(R Z6270 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3325,(R (R (R Z7397 u16 16) u64 64) u128 128),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3688,(R (R Z7632 u64 64) u128 128),(R u1 Z36 1)⟩,⟨Z1099,Z4846,Z1099,Z1099⟩,⟨Z2038,(R (R Z5525 u23 23) u87 87),Z2038,Z2038⟩,⟨(R u102 Z2763 102),Z6790,(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨(R Z269 u38 38),Z3926,(R (R Z7851 u64 64) u128 128),(R Z269 u38 38)⟩,⟨(R u93 Z1292 93),(R (R Z5122 u78 78) u90 90),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u43 Z2222 43),(R Z5646 u90 90),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z2890 u128 128),(R (R Z6981 u64 64) u128 128),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z401,(R (R Z4383 u23 23) u87 87),Z401,Z401⟩,⟨(R u93 Z1601 93),(R (R Z5231 u23 23) u87 87),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u45 Z2333 45),Z5858,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3099 u128 128),(R (R Z7292 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z750,Z4716,Z750,Z750⟩,⟨Z1861,(R (R Z5347 u84 84) u90 90),Z1861,Z1861⟩,⟨(R u113 Z2553 113),Z6334,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3393,Z7423,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3763,Z7678,(R u65 Z69 65)⟩,⟨Z1129,Z4900,Z1129,Z1129⟩,⟨Z2068,(R (R Z5555 u23 23) u87 87),Z2068,Z2068⟩,⟨Z2801,(R Z6849 u30 30),Z2801,Z2801⟩⟩,⟨⟨Z328,(R (R Z4125 u78 78) u84 84),Z328,Z328⟩,⟨(R Z1383 u28 28),(R Z5152 u78 78),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u107 Z2239 107),Z5691,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2959,(R Z7063 u16 16),Z2959,Z2959⟩⟩,⟨⟨Z476,(R Z4424 u90 90),Z476,Z476⟩,⟨(R u92 Z1652 92),Z5253,(R u92 Z1652 92),(R u92 Z1652 92)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6012,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3158,(R Z7315 u16 16),Z3158,Z3158⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4766 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1882,(R Z5381 u84 84),Z1882,Z1882⟩,⟨(R u113 Z2612 113),(R (R Z6490 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3488,(R (R (R Z7460 u30 30) u64 64) u128 128),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3818,(R Z7777 u30 30),(R u65 Z130 65)⟩,⟨Z1147,(R Z5072 u78 78),Z1147,Z1147⟩,⟨(R u102 Z2089 102),(R (R Z5579 u23 23) u87 87),(R u102 Z2089 102),(R u102 Z2089 102)⟩,⟨(R Z2836 u87 87),(R (R Z6916 u64 64) u128 128),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z357,(R Z4188 u78 78),Z357,Z357⟩,⟨(R u93 Z1494 93),(R Z5177 u78 78),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u107 (R u76 Z2275 76) 107),Z5770,(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨(R Z2998 u90 90),(R (R Z7166 u64 64) u128 128),(R Z2998 u90 90),(R Z2998 u90 90)⟩⟩,⟨⟨(R u107 Z557 107),Z4508,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1755,Z5284,Z1755,Z1755⟩,⟨(R u49 Z2495 49),(R Z6172 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3209,(R (R (R Z7342 u16 16) u64 64) u128 128),Z3209,Z3209⟩⟩,⟨⟨(R Z932 u84 84),(R Z4794 u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u102 Z1972 102),(R (R Z5421 u23 23) u87 87),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z2665,(R (R Z6708 u64 64) u128 128),Z2665,Z2665⟩,⟨Z3545,Z7507,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3632,(R Z7598 u30 30),(R u65 Z23 65)⟩,⟨Z1002,(R (R Z4825 u23 23) u87 87),Z1002,Z1002⟩,⟨(R u102 Z1995 102),(R (R (R Z5509 u23 23) u87 87) u90 90),(R u102 Z1995 102),(R u102 Z1995 102)⟩,⟨(R u113 Z2720 113),(R Z6767 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3875,Z7833,(R u65 Z226 65)⟩,⟨Z1243,(R (R (R Z5106 u23 23) u78 78) u87 87),Z1243,Z1243⟩,⟨Z2200,(R Z5619 u90 90),Z2200,Z2200⟩,⟨Z2869,Z6947,Z2869,Z2869⟩⟩,⟨⟨Z389,(R Z4306 u84 84),Z389,Z389⟩,⟨(R u93 Z1547 93),(R Z5204 u84 84),(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u109 Z2320 109),Z5801,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3073 u64 64),Z7234,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4620,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u107 Z1830 107),(R (R (R Z5330 u23 23) u84 84) u87 87),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2525 49),(R Z6278 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3353,Z7403,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3710,(R Z7654 u30 30),(R u1 Z41 1)⟩,⟨Z1107,Z4861,Z1107,Z1107⟩,⟨Z2046,(R (R Z5529 u23 23) u87 87),Z2046,Z2046⟩,⟨Z2771,(R Z6797 u30 30),Z2771,Z2771⟩⟩,⟨⟨Z276,Z3984,Z276,Z276⟩,⟨(R Z1304 u90 90),(R (R Z5126 u78 78) u90 90),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u107 Z2226 107),(R Z5650 u90 90),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u113 Z2921 113),(R Z7004 u30 30),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z405,(R (R Z4400 u23 23) u87 87),Z405,Z405⟩,⟨(R u93 Z1610 93),(R Z5235 u90 90),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u109 Z2356 109),Z5865,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u45 Z3113 45),(R Z7296 u16 16),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z773,(R Z4751 u78 78),Z773,Z773⟩,⟨Z1866,(R Z5354 u84 84),Z1866,Z1866⟩,⟨(R u113 Z2557 113),(R (R Z6347 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3451,Z7430,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z88,Z3773,(R (R Z7684 u64 64) u128 128),Z88⟩,⟨Z1134,(R (R Z5057 u78 78) u84 84),Z1134,Z1134⟩,⟨(R u102 Z2077 102),(R (R Z5567 u23 23) u87 87),(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨(R Z2810 u23 23),Z6858,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z335,(R Z4142 u78 78),Z335,Z335⟩,⟨(R u92 Z1390 92),(R Z5156 u78 78),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u43 Z2243 43),Z5700,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2973,(R (R Z7081 u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z4449 u90 90),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u92 Z1662 92),Z5270,(R u92 Z1662 92),(R u92 Z1662 92)⟩,⟨(R Z2457 u16 16),Z6044,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R Z7323 u16 16) u30 30),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4771 u90 90),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1886,(R Z5408 u84 84),Z1886,Z1886⟩,⟨(R u113 Z2617 113),(R Z6576 u30 30),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3496,(R (R Z7473 u64 64) u128 128),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3826,(R Z7787 u30 30),(R Z162 u12 12)⟩,⟨Z1214,(R (R Z5078 u78 78) u84 84),Z1214,Z1214⟩,⟨Z2093,(R (R Z5583 u23 23) u87 87),Z2093,Z2093⟩,⟨Z2840,(R Z6920 u16 16),Z2840,Z2840⟩⟩,⟨⟨Z365,Z4206,Z365,Z365⟩,⟨(R u93 Z1498 93),(R Z5181 u78 78),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2299 45),Z5774,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u43 Z3009 43),(R Z7175 u16 16),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u92 (R u76 Z597 76) 92),Z4562,(R u92 (R u76 Z597 76) 92),(R u92 (R u76 Z597 76) 92)⟩,⟨(R u102 Z1770 102),Z5298,(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨(R u113 Z2508 113),(R (R Z6230 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3234 u64 64),(R (R Z7365 u16 16) u30 30),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z958 u23 23),(R Z4800 u90 90),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u102 Z1979 102),(R (R Z5426 u23 23) u87 87),(R u102 Z1979 102),(R u102 Z1979 102)⟩,⟨(R Z2676 u84 84),Z6716,(R Z2676 u84 84),(R Z2676 u84 84)⟩,⟨Z3551,(R Z7534 u30 30),Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3641,(R (R (R Z7604 u30 30) u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R Z1065 u23 23),(R Z4833 u90 90),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2018,(R (R (R Z5515 u23 23) u87 87) u90 90),Z2018,Z2018⟩,⟨Z2736,(R (R (R Z6778 u16 16) u64 64) u128 128),Z2736,Z2736⟩⟩,⟨⟨(R u65 Z233 65),Z3879,(R (R Z7839 u64 64) u128 128),(R u65 Z233 65)⟩,⟨(R (R Z1250 u84 84) u87 87),(R (R (R Z5111 u23 23) u78 78) u87 87),(R (R Z1250 u84 84) u87 87),(R (R Z1250 u84 84) u87 87)⟩,⟨Z2204,(R Z5633 u90 90),Z2204,Z2204⟩,⟨Z2876,(R Z6962 u30 30),Z2876,Z2876⟩⟩,⟨⟨Z393,(R (R (R Z4370 u23 23) u87 87) u90 90),Z393,Z393⟩,⟨(R (R Z1571 u78 78) u90 90),(R (R Z5208 u23 23) u87 87),(R (R Z1571 u78 78) u90 90),(R (R Z1571 u78 78) u90 90)⟩,⟨(R u109 Z2324 109),Z5813,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R Z3077 u28 28) u64 64),(R Z7263 u30 30),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4680,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1849,(R (R (R Z5336 u23 23) u84 84) u87 87),Z1849,Z1849⟩,⟨(R u49 Z2529 49),Z6296,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3373,(R (R Z7410 u64 64) u128 128),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3719,(R (R (R Z7659 u30 30) u64 64) u128 128),(R u1 Z45 1)⟩,⟨(R Z1121 u30 30),Z4866,(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨Z2054,(R (R Z5544 u23 23) u87 87),Z2054,Z2054⟩,⟨(R u102 Z2776 102),(R (R Z6805 u64 64) u128 128),(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨(R u102 Z286 102),Z4009,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1327,(R Z5132 u78 78),Z1327,Z1327⟩,⟨(R u107 Z2230 107),Z5665,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u113 Z2937 113),Z7012,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4409 u23 23) u87 87),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1623 u87 87),(R Z5242 u90 90),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u109 Z2361 109),Z5870,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u109 Z3137 109),(R Z7302 u16 16),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u76 Z808 76),(R (R Z4755 u78 78) u90 90),(R u76 Z808 76),(R u76 Z808 76)⟩,⟨Z1873,(R Z5362 u84 84),Z1873,Z1873⟩,⟨(R u49 Z2579 49),(R (R Z6398 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3456,Z7440,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3795,(R (R (R Z7704 u30 30) u64 64) u128 128),(R u1 Z102 1)⟩,⟨Z1138,(R Z5063 u78 78),Z1138,Z1138⟩,⟨Z2081,(R (R Z5571 u23 23) u87 87),Z2081,Z2081⟩,⟨Z2816,Z6875,Z2816,Z2816⟩⟩,⟨⟨Z348,(R Z4156 u78 78),Z348,Z348⟩,⟨(R u92 Z1395 92),(R Z5161 u78 78),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u43 Z2248 43),Z5755,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2984,(R Z7109 u30 30),Z2984,Z2984⟩⟩,⟨⟨(R u43 Z531 43),(R Z4464 u90 90),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1675 u128 128),Z5274,(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨Z2479,Z6088,Z2479,Z2479⟩,⟨Z3193,(R Z7330 u16 16),Z3193,Z3193⟩⟩,⟨⟨Z894,Z4777,Z894,Z894⟩,⟨Z1890,(R Z5412 u84 84),Z1890,Z1890⟩,⟨Z2646,(R (R (R Z6597 u30 30) u64 64) u128 128),Z2646,Z2646⟩,⟨Z3505,Z7480,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3854,(R (R (R Z7795 u30 30) u64 64) u128 128),(R Z167 u12 12)⟩,⟨Z1218,(R (R Z5083 u78 78) u84 84),Z1218,Z1218⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5588 u90 90),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2846,(R Z6927 u16 16),Z2846,Z2846⟩⟩,⟨⟨(R Z377 u16 16),Z4230,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u93 Z1503 93),(R Z5186 u78 78),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u45 Z2307 45),Z5778,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u43 Z3018 43),Z7189,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u92 (R u76 Z605 76) 92),Z4570,(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,⟨(R u102 Z1775 102),Z5303,(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨(R u113 Z2512 113),(R Z6238 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3258 u128 128),(R (R (R Z7376 u16 16) u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R (R Z983 u84 84) u87 87),Z4808,(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨(R u102 Z1983 102),(R (R Z5430 u23 23) u87 87),(R u102 Z1983 102),(R u102 Z1983 102)⟩,⟨(R Z2680 u84 84),(R Z6722 u30 30),(R Z2680 u84 84),(R Z2680 u84 84)⟩,⟨Z3566,(R (R Z7551 u64 64) u128 128),Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3613,Z7567,(R u1 Z4 1)⟩,⟨Z990,(R (R Z4814 u23 23) u87 87),Z990,Z990⟩,⟨(R u102 Z1988 102),Z5478,(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨(R u49 Z2694 49),(R Z6739 u30 30),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3862,(R (R Z7814 u64 64) u128 128),(R Z190 u84 84)⟩,⟨(R Z1223 u23 23),(R (R (R Z5088 u23 23) u78 78) u87 87),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨Z2155,(R Z5610 u90 90),Z2155,Z2155⟩,⟨Z2856,Z6933,Z2856,Z2856⟩⟩,⟨⟨Z382,Z4250,Z382,Z382⟩,⟨(R u93 Z1510 93),(R Z5192 u78 78),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u45 Z2312 45),Z5783,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u107 Z3037 107),Z7198,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u92 (R u76 Z611 76) 92),Z4584,(R u92 (R u76 Z611 76) 92),(R u92 (R u76 Z611 76) 92)⟩,⟨(R u43 Z1793 43),Z5308,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2517 113),(R Z6252 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3319,(R (R (R Z7391 u16 16) u64 64) u128 128),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3680,(R (R Z7626 u64 64) u128 128),(R u65 Z32 65)⟩,⟨Z1095,Z4839,Z1095,Z1095⟩,⟨Z2029,(R (R (R Z5520 u23 23) u87 87) u90 90),Z2029,Z2029⟩,⟨(R Z2759 u38 38),Z6785,(R Z2759 u38 38),(R Z2759 u38 38)⟩⟩,⟨⟨Z249,Z3884,(R (R Z7847 u64 64) u128 128),Z249⟩,⟨(R Z1275 u29 29),(R (R Z5117 u78 78) u90 90),(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨(R u43 Z2214 43),(R Z5642 u90 90),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2887 u128 128),(R Z6973 u30 30),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z398,(R (R Z4376 u23 23) u87 87),Z398,Z398⟩,⟨Z1591,(R (R Z5226 u23 23) u87 87),Z1591,Z1591⟩,⟨Z2329,Z5855,Z2329,Z2329⟩,⟨(R u92 Z3093 92),(R (R Z7286 u64 64) u128 128),(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩,⟨⟨(R Z747 u16 16),Z4702,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1858,(R (R Z5342 u84 84) u90 90),Z1858,Z1858⟩,⟨(R u113 Z2550 113),(R Z6316 u30 30),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3388,Z7418,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3760,Z7674,(R u65 Z66 65)⟩,⟨Z1126,Z4888,Z1126,Z1126⟩,⟨Z2059,(R (R Z5549 u23 23) u87 87),Z2059,Z2059⟩,⟨Z2782,(R (R Z6828 u64 64) u128 128),Z2782,Z2782⟩⟩,⟨⟨Z309,Z4036,Z309,Z309⟩,⟨Z1371,(R Z5148 u78 78),Z1371,Z1371⟩,⟨(R u107 Z2236 107),Z5671,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2952,(R (R Z7036 u64 64) u128 128),Z2952,Z2952⟩⟩,⟨⟨Z459,(R (R Z4416 u23 23) u87 87),Z459,Z459⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5248,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5972,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7308 u16 16),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u76 Z821 76),(R Z4763 u78 78),(R u76 Z821 76),(R u76 Z821 76)⟩,⟨Z1878,(R Z5378 u84 84),Z1878,Z1878⟩,⟨(R u113 Z2603 113),(R Z6458 u30 30),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3464,(R Z7456 u30 30),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3813,(R (R Z7732 u64 64) u128 128),(R u65 Z126 65)⟩,⟨Z1144,(R Z5069 u78 78),Z1144,Z1144⟩,⟨(R u102 Z2086 102),(R (R Z5576 u23 23) u87 87),(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨Z2830,(R Z6885 u16 16),Z2830,Z2830⟩⟩,⟨⟨Z353,(R Z4175 u78 78),Z353,Z353⟩,⟨(R u92 (R u76 Z1458 76) 92),(R Z5173 u78 78),(R u92 (R u76 Z1458 76) 92),(R u92 (R u76 Z1458 76) 92)⟩,⟨(R u107 (R u76 Z2272 76) 107),Z5760,(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨(R Z2995 u90 90),(R (R Z7157 u64 64) u128 128),(R Z2995 u90 90),(R Z2995 u90 90)⟩⟩,⟨⟨(R u107 Z551 107),Z4494,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5281,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2486 u128 128),(R (R Z6166 u64 64) u128 128),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨(R Z3206 u128 128),(R Z7338 u16 16),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z928,Z4783,Z928,Z928⟩,⟨(R u109 Z1930 109),(R Z5417 u84 84),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2659,(R (R Z6686 u64 64) u128 128),Z2659,Z2659⟩,⟨Z3524,(R Z7492 u30 30),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3618,(R (R Z7577 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z996,(R (R Z4822 u23 23) u87 87),Z996,Z996⟩,⟨(R u102 Z1992 102),Z5498,(R u102 Z1992 102),(R u102 Z1992 102)⟩,⟨(R u113 Z2714 113),(R Z6764 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3868,(R (R Z7829 u64 64) u128 128),(R u1 Z206 1)⟩,⟨Z1227,(R (R (R (R Z5102 u23 23) u78 78) u87 87) u90 90),Z1227,Z1227⟩,⟨Z2178,(R Z5614 u90 90),Z2178,Z2178⟩,⟨(R Z2865 u64 64),Z6941,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z386,(R Z4298 u84 84),Z386,Z386⟩,⟨(R u93 Z1516 93),(R Z5198 u84 84),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u109 Z2316 109),Z5787,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u107 Z3045 107),Z7215,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u109 Z657 109),Z4608,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u107 Z1819 107),(R (R (R Z5313 u23 23) u84 84) u87 87),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2522,(R Z6272 u16 16),Z2522,Z2522⟩,⟨Z3328,Z7398,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3691,Z7639,(R u1 Z38 1)⟩,⟨Z1101,Z4847,Z1101,Z1101⟩,⟨Z2041,(R (R Z5526 u23 23) u87 87),Z2041,Z2041⟩,⟨(R u102 Z2768 102),(R (R Z6792 u64 64) u128 128),(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨(R Z270 u38 38),Z3970,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u93 Z1293 93),(R (R Z5123 u78 78) u90 90),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u43 Z2223 43),(R Z5647 u90 90),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z2891 u128 128),(R (R Z6991 u64 64) u128 128),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z402,(R (R Z4384 u23 23) u87 87),Z402,Z402⟩,⟨(R u93 Z1602 93),(R (R Z5232 u23 23) u87 87),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u45 Z2335 45),Z5860,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3105,(R Z7293 u16 16),Z3105,Z3105⟩⟩,⟨⟨Z752,Z4718,Z752,Z752⟩,⟨Z1862,(R (R Z5348 u84 84) u90 90),Z1862,Z1862⟩,⟨(R u113 Z2554 113),Z6336,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3395,(R Z7425 u30 30),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3764,Z7679,(R u65 Z70 65)⟩,⟨Z1131,Z4901,Z1131,Z1131⟩,⟨Z2069,(R (R Z5557 u23 23) u87 87),Z2069,Z2069⟩,⟨Z2804,(R Z6850 u30 30),Z2804,Z2804⟩⟩,⟨⟨Z330,(R (R (R Z4134 u23 23) u78 78) u87 87),Z330,Z330⟩,⟨(R u92 Z1387 92),(R Z5153 u78 78),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u107 Z2240 107),Z5692,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2961,(R Z7065 u16 16),Z2961,Z2961⟩⟩,⟨⟨Z478,(R Z4432 u90 90),Z478,Z478⟩,⟨(R u92 Z1656 92),Z5256,(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z6026 u64 64) u128 128),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R Z3179 u64 64),(R (R (R Z7319 u16 16) u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4767 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1883,(R Z5388 u84 84),Z1883,Z1883⟩,⟨(R u113 Z2613 113),(R (R Z6492 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3489,Z7463,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z139,Z3820,(R (R (R Z7781 u30 30) u64 64) u128 128),Z139⟩,⟨Z1201,(R (R (R (R Z5074 u23 23) u78 78) u84 84) u87 87),Z1201,Z1201⟩,⟨(R u102 Z2090 102),(R (R Z5580 u23 23) u87 87),(R u102 Z2090 102),(R u102 Z2090 102)⟩,⟨(R Z2837 u87 87),(R Z6917 u16 16),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z359,(R (R Z4198 u23 23) u87 87),Z359,Z359⟩,⟨(R u93 Z1495 93),(R Z5178 u78 78),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u107 Z2276 107),Z5771,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2999,(R (R Z7169 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u107 Z558 107),Z4554,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1756 u38 38),Z5293,(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u49 Z2505 49),Z6174,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3210 u128 128),(R Z7351 u16 16),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨(R (R Z933 u84 84) u90 90),(R Z4795 u84 84),(R (R Z933 u84 84) u90 90),(R (R Z933 u84 84) u90 90)⟩,⟨(R u102 Z1973 102),(R (R Z5422 u23 23) u87 87),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z2666,(R (R Z6710 u64 64) u128 128),Z2666,Z2666⟩,⟨Z3546,(R (R Z7511 u64 64) u128 128),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3633,(R Z7599 u30 30),(R u65 Z24 65)⟩,⟨Z1005,(R Z4826 u90 90),Z1005,Z1005⟩,⟨Z1996,(R (R (R Z5511 u23 23) u87 87) u90 90),Z1996,Z1996⟩,⟨(R u113 Z2726 113),(R (R Z6770 u16 16) u30 30),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3876,Z7834,(R u65 Z227 65)⟩,⟨Z1247,(R (R (R Z5108 u23 23) u78 78) u87 87),Z1247,Z1247⟩,⟨Z2201,(R Z5621 u90 90),Z2201,Z2201⟩,⟨Z2870,Z6954,Z2870,Z2870⟩⟩,⟨⟨Z390,(R (R Z4314 u23 23) u87 87),Z390,Z390⟩,⟨(R u93 Z1549 93),(R Z5205 u84 84),(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R u109 Z2321 109),Z5804,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R Z3074 u28 28) u64 64),(R (R Z7237 u64 64) u128 128),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4673,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1833,(R (R (R Z5333 u23 23) u84 84) u87 87),Z1833,Z1833⟩,⟨(R u49 Z2526 49),(R Z6286 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3357,Z7406,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3713,(R Z7655 u30 30),(R u1 Z42 1)⟩,⟨Z1108,Z4863,Z1108,Z1108⟩,⟨Z2047,(R (R Z5530 u23 23) u87 87),Z2047,Z2047⟩,⟨(R u102 Z2772 102),Z6798,(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨(R u102 Z277 102),(R (R Z3996 u23 23) u87 87),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1315,(R Z5128 u78 78),Z1315,Z1315⟩,⟨(R u107 Z2227 107),(R Z5651 u90 90),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u113 Z2924 113),(R Z7005 u30 30),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z406,(R (R Z4402 u23 23) u87 87),Z406,Z406⟩,⟨(R u93 Z1611 93),(R Z5237 u90 90),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u109 (R u102 Z2357 102) 109),Z5866,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨(R u45 Z3117 45),(R (R Z7298 u16 16) u30 30),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z774,(R (R Z4752 u78 78) u84 84),Z774,Z774⟩,⟨Z1867,(R Z5358 u84 84),Z1867,Z1867⟩,⟨(R u113 Z2558 113),(R (R Z6348 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3452,Z7432,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3774,(R (R Z7686 u64 64) u128 128),(R u1 Z89 1)⟩,⟨Z1135,(R (R (R Z5059 u23 23) u78 78) u87 87),Z1135,Z1135⟩,⟨(R u102 Z2078 102),(R (R Z5568 u23 23) u87 87),(R u102 Z2078 102),(R u102 Z2078 102)⟩,⟨(R Z2811 u23 23),(R (R Z6862 u64 64) u128 128),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨Z341,(R Z4144 u78 78),Z341,Z341⟩,⟨(R u92 Z1391 92),(R Z5158 u78 78),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u43 Z2244 43),Z5701,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2975,(R (R Z7094 u64 64) u128 128),Z2975,Z2975⟩⟩,⟨⟨Z512,(R Z4450 u90 90),Z512,Z512⟩,⟨(R u92 Z1663 92),Z5271,(R u92 Z1663 92),(R u92 Z1663 92)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6052,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z7325 u16 16),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4772,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1887,(R Z5409 u84 84),Z1887,Z1887⟩,⟨Z2626,(R Z6586 u30 30),Z2626,Z2626⟩,⟨Z3498,Z7474,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z164,Z3829,(R (R (R Z7790 u30 30) u64 64) u128 128),Z164⟩,⟨Z1215,(R (R Z5079 u78 78) u84 84),Z1215,Z1215⟩,⟨Z2094,(R (R Z5584 u23 23) u87 87),Z2094,Z2094⟩,⟨Z2841,(R Z6921 u16 16),Z2841,Z2841⟩⟩,⟨⟨Z366,Z4208,Z366,Z366⟩,⟨(R u93 Z1499 93),(R Z5182 u78 78),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2300 45),Z5775,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u43 Z3011 43),(R Z7186 u16 16),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u92 (R u76 Z599 76) 92),Z4563,(R u92 (R u76 Z599 76) 92),(R u92 (R u76 Z599 76) 92)⟩,⟨Z1771,Z5300,Z1771,Z1771⟩,⟨(R u113 Z2509 113),(R (R Z6232 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3235 u64 64),(R (R Z7366 u16 16) u30 30),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z959 u23 23),Z4801,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u102 Z1980 102),(R (R Z5427 u23 23) u87 87),(R u102 Z1980 102),(R u102 Z1980 102)⟩,⟨(R Z2677 u84 84),Z6717,(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3553,(R (R (R Z7538 u30 30) u64 64) u128 128),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3652,Z7608,(R u65 Z28 65)⟩,⟨(R Z1067 u29 29),(R Z4834 u90 90),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z2020,(R (R (R Z5516 u23 23) u87 87) u90 90),Z2020,Z2020⟩,⟨Z2745,Z6779,Z2745,Z2745⟩⟩,⟨⟨(R u65 Z237 65),Z3880,(R (R Z7841 u64 64) u128 128),(R u65 Z237 65)⟩,⟨(R Z1251 u87 87),(R (R (R Z5112 u23 23) u78 78) u87 87),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨Z2205,(R Z5634 u90 90),Z2205,Z2205⟩,⟨Z2878,Z6963,Z2878,Z2878⟩⟩,⟨⟨Z394,(R (R (R Z4372 u23 23) u87 87) u90 90),Z394,Z394⟩,⟨Z1572,Z5217,Z1572,Z1572⟩,⟨(R u109 Z2325 109),Z5816,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3078 u28 28) u64 64),(R (R (R Z7264 u30 30) u64 64) u128 128),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4688,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1850,(R (R (R Z5337 u23 23) u84 84) u87 87),Z1850,Z1850⟩,⟨(R u49 Z2530 49),Z6300,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3375,Z7411,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3735,Z7663,(R u65 Z62 65)⟩,⟨Z1122,Z4867,Z1122,Z1122⟩,⟨Z2055,(R (R Z5545 u23 23) u87 87),Z2055,Z2055⟩,⟨(R u102 Z2777 102),(R Z6809 u30 30),(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨(R u102 Z289 102),Z4010,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R (R Z1328 u28 28) u30 30),(R Z5133 u78 78),(R (R Z1328 u28 28) u30 30),(R (R Z1328 u28 28) u30 30)⟩,⟨(R u107 Z2232 107),Z5666,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2942,(R (R Z7015 u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4410 u23 23) u87 87),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1625,(R Z5243 u90 90),Z1625,Z1625⟩,⟨(R u109 (R u102 Z2363 102) 109),Z5871,(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨(R u109 Z3139 109),(R Z7303 u16 16),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u76 Z809 76),(R Z4756 u78 78),(R u76 Z809 76),(R u76 Z809 76)⟩,⟨Z1874,(R Z5373 u84 84),Z1874,Z1874⟩,⟨(R u49 Z2588 49),(R (R Z6400 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3458,(R (R Z7443 u64 64) u128 128),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3799,(R (R Z7711 u64 64) u128 128),(R u1 Z104 1)⟩,⟨Z1139,(R Z5064 u78 78),Z1139,Z1139⟩,⟨Z2082,(R (R Z5572 u23 23) u87 87),Z2082,Z2082⟩,⟨Z2818,(R (R Z6877 u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨(R Z349 u87 87),(R Z4166 u78 78),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1412,(R Z5162 u78 78),Z1412,Z1412⟩,⟨(R u43 Z2250 43),Z5756,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2986,(R (R Z7117 u64 64) u128 128),Z2986,Z2986⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R Z4468 u90 90),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨Z1678,Z5275,Z1678,Z1678⟩,⟨(R Z2482 u128 128),(R (R Z6098 u64 64) u128 128),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3202,(R (R (R Z7331 u16 16) u64 64) u128 128),Z3202,Z3202⟩⟩,⟨⟨Z904,Z4779,Z904,Z904⟩,⟨(R u45 Z1904 45),(R Z5413 u84 84),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2647,(R (R (R Z6598 u30 30) u64 64) u128 128),Z2647,Z2647⟩,⟨Z3506,(R (R Z7482 u64 64) u128 128),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3858,(R (R (R Z7796 u30 30) u64 64) u128 128),(R u76 Z172 76)⟩,⟨Z1219,(R (R Z5084 u78 78) u84 84),Z1219,Z1219⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5593 u90 90),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2847,(R Z6928 u16 16),Z2847,Z2847⟩⟩,⟨⟨(R Z378 u16 16),Z4234,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u93 Z1504 93),(R Z5187 u78 78),(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u45 Z2308 45),Z5779,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u107 Z3028 107),Z7190,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u92 (R u76 Z607 76) 92),Z4572,(R u92 (R u76 Z607 76) 92),(R u92 (R u76 Z607 76) 92)⟩,⟨Z1781,Z5304,Z1781,Z1781⟩,⟨(R u113 Z2513 113),(R Z6240 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3260 u128 128),(R (R (R Z7382 u16 16) u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R (R Z984 u84 84) u87 87),Z4809,(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨(R u102 Z1984 102),(R Z5442 u90 90),(R u102 Z1984 102),(R u102 Z1984 102)⟩,⟨Z2681,Z6726,Z2681,Z2681⟩,⟨Z3569,Z7558,Z3569,Z3569⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3614,(R Z7569 u30 30),(R u1 Z8 1)⟩,⟨Z992,(R (R Z4816 u23 23) u87 87),Z992,Z992⟩,⟨(R u102 Z1989 102),Z5491,(R u102 Z1989 102),(R u102 Z1989 102)⟩,⟨(R u113 Z2708 113),(R (R Z6747 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z194,Z3863,(R (R Z7816 u64 64) u128 128),Z194⟩,⟨(R Z1224 u23 23),(R Z5093 u78 78),(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨Z2175,(R Z5611 u90 90),Z2175,Z2175⟩,⟨Z2859,Z6934,Z2859,Z2859⟩⟩,⟨⟨Z383,Z4252,Z383,Z383⟩,⟨(R u93 Z1513 93),(R (R (R Z5194 u23 23) u84 84) u87 87),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u109 Z2313 109),Z5784,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u107 Z3041 107),(R (R Z7201 u64 64) u128 128),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u76 Z613 76),Z4586,(R u76 Z613 76),(R u76 Z613 76)⟩,⟨(R u43 Z1801 43),Z5309,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2518 113),(R (R Z6258 u16 16) u30 30),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3321,(R (R (R Z7394 u16 16) u64 64) u128 128),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3683,(R (R Z7629 u64 64) u128 128),(R u65 Z34 65)⟩,⟨Z1096,Z4840,Z1096,Z1096⟩,⟨Z2032,(R (R Z5522 u23 23) u87 87),Z2032,Z2032⟩,⟨(R Z2760 u38 38),Z6788,(R Z2760 u38 38),(R Z2760 u38 38)⟩⟩,⟨⟨Z261,Z3885,(R (R Z7848 u64 64) u128 128),Z261⟩,⟨Z1278,(R (R Z5120 u78 78) u90 90),Z1278,Z1278⟩,⟨(R u43 Z2217 43),(R Z5643 u90 90),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R Z2888 u128 128),Z6977,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z399,(R (R Z4381 u23 23) u87 87),Z399,Z399⟩,⟨(R (R Z1598 u23 23) u29 29),(R (R Z5229 u23 23) u87 87),(R (R Z1598 u23 23) u29 29),(R (R Z1598 u23 23) u29 29)⟩,⟨(R u45 Z2330 45),Z5856,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u92 Z3094 92),(R (R Z7289 u64 64) u128 128),(R u92 Z3094 92),(R u92 Z3094 92)⟩⟩,⟨⟨(R Z748 u16 16),Z4704,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1859,(R (R Z5343 u84 84) u90 90),Z1859,Z1859⟩,⟨(R u113 Z2551 113),Z6330,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3390,Z7419,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3761,Z7675,(R u65 Z67 65)⟩,⟨Z1127,Z4897,Z1127,Z1127⟩,⟨Z2066,(R (R Z5550 u23 23) u87 87),Z2066,Z2066⟩,⟨Z2787,Z6834,Z2787,Z2787⟩⟩,⟨⟨Z318,Z4046,Z318,Z318⟩,⟨Z1374,(R Z5150 u78 78),Z1374,Z1374⟩,⟨(R u107 Z2237 107),Z5675,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2953,(R Z7056 u16 16),Z2953,Z2953⟩⟩,⟨⟨Z465,(R (R Z4418 u23 23) u87 87),Z465,Z465⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z5249,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5984,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7311 u16 16) u30 30),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u76 Z822 76),(R Z4764 u78 78),(R u76 Z822 76),(R u76 Z822 76)⟩,⟨Z1879,(R Z5379 u84 84),Z1879,Z1879⟩,⟨(R u113 Z2604 113),(R Z6460 u30 30),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3465,(R Z7457 u30 30),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3816,(R (R (R Z7775 u30 30) u64 64) u128 128),(R u65 Z127 65)⟩,⟨Z1145,(R Z5070 u78 78),Z1145,Z1145⟩,⟨(R u102 Z2087 102),(R (R Z5577 u23 23) u87 87),(R u102 Z2087 102),(R u102 Z2087 102)⟩,⟨Z2834,(R Z6892 u30 30),Z2834,Z2834⟩⟩,⟨⟨Z354,(R Z4176 u78 78),Z354,Z354⟩,⟨(R u92 (R (R Z1461 u84 84) u90 90) 92),(R Z5174 u78 78),(R u92 (R (R Z1461 u84 84) u90 90) 92),(R u92 (R (R Z1461 u84 84) u90 90) 92)⟩,⟨(R u107 Z2273 107),Z5768,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z2996 u90 90),(R (R Z7162 u64 64) u128 128),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R u107 Z554 107),Z4496,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1731,Z5282,Z1731,Z1731⟩,⟨(R u49 Z2490 49),(R (R Z6168 u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3207 u128 128),(R Z7339 u16 16),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R (R Z930 u84 84) u90 90),(R (R (R Z4785 u23 23) u84 84) u87 87),(R (R Z930 u84 84) u90 90),(R (R Z930 u84 84) u90 90)⟩,⟨(R u109 Z1931 109),(R (R (R Z5418 u23 23) u87 87) u90 90),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2660,(R (R Z6688 u64 64) u128 128),Z2660,Z2660⟩,⟨Z3525,(R (R Z7500 u64 64) u128 128),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3619,Z7584,(R u65 Z21 65)⟩,⟨Z999,(R (R Z4823 u23 23) u87 87),Z999,Z999⟩,⟨(R u102 Z1993 102),Z5502,(R u102 Z1993 102),(R u102 Z1993 102)⟩,⟨(R u113 Z2718 113),(R Z6765 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3873,(R (R Z7831 u64 64) u128 128),(R u65 Z221 65)⟩,⟨Z1241,(R (R (R Z5103 u23 23) u78 78) u87 87),Z1241,Z1241⟩,⟨Z2180,(R Z5615 u90 90),Z2180,Z2180⟩,⟨(R Z2866 u64 64),Z6942,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z387,(R Z4299 u84 84),Z387,Z387⟩,⟨(R u93 Z1517 93),(R Z5199 u84 84),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u109 Z2317 109),Z5799,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3047,Z7223,Z3047,Z3047⟩⟩,⟨⟨(R u109 Z659 109),Z4616,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u107 Z1827 107),(R (R (R (R Z5327 u23 23) u84 84) u87 87) u90 90),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2523 49),(R Z6274 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3351,Z7399,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3707,(R (R Z7642 u64 64) u128 128),(R u1 Z39 1)⟩,⟨Z1102,Z4848,Z1102,Z1102⟩,⟨Z2043,(R (R Z5527 u23 23) u87 87),Z2043,Z2043⟩,⟨Z2769,Z6794,Z2769,Z2769⟩⟩,⟨⟨(R Z272 u38 38),(R Z3980 u78 78),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1296,(R (R Z5124 u78 78) u90 90),Z1296,Z1296⟩,⟨(R u43 Z2224 43),(R Z5648 u90 90),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z2892 u128 128),(R Z7002 u30 30),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z403,(R (R Z4388 u23 23) u87 87),Z403,Z403⟩,⟨Z1605,(R (R Z5233 u23 23) u87 87),Z1605,Z1605⟩,⟨(R u45 Z2336 45),Z5862,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u45 Z3108 45),(R Z7294 u16 16),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z758,Z4720,Z758,Z758⟩,⟨Z1863,(R (R Z5349 u84 84) u90 90),Z1863,Z1863⟩,⟨(R u113 Z2555 113),(R (R Z6345 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3397,Z7426,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3765,(R (R Z7681 u64 64) u128 128),(R u65 Z71 65)⟩,⟨Z1132,Z4902,Z1132,Z1132⟩,⟨(R Z2072 u38 38),(R (R Z5558 u23 23) u87 87),(R Z2072 u38 38),(R Z2072 u38 38)⟩,⟨Z2808,(R Z6851 u30 30),Z2808,Z2808⟩⟩,⟨⟨Z331,(R (R (R Z4136 u23 23) u78 78) u87 87),Z331,Z331⟩,⟨(R u92 Z1388 92),(R Z5154 u78 78),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u107 Z2241 107),Z5693,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2962,(R (R (R Z7067 u16 16) u64 64) u128 128),Z2962,Z2962⟩⟩,⟨⟨(R u76 Z489 76),(R Z4436 u90 90),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u92 Z1657 92),Z5257,(R u92 Z1657 92),(R u92 Z1657 92)⟩,⟨Z2435,(R (R Z6028 u64 64) u128 128),Z2435,Z2435⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7320 u16 16),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4768 u84 84),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1884,(R Z5389 u84 84),Z1884,Z1884⟩,⟨(R u113 Z2614 113),(R (R Z6530 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3491,Z7464,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z141,Z3821,(R Z7782 u30 30),Z141⟩,⟨Z1212,(R (R (R Z5075 u78 78) u84 84) u90 90),Z1212,Z1212⟩,⟨(R u102 Z2091 102),(R (R Z5581 u23 23) u87 87),(R u102 Z2091 102),(R u102 Z2091 102)⟩,⟨(R Z2838 u87 87),(R Z6918 u16 16),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z360,(R (R Z4200 u23 23) u87 87),Z360,Z360⟩,⟨(R u93 Z1496 93),(R Z5179 u78 78),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u107 (R u76 Z2277 76) 107),Z5772,(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨(R u43 Z3005 43),(R (R Z7171 u64 64) u128 128),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u92 (R u76 Z594 76) 92),Z4556,(R u92 (R u76 Z594 76) 92),(R u92 (R u76 Z594 76) 92)⟩,⟨(R u102 Z1768 102),Z5295,(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R u113 Z2506 113),Z6176,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3211,(R (R (R Z7352 u16 16) u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨Z936,(R Z4798 u84 84),Z936,Z936⟩,⟨(R u102 Z1975 102),(R (R Z5424 u23 23) u87 87),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2671,(R (R Z6712 u64 64) u128 128),Z2671,Z2671⟩,⟨Z3547,Z7517,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3635,(R Z7600 u30 30),(R u65 Z25 65)⟩,⟨Z1008,(R Z4828 u90 90),Z1008,Z1008⟩,⟨Z2006,(R (R (R Z5512 u23 23) u87 87) u90 90),Z2006,Z2006⟩,⟨Z2731,(R Z6771 u16 16),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z231 65),Z3877,(R (R Z7836 u64 64) u128 128),(R u65 Z231 65)⟩,⟨(R (R Z1248 u84 84) u87 87),(R (R (R Z5109 u23 23) u78 78) u87 87),(R (R Z1248 u84 84) u87 87),(R (R Z1248 u84 84) u87 87)⟩,⟨Z2202,(R Z5622 u90 90),Z2202,Z2202⟩,⟨Z2872,(R (R Z6958 u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨Z391,(R (R Z4316 u23 23) u87 87),Z391,Z391⟩,⟨(R u93 Z1554 93),(R Z5206 u84 84),(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u109 Z2322 109),Z5810,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3075 u28 28) u64 64),(R Z7239 u30 30),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4675,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1837,(R (R (R Z5334 u23 23) u84 84) u87 87),Z1837,Z1837⟩,⟨(R u49 Z2527 49),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3359,Z7407,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3715,(R Z7656 u30 30),(R u1 Z43 1)⟩,⟨Z1111,Z4864,Z1111,Z1111⟩,⟨Z2048,(R (R Z5531 u23 23) u87 87),Z2048,Z2048⟩,⟨(R u102 Z2774 102),Z6801,(R u102 Z2774 102),(R u102 Z2774 102)⟩⟩,⟨⟨(R u102 Z283 102),(R Z4000 u90 90),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1316,(R Z5129 u78 78),Z1316,Z1316⟩,⟨(R u107 Z2228 107),(R Z5652 u90 90),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u113 Z2928 113),(R Z7006 u30 30),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4404 u23 23) u87 87),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1614 93),(R Z5238 u90 90),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u109 Z2358 109),Z5868,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u45 Z3119 45),(R Z7299 u16 16),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z775,(R Z4753 u78 78),Z775,Z775⟩,⟨Z1869,(R Z5360 u84 84),Z1869,Z1869⟩,⟨Z2575,Z6356,Z2575,Z2575⟩,⟨Z3454,(R (R Z7433 u64 64) u128 128),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3793,(R (R Z7687 u64 64) u128 128),(R u1 Z91 1)⟩,⟨Z1136,(R (R Z5060 u78 78) u90 90),Z1136,Z1136⟩,⟨(R u102 Z2079 102),(R (R Z5569 u23 23) u87 87),(R u102 Z2079 102),(R u102 Z2079 102)⟩,⟨(R Z2812 u23 23),(R (R Z6868 u64 64) u128 128),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨Z344,(R Z4150 u78 78),Z344,Z344⟩,⟨(R u92 Z1393 92),(R Z5159 u78 78),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u43 Z2245 43),Z5707,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2978,(R Z7098 u30 30),Z2978,Z2978⟩⟩,⟨⟨(R u43 Z525 43),(R Z4451 u90 90),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1665,Z5272,Z1665,Z1665⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6066 u30 30),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3189,(R Z7327 u16 16),Z3189,Z3189⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4774,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1888,(R Z5410 u84 84),Z1888,Z1888⟩,⟨Z2628,(R Z6588 u30 30),Z2628,Z2628⟩,⟨Z3500,(R (R Z7478 u64 64) u128 128),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3830,(R Z7792 u30 30),(R Z165 u12 12)⟩,⟨Z1216,(R (R Z5081 u78 78) u84 84),Z1216,Z1216⟩,⟨Z2095,(R (R Z5585 u23 23) u87 87),Z2095,Z2095⟩,⟨Z2843,(R (R Z6923 u16 16) u30 30),Z2843,Z2843⟩⟩,⟨⟨Z369,Z4216,Z369,Z369⟩,⟨(R u93 Z1500 93),(R Z5184 u78 78),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u45 Z2301 45),Z5776,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u43 Z3015 43),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R u76 Z602 76),Z4566,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1772,Z5301,Z1772,Z1772⟩,⟨(R u113 Z2510 113),(R Z6234 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3236 u64 64),(R (R Z7368 u16 16) u30 30),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z960,Z4806,Z960,Z960⟩,⟨(R u102 Z1981 102),(R (R Z5428 u23 23) u87 87),(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨(R Z2678 u84 84),Z6718,(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3557,Z7541,Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3654,(R (R Z7611 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R u93 Z1076 93),(R Z4835 u90 90),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2021,(R (R (R Z5517 u23 23) u87 87) u90 90),Z2021,Z2021⟩,⟨Z2749,Z6780,Z2749,Z2749⟩⟩,⟨⟨(R u65 Z239 65),Z3881,(R (R Z7842 u64 64) u128 128),(R u65 Z239 65)⟩,⟨(R (R Z1252 u84 84) u87 87),(R (R (R Z5113 u23 23) u78 78) u87 87),(R (R Z1252 u84 84) u87 87),(R (R Z1252 u84 84) u87 87)⟩,⟨Z2206,(R Z5636 u90 90),Z2206,Z2206⟩,⟨Z2879,Z6966,Z2879,Z2879⟩⟩,⟨⟨Z395,(R (R Z4373 u23 23) u87 87),Z395,Z395⟩,⟨Z1578,(R (R (R Z5222 u23 23) u87 87) u90 90),Z1578,Z1578⟩,⟨(R u109 Z2326 109),Z5840,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3080,(R (R Z7271 u64 64) u128 128),Z3080,Z3080⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4692,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1851,(R (R (R Z5338 u23 23) u84 84) u87 87),Z1851,Z1851⟩,⟨(R u49 Z2531 49),Z6302,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3378,Z7412,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3756,(R (R Z7666 u64 64) u128 128),(R u65 Z63 65)⟩,⟨Z1123,Z4874,Z1123,Z1123⟩,⟨Z2056,(R (R Z5546 u23 23) u87 87),Z2056,Z2056⟩,⟨Z2778,(R (R Z6817 u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨(R u102 Z292 102),Z4011,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R (R Z1330 u28 28) u30 30),(R Z5135 u78 78),(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨(R u107 Z2233 107),Z5667,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2946,(R (R Z7030 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4411 u23 23) u87 87),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),(R Z5244 u90 90),(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5872,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7305 u16 16),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u76 Z810 76),(R Z4758 u78 78),(R u76 Z810 76),(R u76 Z810 76)⟩,⟨Z1875,(R Z5375 u84 84),Z1875,Z1875⟩,⟨(R u49 Z2590 49),Z6436,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3460,(R Z7453 u30 30),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3800,(R (R Z7717 u64 64) u128 128),(R u65 Z115 65)⟩,⟨Z1140,(R Z5066 u78 78),Z1140,Z1140⟩,⟨Z2083,(R (R Z5573 u23 23) u87 87),Z2083,Z2083⟩,⟨Z2819,(R (R Z6880 u64 64) u128 128),Z2819,Z2819⟩⟩,⟨⟨(R Z350 u87 87),(R Z4168 u78 78),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u92 (R u76 Z1445 76) 92),(R Z5163 u78 78),(R u92 (R u76 Z1445 76) 92),(R u92 (R u76 Z1445 76) 92)⟩,⟨(R u107 Z2269 107),Z5757,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2989,(R Z7139 u30 30),Z2989,Z2989⟩⟩,⟨⟨(R u107 (R u76 Z545 76) 107),Z4476,(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5276,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2483,(R (R Z6100 u64 64) u128 128),Z2483,Z2483⟩,⟨Z3203,(R Z7332 u16 16),Z3203,Z3203⟩⟩,⟨⟨Z906,Z4780,Z906,Z906⟩,⟨(R u109 (R u102 Z1918 102) 109),(R Z5414 u84 84),(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨Z2648,(R (R (R Z6599 u30 30) u64 64) u128 128),Z2648,Z2648⟩,⟨Z3517,(R (R Z7485 u64 64) u128 128),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3859,(R (R Z7802 u64 64) u128 128),(R u76 Z176 76)⟩,⟨Z1220,(R (R Z5085 u78 78) u84 84),Z1220,Z1220⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5596 u90 90),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2850,(R Z6930 u16 16),Z2850,Z2850⟩⟩,⟨⟨(R Z379 u16 16),Z4236,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u93 Z1505 93),(R Z5188 u78 78),(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨(R u45 Z2309 45),Z5780,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u107 Z3031 107),Z7191,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u92 (R u76 Z608 76) 92),Z4574,(R u92 (R u76 Z608 76) 92),(R u92 (R u76 Z608 76) 92)⟩,⟨Z1784,Z5305,Z1784,Z1784⟩,⟨(R u113 Z2514 113),(R Z6246 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3261 u128 128),(R Z7383 u16 16),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R (R Z985 u84 84) u87 87),Z4810,(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨(R u102 Z1985 102),Z5445,(R u102 Z1985 102),(R u102 Z1985 102)⟩,⟨(R u49 Z2682 49),Z6727,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3570,(R (R Z7563 u64 64) u128 128),Z3570,Z3570⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3615,Z7570,(R u1 Z18 1)⟩,⟨Z993,(R (R Z4820 u23 23) u87 87),Z993,Z993⟩,⟨(R u102 Z1990 102),Z5493,(R u102 Z1990 102),(R u102 Z1990 102)⟩,⟨(R u113 Z2712 113),Z6750,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3864,(R (R Z7817 u64 64) u128 128),(R u1 Z195 1)⟩,⟨(R Z1225 u23 23),(R Z5098 u78 78),(R Z1225 u23 23),(R Z1225 u23 23)⟩,⟨Z2176,(R Z5612 u90 90),Z2176,Z2176⟩,⟨(R Z2862 u64 64),(R Z6937 u30 30),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z384,(R (R (R Z4258 u23 23) u84 84) u87 87),Z384,Z384⟩,⟨(R u93 Z1514 93),(R (R Z5195 u84 84) u90 90),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u109 Z2314 109),Z5785,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u107 Z3042 107),Z7210,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z618,Z4588,Z618,Z618⟩,⟨(R u107 Z1815 107),Z5310,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2519 113),(R Z6264 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3322,(R (R (R Z7396 u16 16) u64 64) u128 128),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z35,Z3684,(R (R Z7631 u64 64) u128 128),Z35⟩,⟨Z1098,Z4844,Z1098,Z1098⟩,⟨Z2035,(R (R Z5523 u23 23) u87 87),Z2035,Z2035⟩,⟨Z2762,Z6789,Z2762,Z2762⟩⟩,⟨⟨Z268,Z3886,(R (R Z7850 u64 64) u128 128),Z268⟩,⟨(R Z1279 u29 29),(R (R Z5121 u78 78) u90 90),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u43 Z2221 43),(R Z5645 u90 90),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2889,Z6978,Z2889,Z2889⟩⟩,⟨⟨Z400,(R (R Z4382 u23 23) u87 87),Z400,Z400⟩,⟨(R u93 Z1599 93),(R (R Z5230 u23 23) u87 87),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u45 Z2332 45),Z5857,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u92 Z3098 92),(R (R Z7291 u64 64) u128 128),(R u92 Z3098 92),(R u92 Z3098 92)⟩⟩,⟨⟨(R Z749 u16 16),Z4708,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1860,(R (R Z5346 u84 84) u90 90),Z1860,Z1860⟩,⟨(R u113 Z2552 113),Z6332,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3392,(R (R Z7422 u64 64) u128 128),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3762,(R (R Z7677 u64 64) u128 128),(R u65 Z68 65)⟩,⟨Z1128,Z4899,Z1128,Z1128⟩,⟨Z2067,(R (R Z5554 u23 23) u87 87),Z2067,Z2067⟩,⟨Z2795,(R (R Z6838 u64 64) u128 128),Z2795,Z2795⟩⟩,⟨⟨(R Z323 u23 23),Z4048,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1377,(R Z5151 u78 78),Z1377,Z1377⟩,⟨(R u107 Z2238 107),Z5679,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2958,(R (R Z7059 u16 16) u30 30),Z2958,Z2958⟩⟩,⟨⟨Z469,(R (R Z4420 u23 23) u87 87),Z469,Z469⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),Z5251,(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6010,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7312 u16 16),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z827 u78 78),(R Z4765 u78 78),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1880,(R Z5380 u84 84),Z1880,Z1880⟩,⟨(R u113 Z2605 113),Z6476,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3467,(R Z7459 u30 30),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3817,(R Z7776 u30 30),(R u65 Z128 65)⟩,⟨Z1146,(R Z5071 u78 78),Z1146,Z1146⟩,⟨(R u102 Z2088 102),(R (R Z5578 u23 23) u87 87),(R u102 Z2088 102),(R u102 Z2088 102)⟩,⟨(R Z2835 u87 87),(R (R Z6900 u64 64) u128 128),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z356,(R Z4184 u78 78),Z356,Z356⟩,⟨(R u93 Z1493 93),(R Z5176 u78 78),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u107 Z2274 107),Z5769,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R Z2997 u90 90),Z7165,(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨(R u107 Z556 107),Z4500,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1754 u38 38),Z5283,(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u49 Z2491 49),(R Z6170 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z3208 u128 128),(R Z7341 u16 16),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R (R Z931 u84 84) u90 90),(R Z4789 u84 84),(R (R Z931 u84 84) u90 90),(R (R Z931 u84 84) u90 90)⟩,⟨(R u102 Z1970 102),(R (R Z5419 u23 23) u87 87),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2662,(R (R Z6700 u64 64) u128 128),Z2662,Z2662⟩,⟨Z3531,(R Z7503 u30 30),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3620,(R (R Z7587 u64 64) u128 128),(R u65 Z22 65)⟩,⟨Z1001,(R (R Z4824 u23 23) u87 87),Z1001,Z1001⟩,⟨(R u102 Z1994 102),Z5503,(R u102 Z1994 102),(R u102 Z1994 102)⟩,⟨(R u113 Z2719 113),(R Z6766 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3874,(R (R Z7832 u64 64) u128 128),(R u65 Z225 65)⟩,⟨Z1242,(R (R (R Z5105 u23 23) u78 78) u87 87),Z1242,Z1242⟩,⟨Z2195,(R Z5616 u90 90),Z2195,Z2195⟩,⟨Z2867,(R (R Z6945 u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨Z388,(R Z4300 u84 84),Z388,Z388⟩,⟨(R u93 Z1518 93),(R Z5203 u84 84),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u109 Z2319 109),Z5800,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3052,(R (R Z7226 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4618,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u107 Z1828 107),(R (R (R Z5328 u23 23) u84 84) u87 87),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2524 49),(R Z6276 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3352,(R Z7402 u30 30),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3708,(R Z7653 u30 30),(R u1 Z40 1)⟩,⟨Z1105,Z4859,Z1105,Z1105⟩,⟨Z2044,(R (R Z5528 u23 23) u87 87),Z2044,Z2044⟩,⟨(R u102 Z2770 102),Z6795,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R Z273 u38 38),Z3982,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u93 Z1299 93),(R (R Z5125 u78 78) u90 90),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u43 Z2225 43),(R Z5649 u90 90),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u49 Z2902 49),(R Z7003 u30 30),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z404,(R (R Z4396 u23 23) u87 87),Z404,Z404⟩,⟨Z1608,(R (R Z5234 u23 23) u87 87),Z1608,Z1608⟩,⟨(R u45 Z2339 45),Z5863,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u45 Z3111 45),(R Z7295 u16 16),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z772,Z4732,Z772,Z772⟩,⟨Z1864,(R Z5353 u84 84),Z1864,Z1864⟩,⟨(R u113 Z2556 113),(R (R Z6346 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3399,Z7429,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z87,Z3769,Z7682,Z87⟩,⟨Z1133,Z4903,Z1133,Z1133⟩,⟨(R u102 Z2076 102),(R (R Z5566 u23 23) u87 87),(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨(R Z2809 u23 23),(R (R (R Z6855 u30 30) u64 64) u128 128),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z333,(R Z4141 u78 78),Z333,Z333⟩,⟨(R u92 Z1389 92),(R Z5155 u78 78),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨Z2242,Z5699,Z2242,Z2242⟩,⟨Z2965,(R Z7073 u30 30),Z2965,Z2965⟩⟩,⟨⟨(R u76 Z500 76),(R Z4448 u90 90),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1659,Z5268,Z1659,Z1659⟩,⟨(R Z2456 u64 64),(R Z6040 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7321 u16 16),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4770 u23 23) u87 87),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1885,(R Z5404 u84 84),Z1885,Z1885⟩,⟨(R u113 Z2616 113),(R (R Z6532 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3495,(R (R Z7467 u64 64) u128 128),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z160,Z3825,(R (R (R Z7786 u30 30) u64 64) u128 128),Z160⟩,⟨Z1213,(R (R Z5076 u78 78) u84 84),Z1213,Z1213⟩,⟨Z2092,(R (R Z5582 u23 23) u87 87),Z2092,Z2092⟩,⟨(R Z2839 u87 87),(R Z6919 u16 16),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z363,(R Z4202 u90 90),Z363,Z363⟩,⟨(R u93 Z1497 93),(R Z5180 u78 78),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u107 (R u76 Z2278 76) 107),Z5773,(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨(R u43 Z3007 43),(R (R Z7172 u64 64) u128 128),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u76 Z596 76),Z4561,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u102 Z1769 102),Z5297,(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨(R u113 Z2507 113),(R Z6200 u30 30),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3232 u64 64),(R (R Z7363 u16 16) u30 30),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z957 u23 23),(R (R Z4799 u23 23) u87 87),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u102 Z1976 102),(R (R Z5425 u23 23) u87 87),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2675,(R Z6715 u16 16),Z2675,Z2675⟩,⟨Z3550,(R (R Z7521 u64 64) u128 128),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3639,(R Z7601 u30 30),(R u65 Z26 65)⟩,⟨(R (R Z1064 u23 23) u29 29),(R Z4831 u90 90),(R (R Z1064 u23 23) u29 29),(R (R Z1064 u23 23) u29 29)⟩,⟨Z2017,(R (R (R Z5514 u23 23) u87 87) u90 90),Z2017,Z2017⟩,⟨Z2734,(R Z6774 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z232 65),Z3878,Z7837,(R u65 Z232 65)⟩,⟨(R (R Z1249 u84 84) u87 87),(R (R (R Z5110 u23 23) u78 78) u87 87),(R (R Z1249 u84 84) u87 87),(R (R Z1249 u84 84) u87 87)⟩,⟨Z2203,(R Z5623 u90 90),Z2203,Z2203⟩,⟨Z2873,Z6959,Z2873,Z2873⟩⟩,⟨⟨Z392,(R Z4318 u90 90),Z392,Z392⟩,⟨Z1560,(R Z5207 u84 84),Z1560,Z1560⟩,⟨(R u109 Z2323 109),Z5811,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3076 u28 28),(R (R Z7247 u64 64) u128 128),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨(R Z693 u16 16),Z4676,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1840,(R (R (R Z5335 u23 23) u84 84) u87 87),Z1840,Z1840⟩,⟨(R u49 Z2528 49),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3372,Z7408,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3716,(R Z7658 u30 30),(R u1 Z44 1)⟩,⟨Z1114,Z4865,Z1114,Z1114⟩,⟨Z2049,(R (R Z5542 u23 23) u87 87),Z2049,Z2049⟩,⟨Z2775,Z6803,Z2775,Z2775⟩⟩,⟨⟨Z285,Z4004,Z285,Z285⟩,⟨Z1317,(R Z5131 u78 78),Z1317,Z1317⟩,⟨(R u107 Z2229 107),Z5663,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u113 Z2934 113),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4408 u23 23) u87 87),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1617,(R Z5241 u90 90),Z1617,Z1617⟩,⟨(R u109 (R u102 Z2360 102) 109),Z5869,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨(R u109 Z3134 109),(R Z7301 u16 16),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z776,(R (R (R Z4754 u23 23) u78 78) u87 87),Z776,Z776⟩,⟨Z1870,(R Z5361 u84 84),Z1870,Z1870⟩,⟨(R u49 Z2576 49),Z6384,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3455,(R Z7435 u30 30),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3794,(R Z7703 u30 30),(R u1 Z100 1)⟩,⟨Z1137,(R Z5061 u78 78),Z1137,Z1137⟩,⟨Z2080,(R (R Z5570 u23 23) u87 87),Z2080,Z2080⟩,⟨Z2815,(R (R Z6873 u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨(R Z347 u87 87),(R Z4152 u78 78),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u92 Z1394 92),(R Z5160 u78 78),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u43 Z2247 43),Z5754,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2983,(R (R Z7106 u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨(R u43 Z530 43),(R Z4452 u90 90),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u92 Z1668 92),Z5273,(R u92 Z1668 92),(R u92 Z1668 92)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6068 u30 30),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3191,(R Z7328 u16 16),Z3191,Z3191⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4775,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1889,(R Z5411 u84 84),Z1889,Z1889⟩,⟨Z2645,(R Z6596 u30 30),Z2645,Z2645⟩,⟨Z3501,Z7479,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3831,(R (R (R Z7793 u30 30) u64 64) u128 128),(R Z166 u12 12)⟩,⟨Z1217,(R (R Z5082 u78 78) u84 84),Z1217,Z1217⟩,⟨Z2100,(R (R Z5586 u23 23) u87 87),Z2100,Z2100⟩,⟨Z2844,(R Z6925 u16 16),Z2844,Z2844⟩⟩,⟨⟨Z372,Z4220,Z372,Z372⟩,⟨(R u93 Z1501 93),(R Z5185 u78 78),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u45 Z2306 45),Z5777,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u43 Z3016 43),Z7188,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u92 (R u76 Z603 76) 92),Z4568,(R u92 (R u76 Z603 76) 92),(R u92 (R u76 Z603 76) 92)⟩,⟨(R u102 Z1774 102),Z5302,(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u113 Z2511 113),(R Z6236 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3237,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z3237,Z3237⟩⟩,⟨⟨Z982,Z4807,Z982,Z982⟩,⟨(R u102 Z1982 102),(R (R Z5429 u23 23) u87 87),(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨(R Z2679 u84 84),Z6719,(R Z2679 u84 84),(R Z2679 u84 84)⟩,⟨Z3563,(R (R Z7545 u64 64) u128 128),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3656,(R (R Z7617 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u93 Z1077 93),(R Z4836 u90 90),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2022,(R (R (R Z5518 u23 23) u87 87) u90 90),Z2022,Z2022⟩,⟨Z2756,Z6781,Z2756,Z2756⟩⟩,⟨⟨Z244,Z3882,Z7843,Z244⟩,⟨(R Z1253 u84 84),(R (R (R Z5114 u23 23) u78 78) u87 87),(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨(R u43 Z2212 43),(R Z5638 u90 90),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2882,Z6967,Z2882,Z2882⟩⟩,⟨⟨Z396,(R (R Z4374 u23 23) u87 87),Z396,Z396⟩,⟨Z1579,(R (R Z5223 u23 23) u87 87),Z1579,Z1579⟩,⟨(R u109 Z2327 109),Z5842,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u92 Z3082 92),(R (R Z7277 u64 64) u128 128),(R u92 Z3082 92),(R u92 Z3082 92)⟩⟩,⟨⟨Z724,Z4696,Z724,Z724⟩,⟨Z1853,(R (R (R Z5339 u23 23) u84 84) u87 87),Z1853,Z1853⟩,⟨(R u49 Z2532 49),Z6304,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3380,(R Z7414 u30 30),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3758,(R (R Z7672 u64 64) u128 128),(R u65 Z64 65)⟩,⟨Z1124,Z4875,Z1124,Z1124⟩,⟨Z2057,(R (R Z5547 u23 23) u87 87),Z2057,Z2057⟩,⟨(R u102 Z2779 102),(R Z6820 u30 30),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R Z294 u78 78),Z4012,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R Z1333 u28 28) u30 30),(R Z5136 u78 78),(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,⟨(R u107 Z2234 107),Z5669,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2947,(R (R Z7033 u64 64) u128 128),Z2947,Z2947⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4412 u23 23) u87 87),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),(R Z5245 u90 90),(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z5968 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u109 Z3143 109),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z812,(R Z4759 u78 78),Z812,Z812⟩,⟨Z1876,(R Z5376 u84 84),Z1876,Z1876⟩,⟨(R u49 Z2591 49),(R (R Z6446 u64 64) u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3462,(R Z7454 u30 30),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3810,(R (R Z7726 u64 64) u128 128),(R u65 Z117 65)⟩,⟨Z1142,(R Z5067 u78 78),Z1142,Z1142⟩,⟨Z2084,(R (R Z5574 u23 23) u87 87),Z2084,Z2084⟩,⟨Z2821,(R (R Z6882 u64 64) u128 128),Z2821,Z2821⟩⟩,⟨⟨(R Z351 u87 87),(R Z4172 u78 78),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u92 Z1446 92),(R Z5164 u78 78),(R u92 Z1446 92),(R u92 Z1446 92)⟩,⟨(R u107 Z2270 107),Z5758,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2993,(R Z7141 u30 30),Z2993,Z2993⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),Z4480,(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5278,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2484 u128 128),(R Z6106 u16 16),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3204,(R (R Z7334 u16 16) u30 30),Z3204,Z3204⟩⟩,⟨⟨Z907,Z4781,Z907,Z907⟩,⟨(R u109 (R u102 Z1924 102) 109),(R Z5415 u84 84),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨Z2650,(R (R (R Z6600 u30 30) u64 64) u128 128),Z2650,Z2650⟩,⟨Z3519,(R (R Z7487 u64 64) u128 128),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3860,(R (R Z7807 u64 64) u128 128),(R u76 Z178 76)⟩,⟨Z1221,(R (R Z5086 u78 78) u84 84),Z1221,Z1221⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5597 u90 90),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2852,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2852,Z2852⟩⟩,⟨⟨Z380,Z4240,Z380,Z380⟩,⟨(R u93 Z1506 93),(R Z5189 u78 78),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u45 Z2310 45),Z5781,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u107 Z3033 107),(R Z7193 u30 30),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u76 Z609 76),Z4576,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R u43 Z1789 43),Z5306,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2515 113),(R Z6248 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3262 u128 128),(R (R (R Z7387 u16 16) u64 64) u128 128),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R Z986 u84 84),Z4812,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u102 Z1986 102),Z5447,(R u102 Z1986 102),(R u102 Z1986 102)⟩,⟨(R u49 Z2687 49),(R (R Z6730 u64 64) u128 128),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3572,(R (R Z7565 u64 64) u128 128),Z3572,Z3572⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34155 ok34155)
