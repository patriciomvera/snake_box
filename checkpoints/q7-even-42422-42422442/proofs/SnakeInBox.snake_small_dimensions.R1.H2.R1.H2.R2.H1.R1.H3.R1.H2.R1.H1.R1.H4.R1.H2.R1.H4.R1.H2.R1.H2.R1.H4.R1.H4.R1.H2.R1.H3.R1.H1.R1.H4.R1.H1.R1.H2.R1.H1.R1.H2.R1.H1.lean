import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s31646 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260709) (lf 7231970444888118886438) (lf 57349)) (node (lf 31338833174537) (lf 131954482479180) (lf 31338833174537) (lf 31338833174537)) (node (lf 141300197744829) (lf 92367030419496) (lf 141300197744829) (lf 141300197744829)) (node (lf 1892547) (lf 6789140484234552836104) (lf 1892547) (lf 1892547))) (node (node (lf 92919001325703) (lf 3473749) (lf 8707908134668730171440) (lf 92919001325703)) (node (lf 11068532865974057410602) (lf 7379562399781945344016) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 128107132035209) (lf 12482871354) (lf 128107132035209) (lf 128107132035209)) (node (lf 1080992019110461640) (lf 8781388847497343172622) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 14026940559) (lf 878294295977984016) (lf 8781713142954398154832) (lf 14026940559)) (node (lf 132503030800529) (lf 819738700702728216) (lf 132503030800529) (lf 132503030800529)) (node (lf 101553901350691461298454544) (lf 864793391492759610) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 141303419363561) (lf 114360618450986) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10671579275) (lf 107213927465004) (lf 10671579275) (lf 10671579275)) (node (lf 34638710399003) (lf 7084387480700872769566) (lf 34638710399003) (lf 34638710399003)) (node (lf 1007709) (lf 14966489108) (lf 1007709) (lf 1007709)) (node (lf 138004951548090) (lf 8560036937906308562980) (lf 138004951548090) (lf 138004951548090)))) (node (node (node (lf 1335443) (lf 3195187) (lf 8560081977201117233194) (lf 1335443)) (node (lf 101716705222823) (lf 6862873421732043227152) (lf 101716705222823) (lf 101716705222823)) (node (lf 1614019) (lf 113261241024556) (lf 1614019) (lf 1614019)) (node (lf 7852564549) (lf 6789194527430081380360) (lf 7852564549) (lf 7852564549))) (node (node (lf 7379454317793767399556) (lf 3539297) (lf 9002866893062316474424) (lf 7379454317793767399556)) (node (lf 16040468651) (lf 8265069165716397735952) (lf 16040468651) (lf 16040468651)) (node (lf 59928551710789) (lf 113263120072776) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846250155) (lf 90169885884436) (lf 16846250155) (lf 16846250155))) (node (node (lf 46730922074131) (lf 10939990040) (lf 46730922074131) (lf 46730922074131)) (node (lf 1499191) (lf 900803496411463704) (lf 1499191) (lf 1499191)) (node (lf 1080987069898621072) (lf 900825486644019264) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 9445818464107210014896) (lf 17181311024) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 105014032031887) (lf 1597516) (lf 105014032031887) (lf 105014032031887)) (node (lf 9224227824150620029082) (lf 900806795349000222) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 2056403) (lf 16376291444) (lf 2056403) (lf 2056403)) (node (lf 17248813248) (lf 6936768495413189017636) (lf 17248813248) (lf 17248813248)))) (node (node (node (lf 1613957) (lf 3350935) (lf 8707908131370195288106) (lf 1613957)) (node (lf 6789194545579406164104) (lf 7379454313390888255504) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 98531217785703672605851654) (lf 837764096744439852) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449927751) (lf 8781496930589865377800) (lf 7449927751) (lf 7449927751))) (node (node (lf 1417349) (lf 3342703) (lf 8781532987974186729532) (lf 1417349)) (node (lf 855780697633505422) (lf 8264852997332330070040) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 100949364644899552838074382) (lf 13825458254) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 131957302050988) (lf 91270471270436) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 12282175639) (lf 864777994168983582) (lf 12282175639) (lf 12282175639)) (node (lf 105015642742935) (lf 7379454321087469649950) (lf 105015642742935) (lf 105015642742935)) (node (lf 778263) (lf 927851482454802504) (lf 778263) (lf 778263)) (node (lf 7852564565) (lf 127555966140476) (lf 7852564565) (lf 7852564565))) (node (node (lf 10773348923201055662114) (lf 1032227) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 35738356244511) (lf 774711502937882664) (lf 35738356244511) (lf 35738356244511)) (node (lf 1040479) (lf 1062965521945559082) (lf 1040479) (lf 1040479)) (node (lf 3326217) (lf 7010609514903689986084) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11208417415) (lf 3424585) (lf 7010609521500759752752) (lf 11208417415)) (node (lf 102815948431499) (lf 100065222246416) (lf 102815948431499) (lf 102815948431499)) (node (lf 99135164195684672269221896) (lf 94566456393772) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 66528037642281) (lf 91268994875406) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10671480967) (lf 3219847) (lf 1153049060707205182) (lf 10671480967)) (node (lf 11879686313) (lf 774702703892070424) (lf 11879686313) (lf 11879686313)) (node (lf 62127843434569) (lf 837769594302578742) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856946281) (lf 97867675353126) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 101715094446217) (lf 1008913530189774888) (lf 101715094446217) (lf 101715094446217)) (node (lf 66524816023577) (lf 100066161770526) (lf 66524816023577) (lf 66524816023577)) (node (lf 1777753) (lf 8456699980) (lf 1777753) (lf 1777753)) (node (lf 16577781943) (lf 134154378182736) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282306727) (lf 927847087293972544) (lf 12282306727) (lf 12282306727)) (node (lf 12819325111) (lf 819747499614322728) (lf 12819325111) (lf 12819325111)) (node (lf 1153045214564942032) (lf 93467615510536) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3326229) (lf 1153055656032239652) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1106053) (lf 3211559) (lf 1153024869840420902) (lf 1106053)) (node (lf 26940786647049) (lf 131954482479188) (lf 26940786647049) (lf 26940786647049)) (node (lf 106115557171377) (lf 927833890671411240) (lf 106115557171377) (lf 106115557171377)) (node (lf 1925283) (lf 8781388844198808289288) (lf 1925283) (lf 1925283))) (node (node (lf 92919001325701) (lf 3424599) (lf 9003074054247129382960) (lf 92919001325701)) (node (lf 12684992683) (lf 864770301748576272) (lf 12684992683) (lf 12684992683)) (node (lf 8560226109437932765320) (lf 131953878499386) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1080992018976014504) (lf 8560054940210190172174) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 14026940553) (lf 13087408144) (lf 1153055658985029712) (lf 14026940553)) (node (lf 11289668611578869858322) (lf 837753098675372056) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 132506252353743) (lf 900822188511789114) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507191877809) (lf 134151828045866) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1269909) (lf 13087719478) (lf 1269909) (lf 1269909)) (node (lf 94905178124558541550600218) (lf 8264979101420431556638) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1007691) (lf 14966636582) (lf 1007691) (lf 1007691)) (node (lf 1711434936395595836) (lf 6494019616045590200356) (lf 1711434936395595836) (lf 1711434936395595836)))) (node (node (node (lf 1409359877) (lf 3326259) (lf 8707664936990316838954) (lf 1409359877)) (node (lf 128105521160359) (lf 684626313834856464) (lf 128105521160359) (lf 128105521160359)) (node (lf 46734412161093) (lf 11543707692) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443580645) (lf 8707655911099364409352) (lf 16443580645) (lf 16443580645))) (node (node (lf 1171595) (lf 3309923) (lf 8707908139066776682552) (lf 1171595)) (node (lf 12819243151) (lf 79173293604880) (lf 12819243151) (lf 12819243151)) (node (lf 12249124497688531386436) (lf 13422755912) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7584194637) (lf 97866467393556) (lf 7584194637) (lf 7584194637))) (node (node (lf 1243039678253408260) (lf 900827138058944536) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 93696104730989123407855638) (lf 83571340050456) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1990867) (lf 927847081992372288) (lf 1990867) (lf 1990867)) (node (lf 9445818463007429755056) (lf 134152364916786) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 999903581552427150) (lf 1335380) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 35738222026797) (lf 8855364983772758523934) (lf 35738222026797) (lf 35738222026797)) (node (lf 2056347) (lf 1004393987374891044) (lf 2056347) (lf 2056347)) (node (lf 3162371) (lf 8560081973902582349860) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1105927) (lf 3506497) (lf 1153051258388316202) (lf 1105927)) (node (lf 8560118009301034123400) (lf 8264898028930557345808) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 15503843527) (lf 8855337969871575646252) (lf 15503843527) (lf 15503843527)) (node (lf 16577798375) (lf 1153029265873731592) (lf 16577798375) (lf 16577798375))) (node (node (lf 9961593089371192508422) (lf 3482023) (lf 8707908141265799938108) (lf 9961593089371192508422)) (node (lf 1071961176731336846) (lf 92369177608216) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 131405532717199) (lf 1032276) (lf 131405532717199) (lf 131405532717199)) (node (lf 69826572574827) (lf 101166076067876) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 12282224791) (lf 107212987596830) (lf 12282224791) (lf 12282224791)) (node (lf 9076626847213796245654) (lf 756691606870229022) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511432038938879508502) (lf 109959216529480) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2007282) (lf 17181409340) (lf 2007282) (lf 2007282))) (node (node (lf 125905692598437) (lf 900827140072210486) (lf 125905692598437) (lf 125905692598437)) (node (lf 69823350956063) (lf 109962437656616) (lf 69823350956063) (lf 69823350956063)) (node (lf 1826975) (lf 1044957720908464176) (lf 1826975) (lf 1826975)) (node (lf 3326223) (lf 8707709969688055742500) (lf 3326223) (lf 3326223)))) (node (node (node (lf 40133315338247) (lf 3457357) (lf 8707709976285125509168) (lf 40133315338247)) (node (lf 8633913990596238000266) (lf 9664299024) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 128106595147973) (lf 102266795671606) (lf 128106595147973) (lf 128106595147973)) (node (lf 108807751488355205487820840) (lf 103363622961166) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 1187857) (lf 3441021) (lf 1153055657777070142) (lf 1187857)) (node (lf 12953460905) (lf 100065759117336) (lf 12953460905) (lf 12953460905)) (node (lf 62127843434513) (lf 864791192469504054) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129856913457) (lf 114360350015526) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 972878684850667668) (lf 11544059948) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 106115288719513) (lf 10603823134) (lf 106115288719513) (lf 106115288719513)) (node (lf 5973385241) (lf 1080977168320561230) (lf 5973385241) (lf 5973385241)) (node (lf 13872496543863466164312) (lf 134155988795496) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12282290311) (lf 107215269593152) (lf 12282290311) (lf 12282290311)) (node (lf 864796144299327646) (lf 7379562412976084877352) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 942181) (lf 103363220307976) (lf 942181) (lf 942181)) (node (lf 3473689) (lf 6936768496512700645414) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1597573) (lf 3162411) (lf 8781695105466144456742) (lf 1597573)) (node (lf 57727112224777) (lf 123158389522528) (lf 57727112224777) (lf 57727112224777)) (node (lf 869299194305118384) (lf 1008898683561574440) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1876069) (lf 8560036922513145774088) (lf 1876069) (lf 1876069))) (node (node (lf 110511187435657) (lf 3440987) (lf 8707908135768241799218) (lf 110511187435657)) (node (lf 130304812916909) (lf 8265042144118633463824) (lf 130304812916909) (lf 130304812916909)) (node (lf 1663051) (lf 12885524544) (lf 1663051) (lf 1663051)) (node (lf 7449960491) (lf 9002866869972572291086) (lf 7449960491) (lf 7449960491))) (node (node (lf 1204243) (lf 900827137522073616) (lf 1153052362060709992) (lf 1204243)) (node (lf 133603213631667) (lf 837753102030815256) (lf 133603213631667) (lf 133603213631667)) (node (lf 123709085524113) (lf 102262635135034) (lf 123709085524113) (lf 123709085524113)) (node (lf 141303419347153) (lf 103365904662576) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1810621) (lf 13087752250) (lf 1810621) (lf 1810621)) (node (lf 103916399648939) (lf 864777994974527518) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827037) (lf 14966718512) (lf 1827037) (lf 1827037)) (node (lf 14093884496544902529118) (lf 7010528450110397169700) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 4630683653) (lf 3178809) (lf 7674692304856976687146) (lf 4630683653)) (node (lf 128104984289445) (lf 86871082516496) (lf 128104984289445) (lf 128104984289445)) (node (lf 97926681115941660810297348) (lf 7600878308063751618604) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676933) (lf 7010591485112017682440) (lf 15906676933) (lf 15906676933))) (node (node (lf 11476787339) (lf 3309929) (lf 1153055657374416952) (lf 11476787339)) (node (lf 11476983951) (lf 6198817661073102192664) (lf 11476983951) (lf 11476983951)) (node (lf 1695823) (lf 15033172044) (lf 1695823) (lf 1695823)) (node (lf 7315693613) (lf 127553281785876) (lf 7315693613) (lf 7315693613))) (node (node (lf 1237015) (lf 107212585238552) (lf 1237015) (lf 1237015)) (node (lf 101717107957911) (lf 1080947480969510936) (lf 101717107957911) (lf 101717107957911)) (node (lf 102762089264516544363790356) (lf 105561170018368) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443662515) (lf 107764488110136) (lf 16443662515) (lf 16443662515))) (node (node (lf 352291) (lf 15033720928) (lf 352291) (lf 352291)) (node (lf 1423172670715281452) (lf 86869874999326) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 6510321741) (lf 1044951123033391140) (lf 6510321741) (lf 6510321741)) (node (lf 3318163) (lf 1153018272636338212) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2617368583) (lf 3195205) (lf 9002812845468741419056) (lf 2617368583)) (node (lf 58827831877675) (lf 94567664025616) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535120453701) (lf 1080958476085723180) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911015) (lf 8781695088973470040072) (lf 16040911015) (lf 16040911015))) (node (node (lf 87420906365063) (lf 3252619) (lf 1153051259596275772) (lf 87420906365063)) (node (lf 26941055115281) (lf 7600815246673852039192) (lf 26941055115281) (lf 26941055115281)) (node (lf 8781650092566125265038) (lf 16107110512) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 69826438291535) (lf 114360215797796) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10330428896601853558792) (lf 107212987940894) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35737953558569) (lf 6862963501421172195358) (lf 35737953558569) (lf 35737953558569)) (node (lf 2023641) (lf 109959619477576) (lf 2023641) (lf 2023641)) (node (lf 8121147507) (lf 17181425726) (lf 8121147507) (lf 8121147507))) (node (node (lf 1026913085091496068) (lf 1080963977066709046) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 69823216672799) (lf 123156577386536) (lf 69823216672799) (lf 69823216672799)) (node (lf 1585320401457348696) (lf 1044957721445335096) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3457297) (lf 1153025969217847332) (lf 3457297) (lf 3457297)))) (node (node (node (lf 40134926082057) (lf 3440975) (lf 8707718983484380266544) (lf 40134926082057)) (node (lf 59926672416811) (lf 131951059927056) (lf 59926672416811) (lf 59926672416811)) (node (lf 128106595147913) (lf 113261912113206) (lf 128106595147913) (lf 128106595147913)) (node (lf 108807751488355205353373736) (lf 127552879132686) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 44533509398537) (lf 3359103) (lf 8707908145663846449220) (lf 44533509398537)) (node (lf 16174817457) (lf 10201169944) (lf 16174817457) (lf 16174817457)) (node (lf 62128917192781) (lf 1080963973643927606) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129722499121) (lf 134151559610406) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 2080595987) (lf 878304193461829676) (lf 2080595987) (lf 2080595987)) (node (lf 105565532897448) (lf 131951999451166) (lf 105565532897448) (lf 105565532897448)) (node (lf 8120901705) (lf 8456699988) (lf 8120901705) (lf 8120901705)) (node (lf 13872496542763149099064) (lf 17181802604) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1384489) (lf 1008916280780783688) (lf 1384489) (lf 1384489)) (node (lf 35738356228145) (lf 864783495485456424) (lf 35738356228145) (lf 35738356228145)) (node (lf 106994141370981130044981282) (lf 127552476479496) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408159) (lf 8707655927592038826022) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1597575) (lf 3309867) (lf 6789194546121779052586) (lf 1597575)) (node (lf 57728185999369) (lf 5829855753602429288464) (lf 57728185999369) (lf 57728185999369)) (node (lf 1153027620231119024) (lf 102266124582956) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7047258149) (lf 6494019600652427411464) (lf 7047258149) (lf 7047258149))) (node (node (lf 7379382255801213173892) (lf 3440993) (lf 1153024871048380472) (lf 7379382255801213173892)) (node (lf 8707709976289488486564) (lf 927820693310636048) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13893197963) (lf 131954281152576) (lf 13893197963) (lf 13893197963)) (node (lf 15906726059) (lf 8707800029585975410702) (lf 15906726059) (lf 15906726059))) (node (node (lf 12013707411) (lf 107212048367632) (lf 1153055660998295662) (lf 12013707411)) (node (lf 1089973376620322978) (lf 864774699392434200) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1008921229322158224) (lf 1080966173204283450) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 141303419314353) (lf 127555160834096) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10551960982613777399830) (lf 13087801408) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 105015911211163) (lf 864777998329970718) (lf 105015911211163) (lf 105015911211163)) (node (lf 1810587) (lf 14161674320) (lf 1810587) (lf 1810587)) (node (lf 115457101795695841518534718) (lf 9002776810074652622884) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 11074084997) (lf 3506491) (lf 8707718980185845383210) (lf 11074084997)) (node (lf 101716705222793) (lf 711647914417700880) (lf 101716705222793) (lf 101716705222793)) (node (lf 1026930679425286276) (lf 7379535393577343860780) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15369543845) (lf 7231970428395444469768) (lf 15369543845) (lf 15369543845))) (node (node (lf 1187979) (lf 3342701) (lf 1153025970828460092) (lf 1187979)) (node (lf 16040419471) (lf 7084261376612771282968) (lf 16040419471) (lf 16040419471)) (node (lf 100949364644900102929465414) (lf 13825114190) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507057823917) (lf 1153014973027663892) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 3691241495) (lf 10603749406) (lf 3691241495) (lf 3691241495)) (node (lf 101717107859607) (lf 1080947481909264408) (lf 101717107859607) (lf 101717107859607)) (node (lf 729111) (lf 1008916274136842312) (lf 729111) (lf 729111)) (node (lf 7852679253) (lf 17181376568) (lf 7852679253) (lf 7852679253))) (node (node (lf 1400995) (lf 983075) (lf 1400995) (lf 1400995)) (node (lf 12953559213) (lf 1080950780444147742) (lf 12953559213) (lf 12953559213)) (node (lf 761933) (lf 1004399485067329574) (lf 761933) (lf 761933)) (node (lf 3547567) (lf 7674674287159932289060) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208302727) (lf 3342661) (lf 8560118009296671146032) (lf 11208302727)) (node (lf 90068884532266470469812234) (lf 774698305845559312) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 44535120437257) (lf 8855364991469339918380) (lf 44535120437257) (lf 44535120437257)) (node (lf 1908841) (lf 1153055654153191432) (lf 1908841) (lf 1908841))) (node (node (lf 13892722831) (lf 3449251) (lf 8707800055974254477374) (lf 13892722831)) (node (lf 62125695672337) (lf 94568200896536) (lf 62125695672337) (lf 62125695672337)) (node (lf 53331750412365) (lf 7379535399074901999670) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175194343) (lf 134151425392676) (lf 16175194343) (lf 16175194343))) (node (node (lf 10330573028832560988168) (lf 864783491928686632) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 66524279136297) (lf 774706002963824670) (lf 66524279136297) (lf 66524279136297)) (node (lf 2023623) (lf 8053751884) (lf 2023623) (lf 2023623)) (node (lf 8523800691) (lf 134153572876356) (lf 8523800691) (lf 8523800691))) (node (node (lf 10847144912192706764834) (lf 900825489529700416) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 106115691405471) (lf 7084369471799921393704) (lf 106115691405471) (lf 106115691405471)) (node (lf 141302345441489) (lf 6936615357632695353352) (lf 141302345441489) (lf 141302345441489)) (node (lf 3195157) (lf 1153049058962374692) (lf 3195157) (lf 3195157)))) (node (node (node (lf 79791760605869319544422404) (lf 3244369) (lf 8560226095687728234544) (lf 79791760605869319544422404)) (node (lf 33538393350181) (lf 819734305072136208) (lf 33538393350181) (lf 33538393350181)) (node (lf 128107668906181) (lf 12214796342) (lf 128107668906181) (lf 128107668906181)) (node (lf 132506789388489) (lf 17181032462) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10035389090457605750792) (lf 3473791) (lf 1153055658179723332) (lf 10035389090457605750792)) (node (lf 106114751766673) (lf 131951596797976) (lf 106114751766673) (lf 106114751766673)) (node (lf 53331750363153) (lf 100064014827574) (lf 53331750363153) (lf 53331750363153)) (node (lf 13577312604388730732592) (lf 101166478721066) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1269907) (lf 107213927120940) (lf 1269907) (lf 1269907)) (node (lf 105565532782744) (lf 7084369466302363254814) (lf 105565532782744) (lf 105565532782744)) (node (lf 15101272217) (lf 950356287525617672) (lf 15101272217) (lf 15101272217)) (node (lf 1007675) (lf 6494001601647080685604) (lf 1007675) (lf 1007675))) (node (node (lf 57727112241189) (lf 113262784528460) (lf 57727112241189) (lf 57727112241189)) (node (lf 1441187619047669808) (lf 900812292504485928) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1876163) (lf 17180983304) (lf 1876163) (lf 1876163)) (node (lf 3522847) (lf 7674674288259443916838) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 90119) (lf 3309861) (lf 8560136018197622521894) (lf 90119)) (node (lf 57728185999399) (lf 13087211596) (lf 57728185999399) (lf 57728185999399)) (node (lf 106115691389105) (lf 92367433072680) (lf 106115691389105) (lf 106115691389105)) (node (lf 1892515) (lf 6936714436824497684488) (lf 1892515) (lf 1892515))) (node (node (lf 110511187370119) (lf 3490133) (lf 8781695110963702595632) (lf 110511187370119)) (node (lf 11879686315) (lf 864770298393133072) (lf 11879686315) (lf 11879686315)) (node (lf 128107668906121) (lf 113262180548666) (lf 128107668906121) (lf 128107668906121)) (node (lf 1080992019110461608) (lf 7674593210272011567118) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 114908697059465) (lf 774708755769425936) (lf 9003074071839315427408) (lf 114908697059465)) (node (lf 132504104607889) (lf 8264961083723387158552) (lf 132504104607889) (lf 132504104607889)) (node (lf 123709085573321) (lf 900822185156345914) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507192074417) (lf 127554758180906) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12550660251) (lf 12214255651) (lf 12550660251) (lf 12550660251)) (node (lf 33539064487979) (lf 7379535385880762466334) (lf 33539064487979) (lf 33539064487979)) (node (lf 761883) (lf 14161313828) (lf 761883) (lf 761883)) (node (lf 7852630109) (lf 8707610890496253411364) (lf 7852630109) (lf 7852630109)))) (node (node (node (lf 1597587) (lf 3227955) (lf 8707655929791062081578) (lf 1597587)) (node (lf 97318121824393) (lf 7379382255796850196496) (lf 97318121824393) (lf 97318121824393)) (node (lf 1630403) (lf 11543412780) (lf 1630403) (lf 1630403)) (node (lf 7852564517) (lf 6936768480020026228744) (lf 7852564517) (lf 7852564517))) (node (node (lf 1138699) (lf 3162467) (lf 8560172056890246201400) (lf 1138699)) (node (lf 12819243175) (lf 8855364976076177129488) (lf 12819243175) (lf 12819243175)) (node (lf 59928820162629) (lf 13422461000) (lf 59928820162629) (lf 59928820162629)) (node (lf 15772246187) (lf 91269397528596) (lf 15772246187) (lf 15772246187))) (node (node (lf 46730922074117) (lf 13087473688) (lf 46730922074117) (lf 46730922074117)) (node (lf 34638441930803) (lf 900803496814116888) (lf 34638441930803) (lf 34638441930803)) (node (lf 696403) (lf 900825487046672448) (lf 696403) (lf 696403)) (node (lf 8892402629997261095088) (lf 127555295051826) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 999886538786652302) (lf 13825761358) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 9224227824150619963546) (lf 86869472280606) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1728667) (lf 16376389748) (lf 1728667) (lf 1728667)) (node (lf 141303352131776) (lf 7010555471708161441828) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 11074183301) (lf 3375425) (lf 8781695107665167712298) (lf 11074183301)) (node (lf 8560118009301034123428) (lf 756683907336044560) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 13893181639) (lf 900814488574951468) (lf 13893181639) (lf 13893181639)) (node (lf 7449927719) (lf 1153024867827154952) (lf 7449927719) (lf 7449927719))) (node (node (lf 94567664795780) (lf 3375473) (lf 1153029269363392572) (lf 94567664795780)) (node (lf 1071961176731369638) (lf 8855148807692109463576) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 114912858300559) (lf 15033172052) (lf 114912858300559) (lf 114912858300559)) (node (lf 130307833233580) (lf 93469494558756) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 10671546515) (lf 864777994370547742) (lf 10671546515) (lf 10671546515)) (node (lf 135802505322663) (lf 756691604454309918) (lf 135802505322663) (lf 135802505322663)) (node (lf 974919) (lf 927851482857455688) (lf 974919) (lf 974919)) (node (lf 13724918087124272316500) (lf 129754989428796) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 88255274378863047984037892) (lf 1335422) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 69823350956091) (lf 100066832859176) (lf 69823350956091) (lf 69823350956091)) (node (lf 778271) (lf 1004403883784994864) (lf 778271) (lf 778271)) (node (lf 3162383) (lf 7231970443788607258660) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13356032135) (lf 3457353) (lf 7231970450385677025328) (lf 13356032135)) (node (lf 129205167038635) (lf 102264245534736) (lf 129205167038635) (lf 129205167038635)) (node (lf 99135754527527676485877768) (lf 1080958476622889004) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 62129453998121) (lf 93468018163726) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 13892706439) (lf 3375485) (lf 9003074061943710777406) (lf 13892706439)) (node (lf 12953460909) (lf 7600833261072361553944) (lf 12953460909) (lf 12953460909)) (node (lf 44535523123217) (lf 837769594705231926) (lf 44535523123217) (lf 44535523123217)) (node (lf 62129856946257) (lf 101166210285606) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 119309428007049) (lf 1080971124227833896) (lf 119309428007049) (lf 119309428007049)) (node (lf 66524279021593) (lf 102265185058846) (lf 66524279021593) (lf 66524279021593)) (node (lf 6510288981) (lf 113257751412814) (lf 6510288981) (lf 6510288981)) (node (lf 135805928259766) (lf 17181573200) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 11342766215) (lf 927848738507571264) (lf 11342766215) (lf 11342766215)) (node (lf 105015911309471) (lf 7379535391378320605224) (lf 105015911309471) (lf 105015911309471)) (node (lf 1153045214564909264) (lf 96766150443016) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3375385) (lf 6936741474914936373286) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1138821) (lf 3227943) (lf 1153025969352065062) (lf 1138821)) (node (lf 57727649128485) (lf 13087211604) (lf 57727649128485) (lf 57727649128485)) (node (lf 141300197728441) (lf 1008898681950863400) (lf 141300197728441) (lf 141300197728441)) (node (lf 1990851) (lf 1153011673687425032) (lf 1990851) (lf 1990851))) (node (node (lf 110511187370117) (lf 3490135) (lf 1153051258790969392) (lf 110511187370117)) (node (lf 15906218155) (lf 900799095412162576) (lf 15906218155) (lf 15906218155)) (node (lf 8560262138234951729288) (lf 12483231802) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449976939) (lf 1153014972625010702) (lf 7449976939) (lf 7449976939))) (node (node (lf 14027202705) (lf 878301992559493136) (lf 8781713156148537688168) (lf 14027202705)) (node (lf 11289920813158002606098) (lf 7600896311467144855576) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 123709085573265) (lf 1008908577555447866) (lf 123709085573265) (lf 123709085573265)) (node (lf 141303419347177) (lf 17181261866) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1548443) (lf 12482723875) (lf 1548443) (lf 1548443)) (node (lf 105016045559987) (lf 837756400163045406) (lf 105016045559987) (lf 105016045559987)) (node (lf 614427) (lf 14161362986) (lf 614427) (lf 614427)) (node (lf 1711434936395464764) (lf 6567806592340562624548) (lf 1711434936395464764) (lf 1711434936395464764)))) (node (node (node (lf 2483101701) (lf 3359031) (lf 6936804527508742930474) (lf 2483101701)) (node (lf 128104447402121) (lf 684626316250775568) (lf 128104447402121) (lf 128104447402121)) (node (lf 55531042086981) (lf 11543756844) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638241477) (lf 1153018270757289992) (lf 15638241477) (lf 15638241477))) (node (node (lf 1269899) (lf 3178857) (lf 8781695115361749106744) (lf 1269899)) (node (lf 16040583345) (lf 8855446040869469945872) (lf 16040583345) (lf 16040583345)) (node (lf 12249124504285802504266) (lf 13422805064) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 7584194605) (lf 104463537258516) (lf 7584194605) (lf 7584194605))) (node (node (lf 10268876947) (lf 107212584878104) (lf 10268876947) (lf 10268876947)) (node (lf 93696104730989123407757334) (lf 927825091759816728) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1728659) (lf 927847084408291392) (lf 1728659) (lf 1728659)) (node (lf 1990771) (lf 17181327410) (lf 1990771) (lf 1990771))) (node (node (lf 8191210140077751713934) (lf 688195) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362575931) (lf 927828392710619166) (lf 4362575931) (lf 4362575931)) (node (lf 9224371956932425629850) (lf 950356289404665892) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3195139) (lf 8707655926492527198244) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1006706695) (lf 3522881) (lf 1153052357899960362) (lf 1006706695)) (node (lf 8560118009301034107016) (lf 8855193839290336739344) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 13893165191) (lf 900814491527741484) (lf 13893165191) (lf 13893165191)) (node (lf 15638257863) (lf 8560226073697495678984) (lf 15638257863) (lf 15638257863))) (node (node (lf 9961593097067841052678) (lf 3506545) (lf 1153049060572987452) (lf 9961593097067841052678)) (node (lf 1071961176328683662) (lf 7084306412609045069848) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 8781650092566125297862) (lf 131956428636256) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 69826572574823) (lf 103365099356196) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 12282159239) (lf 1008913529518686238) (lf 12282159239) (lf 12282159239)) (node (lf 9076653869361651826838) (lf 756691607272882206) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777875) (lf 109959619182664) (lf 1777875) (lf 1777875)) (node (lf 16443654372) (lf 107764890763326) (lf 16443654372) (lf 16443654372))) (node (node (lf 774711505958748292) (lf 107214598144054) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 34638576148511) (lf 11274911784) (lf 34638576148511) (lf 34638576148511)) (node (lf 1843297) (lf 1062965522348212272) (lf 1843297) (lf 1843297)) (node (lf 3375377) (lf 8781496945983028166692) (lf 3375377) (lf 3375377)))) (node (node (node (lf 22541666230281) (lf 3490125) (lf 8781496952580097933360) (lf 22541666230281)) (node (lf 1417261) (lf 113259361976336) (lf 1417261) (lf 1417261)) (node (lf 110514274869385) (lf 105565330604086) (lf 110514274869385) (lf 110514274869385)) (node (lf 108807456308923179341512744) (lf 104463134605326) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 26939175854089) (lf 3473789) (lf 8707800059272789360708) (lf 26939175854089)) (node (lf 11879653521) (lf 102264782405656) (lf 11879653521) (lf 11879653521)) (node (lf 53331750395977) (lf 900819989085880374) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856716849) (lf 127554489745446) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 972878684850667656) (lf 13087637548) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 101717107875993) (lf 113260301500446) (lf 101717107875993) (lf 101717107875993)) (node (lf 6510288969) (lf 113258154360910) (lf 6510288969) (lf 6510288969)) (node (lf 13872496543863466164280) (lf 17181769832) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 15503515783) (lf 107215269642304) (lf 15503515783) (lf 15503515783)) (node (lf 1581121) (lf 864783492532666408) (lf 1581121) (lf 1581121)) (node (lf 876647) (lf 104462731952136) (lf 876647) (lf 876647)) (node (lf 3490073) (lf 7231916401692590342182) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1138823) (lf 3195179) (lf 1153051258119880742) (lf 1138823)) (node (lf 31339370061833) (lf 123158389571680) (lf 31339370061833) (lf 31339370061833)) (node (lf 9445602264933595545776) (lf 1080956277599633448) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7315726437) (lf 8707610875103090622472) (lf 7315726437) (lf 7315726437))) (node (node (lf 110512261177481) (lf 3318163) (lf 7010609525898806263864) (lf 110512261177481)) (node (lf 15906250925) (lf 8855337954478412857360) (lf 15906250925) (lf 15906250925)) (node (lf 5302231115) (lf 113262583201856) (lf 5302231115) (lf 5302231115)) (node (lf 16040960235) (lf 1153025967741452302) (lf 16040960235) (lf 16040960235))) (node (node (lf 1812111379) (lf 107212048007184) (lf 1153055660595642472) (lf 1812111379)) (node (lf 133602945163411) (lf 7379562404179991855128) (lf 133602945163411) (lf 133602945163411)) (node (lf 132505178546321) (lf 102263037788218) (lf 132505178546321) (lf 132505178546321)) (node (lf 141303419347121) (lf 104465416306736) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 120958896783508) (lf 12885426211) (lf 120958896783508) (lf 120958896783508)) (node (lf 138001394393267) (lf 864777995511398430) (lf 138001394393267) (lf 138001394393267)) (node (lf 1810643) (lf 14161477688) (lf 1810643) (lf 1810643)) (node (lf 14093884496544902398014) (lf 7674611236765148987428) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 4630814725) (lf 3277113) (lf 8560136020396645777450) (lf 4630814725)) (node (lf 101716168319113) (lf 7084261372214724771856) (lf 101716168319113) (lf 101716168319113)) (node (lf 97926681115943859833552900) (lf 819749695819005996) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906676901) (lf 8560117987306438590472) (lf 15906676901) (lf 15906676901))) (node (node (lf 13624270987) (lf 3342697) (lf 8707718990081450033212) (lf 13624270987)) (node (lf 16040419495) (lf 6346391613663047041048) (lf 16040419495) (lf 16040419495)) (node (lf 44535523106831) (lf 16107044940) (lf 44535523106831) (lf 44535523106831)) (node (lf 7315497005) (lf 129752305074196) (lf 7315497005) (lf 7315497005))) (node (node (lf 2080579607) (lf 107212585287704) (lf 2080579607) (lf 2080579607)) (node (lf 135802102669491) (lf 83570937462808) (lf 135802102669491) (lf 135802102669491)) (node (lf 102762974726248130400632852) (lf 105561572671552) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16846315699) (lf 127555697705016) (lf 16846315699) (lf 16846315699))) (node (node (lf 417827) (lf 15033983072) (lf 417827) (lf 417827)) (node (lf 106115557187757) (lf 1008893186003435550) (lf 106115557187757) (lf 106115557187757)) (node (lf 794717) (lf 1044957720103157796) (lf 794717) (lf 794717)) (node (lf 3350935) (lf 8707664933691781955620) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4765048839) (lf 3227973) (lf 6936804530807277813808) (lf 4765048839)) (node (lf 10994520700901422022666) (lf 6715389541134645952528) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 40136939708425) (lf 94566053675052) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781927) (lf 9003056017858387312648) (lf 16577781927) (lf 16577781927))) (node (node (lf 9731956871) (lf 3375481) (lf 1153052359107919932) (lf 9731956871)) (node (lf 62125695672361) (lf 756688305919426584) (lf 62125695672361) (lf 62125695672361)) (node (lf 8781650092016033906830) (lf 16107159664) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13503584177088541573222) (lf 127554355527716) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 10330573011789929414664) (lf 11275624488) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 35737953558553) (lf 7379472335485979164702) (lf 35737953558553) (lf 35737953558553)) (node (lf 1777815) (lf 1008919572671742028) (lf 1777815) (lf 1777815)) (node (lf 8523817079) (lf 114362363281476) (lf 8523817079) (lf 8523817079))) (node (node (lf 1026915284114751620) (lf 1080971125167358006) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 11732417495893935570974) (lf 131952670539816) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 1585320401457348688) (lf 1062965523153518652) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3490065) (lf 8560226089090658467876) (lf 3490065) (lf 3490065)))) (node (node (node (lf 79790579942186610048679940) (lf 3457359) (lf 9002866888664269963312) (lf 79790579942186610048679940)) (node (lf 33538124898341) (lf 9664659472) (lf 33538124898341) (lf 33538124898341)) (node (lf 119311039013061) (lf 12214501430) (lf 119311039013061) (lf 119311039013061)) (node (lf 132506789404873) (lf 129751902421006) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1225005488064806920) (lf 3383707) (lf 9003056050843736145988) (lf 1225005488064806920)) (node (lf 16174686353) (lf 113259898847256) (lf 16174686353) (lf 16174686353)) (node (lf 53331750395921) (lf 1008906380142968886) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129454063665) (lf 17181229094) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 2080595979) (lf 107213927055404) (lf 2080595979) (lf 2080595979)) (node (lf 105565532897432) (lf 10604183582) (lf 105565532897432) (lf 105565532897432)) (node (lf 5973286937) (lf 123153759010912) (lf 5973286937) (lf 5973286937)) (node (lf 2056315) (lf 134156391448686) (lf 2056315) (lf 2056315))) (node (node (lf 26940786663461) (lf 1080973874818842696) (lf 26940786663461) (lf 26940786663461)) (node (lf 35738222010417) (lf 864783495888109608) (lf 35738222010417) (lf 35738222010417)) (node (lf 1892581) (lf 129751499767816) (lf 1892581) (lf 1892581)) (node (lf 3440927) (lf 1153018272770555942) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1204363) (lf 3326251) (lf 6936768498711723900970) (lf 1204363)) (node (lf 97318121824421) (lf 6198790635077291409424) (lf 97318121824421) (lf 97318121824421)) (node (lf 1153027620096901296) (lf 105564659515436) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7852630117) (lf 6936741458422261956616) (lf 7852630117) (lf 7852630117))) (node (node (lf 7379454313395251101828) (lf 3473761) (lf 7231979461982978293816) (lf 7379454313395251101828)) (node (lf 11879669927) (lf 1008885487811264528) (lf 11879669927) (lf 11879669927)) (node (lf 1053955576127045770) (lf 12885884992) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16846282987) (lf 9002947934765865107470) (lf 16846282987) (lf 16846282987))) (node (node (lf 12013723795) (lf 89619862372368) (lf 12013723795) (lf 12013723795)) (node (lf 1089971177395601554) (lf 864774699795087384) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1080978823360086160) (lf 1080966173606936634) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 132506789224625) (lf 129754184122416) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10551960982613777399822) (lf 13423370312) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 138001528610987) (lf 7600959365160463040542) (lf 138001528610987) (lf 138001528610987)) (node (lf 2056415) (lf 14966980688) (lf 2056415) (lf 2056415)) (node (lf 141303419248833) (lf 1153014974101405732) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 13221568645) (lf 3178813) (lf 1153025969620500522) (lf 13221568645)) (node (lf 128105521225897) (lf 92368640737296) (lf 128105521225897) (lf 128105521225897)) (node (lf 125357547602052) (lf 837764093791649836) (lf 125357547602052) (lf 125357547602052)) (node (lf 9003074085041038983332) (lf 7674692286165279014920) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1417355) (lf 3162479) (lf 7674728343549600366652) (lf 1417355)) (node (lf 12819161231) (lf 7379409281792660979736) (lf 12819161231) (lf 12819161231)) (node (lf 100948774286038799349235726) (lf 123159127523406) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 131957302051044) (lf 1153018271562596372) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 10268893331) (lf 13087522846) (lf 10268893331) (lf 10268893331)) (node (lf 135802102669479) (lf 83571340410904) (lf 135802102669479) (lf 135802102669479)) (node (lf 680007) (lf 1080973869248512072) (lf 680007) (lf 680007)) (node (lf 8121131109) (lf 104466221613116) (lf 8121131109) (lf 8121131109))) (node (node (lf 1466531) (lf 1335416) (lf 1466531) (lf 1466531)) (node (lf 105565801365676) (lf 86869875294238) (lf 105565801365676) (lf 105565801365676)) (node (lf 1843421) (lf 1004403883113906214) (lf 1843421) (lf 1843421)) (node (lf 3178761) (lf 8560118002699601379364) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13355786375) (lf 3211591) (lf 8707691961886615994416) (lf 13355786375)) (node (lf 10994736881380117200906) (lf 7600833256674315042832) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 57729259970569) (lf 927836089292013612) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642343) (lf 81373390077966) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10671480971) (lf 3473785) (lf 1153035866567475262) (lf 10671480971)) (node (lf 35737416572945) (lf 6715389545532692463640) (lf 35737416572945) (lf 35737416572945)) (node (lf 62127843434573) (lf 837769591349788726) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175194319) (lf 17181212708) (lf 16175194319) (lf 16175194319))) (node (node (lf 10330573028832560971784) (lf 900827139132686376) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 66524279136281) (lf 8855211861385427648542) (lf 66524279136281) (lf 66524279136281)) (node (lf 1630359) (lf 1080987063388209228) (lf 1630359) (lf 1630359)) (node (lf 8523800679) (lf 17181474884) (lf 8523800679) (lf 8523800679))) (node (node (lf 10847144904496058220550) (lf 900827140743299136) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12953575607) (lf 7379517376979811090472) (lf 12953575607) (lf 12953575607)) (node (lf 9445746397716005191888) (lf 81372987424776) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3227925) (lf 8781713118765142343716) (lf 3227925) (lf 3227925)))) (node (node (node (lf 84122371432583) (lf 3375445) (lf 8707800048277673082928) (lf 84122371432583)) (node (lf 59926672416805) (lf 819734305474789392) (lf 59926672416805) (lf 59926672416805)) (node (lf 128106595131529) (lf 12214845494) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789388457) (lf 6493992582353198022670) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1225023082331250696) (lf 3506559) (lf 8707908152260916215888) (lf 1225023082331250696)) (node (lf 132504104607917) (lf 10201530392) (lf 132504104607917) (lf 132504104607917)) (node (lf 62127843385361) (lf 864793388137316410) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507192107241) (lf 103365502009386) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1269899) (lf 1080958479508570156) (lf 1269899) (lf 1269899)) (node (lf 1531963) (lf 8264961087021922041886) (lf 1531963) (lf 1531963)) (node (lf 14564270233) (lf 1004399483054063624) (lf 14564270233) (lf 14564270233)) (node (lf 8523833403) (lf 6789149506826970382372) (lf 8523833403) (lf 8523833403))) (node (node (lf 31339370061863) (lf 10939433036) (lf 31339370061863) (lf 31339370061863)) (node (lf 1441187618913452080) (lf 900812292907139112) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1876131) (lf 6125057697579801018376) (lf 1876131) (lf 1876131)) (node (lf 3178789) (lf 8560118003799113007142) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 155655) (lf 3326245) (lf 8707709970787567370278) (lf 155655)) (node (lf 57727112241161) (lf 13087260748) (lf 57727112241161) (lf 57727112241161)) (node (lf 141300197744825) (lf 927833887852838952) (lf 141300197744825) (lf 141300197744825)) (node (lf 1990891) (lf 8560027915313891016712) (lf 1990891) (lf 1990891))) (node (node (lf 110512261111943) (lf 3359063) (lf 1153049059767681072) (lf 110512261111943)) (node (lf 11611234469) (lf 7600923328666862616592) (lf 11611234469) (lf 11611234469)) (node (lf 8560262142083443769540) (lf 12482936890) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1049465172316979368) (lf 8560036925811680657422) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 114910844559503) (lf 878296495001272336) (lf 1153051260938453072) (lf 114910844559503)) (node (lf 8855301943827363070096) (lf 819738703521300504) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 132505178595529) (lf 7600959380553625829434) (lf 132505178595529) (lf 132505178595529)) (node (lf 141303419363537) (lf 129753781469226) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 12550627475) (lf 12215148598) (lf 12550627475) (lf 12550627475)) (node (lf 34638576115755) (lf 837756397210255390) (lf 34638576115755) (lf 34638576115755)) (node (lf 680011) (lf 14966620196) (lf 680011) (lf 680011)) (node (lf 7852630077) (lf 8781397866791225835556) (lf 7852630077) (lf 7852630077)))) (node (node (node (lf 7158066364012550996100) (lf 3277107) (lf 9002803834970951778346) (lf 7158066364012550996100)) (node (lf 128104984289447) (lf 684626313297985552) (lf 128104984289447) (lf 128104984289447)) (node (lf 1663171) (lf 123156845821996) (lf 1663171) (lf 1663171)) (node (lf 6778560549) (lf 7010555456314998652936) (lf 6778560549) (lf 6778560549))) (node (node (lf 2885804043) (lf 3195235) (lf 8560226100085774745656) (lf 2885804043)) (node (lf 11879637135) (lf 927820696129224720) (lf 11879637135) (lf 11879637135)) (node (lf 100344827939109294114947140) (lf 123158724870216) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941613) (lf 93468420816916) (lf 1941613) (lf 1941613))) (node (node (lf 1243006692703223812) (lf 878301993096364056) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 31339772796967) (lf 1008889885857775640) (lf 31339772796967) (lf 31339772796967)) (node (lf 679955) (lf 105561169952832) (lf 679955) (lf 679955)) (node (lf 9445818464107209818288) (lf 129754318340146) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 999903581552459926) (lf 13826023502) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 9224218816401005428890) (lf 86869874933790) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 2056395) (lf 2097235) (lf 2056395) (lf 2056395)) (node (lf 141303352131776) (lf 7231916400593078714404) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 13221666949) (lf 3408193) (lf 1153049059365027882) (lf 13221666949)) (node (lf 8560081976655523119240) (lf 7600815242275805528080) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 15503794375) (lf 7600959372857044434988) (lf 15503794375) (lf 15503794375)) (node (lf 6912794663) (lf 1153025967338799112) (lf 6912794663) (lf 6912794663))) (node (node (lf 1171471) (lf 3408241) (lf 8560226102284798001212) (lf 1171471)) (node (lf 1071953479747289230) (lf 711652312061558808) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 131405666967695) (lf 16107044948) (lf 131405666967695) (lf 131405666967695)) (node (lf 131957302001836) (lf 96768029491236) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 12282159251) (lf 900827138461597726) (lf 12282159251) (lf 12282159251)) (node (lf 7010591510958326464662) (lf 8264898036627138740254) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 581655) (lf 1008916274136907848) (lf 581655) (lf 581655)) (node (lf 16443654372) (lf 130854501072956) (lf 16443654372) (lf 16443654372))) (node (node (lf 10773348921001831055364) (lf 1597566) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 35738356211743) (lf 102265856147496) (lf 35738356211743) (lf 35738356211743)) (node (lf 1843423) (lf 950367285326413872) (lf 1843423) (lf 1843423)) (node (lf 3211535) (lf 7674692301558441803812) (lf 3211535) (lf 3211535)))) (node (node (node (lf 7305658333200028598407) (lf 3375437) (lf 7674692308155511570480) (lf 7305658333200028598407)) (node (lf 12550758539) (lf 105562780467216) (lf 12550758539) (lf 12550758539)) (node (lf 99135754527527676485861384) (lf 1080958477025542188) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66527500509225) (lf 96766553096206) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 13892837519) (lf 3391869) (lf 1153051259730493502) (lf 13892837519)) (node (lf 11879686289) (lf 8855211858086892765208) (lf 11879686289) (lf 11879686289)) (node (lf 62128917192783) (lf 7379562420672666271798) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856946225) (lf 103365233573926) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 828746454143238280) (lf 107213658980392) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 11511308769138242404392) (lf 105563719991326) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 5973385289) (lf 113258154065998) (lf 5973385289) (lf 5973385289)) (node (lf 66528440295481) (lf 129757942218856) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 15503532199) (lf 107215269298240) (lf 15503532199) (lf 15503532199)) (node (lf 12819325087) (lf 837761897721184296) (lf 12819325087) (lf 12819325087)) (node (lf 843877) (lf 97865662087176) (lf 843877) (lf 843877)) (node (lf 3408153) (lf 1153014974235623462) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1204357) (lf 3309863) (lf 8560226090190170095654) (lf 1204357)) (node (lf 31338833158153) (lf 13087260756) (lf 31338833158153) (lf 31338833158153)) (node (lf 141300197728433) (lf 92367030485032) (lf 141300197728433) (lf 141300197728433)) (node (lf 1990819) (lf 6494001586253917896712) (lf 1990819) (lf 1990819))) (node (node (lf 110512261111941) (lf 3359067) (lf 1153052358302613552) (lf 110512261111941)) (node (lf 103915728511141) (lf 7600959357463881646096) (lf 103915728511141) (lf 103915728511141)) (node (lf 8560262142083443769480) (lf 12483280954) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7315742795) (lf 8560117990604973473806) (lf 7315742795) (lf 7315742795))) (node (node (lf 114910844559497) (lf 878307490117713936) (lf 9003074085033454960744) (lf 114910844559497)) (node (lf 11289920815357025861650) (lf 837753099212242968) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 132505178595473) (lf 927843785873408058) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507057856721) (lf 97868346441776) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1548437) (lf 12483584058) (lf 1548437) (lf 1548437)) (node (lf 105016045559979) (lf 837756400565698590) (lf 105016045559979) (lf 105016045559979)) (node (lf 1007643) (lf 14966669354) (lf 1007643) (lf 1007643)) (node (lf 1711434935858593852) (lf 6789167521225479897124) (lf 1711434935858593852) (lf 1711434935858593852)))) (node (node (node (lf 4630585349) (lf 3424567) (lf 8707691958588081111082) (lf 4630585349)) (node (lf 101716705222821) (lf 6198817656675055681552) (lf 101716705222821) (lf 101716705222821)) (node (lf 46734412128261) (lf 6863008545114027376684) (lf 46734412128261) (lf 46734412128261)) (node (lf 15638241445) (lf 8707664918298619166728) (lf 15638241445) (lf 15638241445))) (node (node (lf 1400971) (lf 3211625) (lf 9003056044246666379320) (lf 1400971)) (node (lf 16040468623) (lf 1008885489824694288) (lf 16040468623) (lf 16040468623)) (node (lf 12249124504285601153092) (lf 13825065036) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 62129722466349) (lf 107762072190996) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10268876933) (lf 107212584943640) (lf 10268876933) (lf 10268876933)) (node (lf 105015777091763) (lf 927825094175735832) (lf 105015777091763) (lf 105015777091763)) (node (lf 64327135043605) (lf 927847084810944576) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852679219) (lf 103366441533496) (lf 7852679219) (lf 7852679219))) (node (node (lf 303139) (lf 1597524) (lf 303139) (lf 303139)) (node (lf 4094124077) (lf 1080950779504394270) (lf 4094124077) (lf 4094124077)) (node (lf 1810525) (lf 1004399484933111844) (lf 1810525) (lf 1810525)) (node (lf 3252619) (lf 8781442902787499622436) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2617319431) (lf 3547567) (lf 1153055656434892842) (lf 2617319431)) (node (lf 1400875) (lf 756683910288834576) (lf 1400875) (lf 1400875)) (node (lf 8486430125394151096454) (lf 927836086473424940) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257831) (lf 1153035862943596552) (lf 15638257831) (lf 15638257831))) (node (node (lf 87420906365067) (lf 3277173) (lf 8781713131959281877052) (lf 87420906365067)) (node (lf 1450033) (lf 7379454317788934766616) (lf 1450033) (lf 1450033)) (node (lf 8191291231262545068174) (lf 15033368672) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 69826572574799) (lf 104464611000356) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1253401) (lf 1080971123556745246) (lf 1253401) (lf 1253401)) (node (lf 9076653868811560468630) (lf 94568603549726) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827033) (lf 8855446071655795523656) (lf 1827033) (lf 1827033)) (node (lf 2007268) (lf 129755123646526) (lf 2007268) (lf 2007268))) (node (node (lf 1026915284316102818) (lf 107214598209590) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 69823216705591) (lf 113260972589096) (lf 69823216705591) (lf 69823216705591)) (node (lf 12986944728738600517712) (lf 1071972721602969648) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3408145) (lf 1153024869706203172) (lf 3408145) (lf 3408145)))) (node (node (node (lf 40133852274697) (lf 3359055) (lf 9002857881465015205936) (lf 40133852274697)) (node (lf 26941055131685) (lf 9664364560) (lf 26941055131685) (lf 26941055131685)) (node (lf 128107132035271) (lf 109963377180726) (lf 128107132035271) (lf 128107132035271)) (node (lf 108807751456828358694338600) (lf 107761669537806) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 44531361898505) (lf 3506557) (lf 9002947964452679057476) (lf 44531361898505)) (node (lf 16174686377) (lf 105563317338136) (lf 16174686377) (lf 16174686377)) (node (lf 62127843418185) (lf 900819989488533558) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129722695761) (lf 129753513033766) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 972878684850651272) (lf 878301994438541356) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 106115288604825) (lf 10603888670) (lf 106115288604825) (lf 106115288604825)) (node (lf 8120967257) (lf 123153356161108) (lf 8120967257) (lf 8120967257)) (node (lf 13872496543863466033208) (lf 130857722298476) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 127005875298439) (lf 109964249628744) (lf 127005875298439) (lf 127005875298439)) (node (lf 35738356260921) (lf 7600923341861002149928) (lf 35738356260921) (lf 35738356260921)) (node (lf 942183) (lf 107761266884616) (lf 942183) (lf 942183)) (node (lf 3522841) (lf 7674638259462424887334) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1204359) (lf 3244331) (lf 1153055656166457382) (lf 1204359)) (node (lf 57728186064937) (lf 131954482544752) (lf 57728186064937) (lf 57728186064937)) (node (lf 1153027620231151800) (lf 92367433433128) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852597349) (lf 8781397851398063046664) (lf 7852597349) (lf 7852597349))) (node (node (lf 110512261243017) (lf 3375457) (lf 8707709980683172020280) (lf 110512261243017)) (node (lf 12684992677) (lf 900799098364952592) (lf 12684992677) (lf 12684992677)) (node (lf 7181279307) (lf 12885590080) (lf 7181279307) (lf 7181279307)) (node (lf 16846266603) (lf 7674728318260832927758) (lf 16846266603) (lf 16846266603))) (node (node (lf 3422724115) (lf 1008913528579162128) (lf 1153052362329145452) (lf 3422724115)) (node (lf 133603213598867) (lf 864774696439644184) (lf 133603213598867) (lf 133603213598867)) (node (lf 132506252353681) (lf 1008908579166224442) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507057660081) (lf 107763951239216) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1302559) (lf 12886237248) (lf 1302559) (lf 1302559)) (node (lf 138001394393259) (lf 8855301933377975222302) (lf 138001394393259) (lf 138001394393259)) (node (lf 1810635) (lf 12617146428) (lf 1810635) (lf 1810635)) (node (lf 14093884496544365527102) (lf 8560054952304818077732) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1122437) (lf 3359035) (lf 8707709972986590625834) (lf 1122437)) (node (lf 128105521160357) (lf 7379409277394614468624) (lf 128105521160357) (lf 128105521160357)) (node (lf 125357748953282) (lf 8855256905078282829868) (lf 125357748953282) (lf 125357748953282)) (node (lf 16443547845) (lf 8707691939896383438856) (lf 16443547845) (lf 16443547845))) (node (node (lf 11476885643) (lf 3178861) (lf 8781505966376422457404) (lf 11476885643)) (node (lf 12819193999) (lf 86871619387416) (lf 12819193999) (lf 12819193999)) (node (lf 61028331806735) (lf 983116) (lf 61028331806735) (lf 61028331806735)) (node (lf 110016382146554406048989228) (lf 130851816718356) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 3691192343) (lf 10603487262) (lf 3691192343) (lf 3691192343)) (node (lf 105015777091751) (lf 83571340115992) (lf 105015777091751) (lf 105015777091751)) (node (lf 729159) (lf 105561572966464) (lf 729159) (lf 729159)) (node (lf 8121131123) (lf 129754720993336) (lf 8121131123) (lf 8121131123))) (node (node (lf 1351843) (lf 16107462768) (lf 1351843) (lf 1351843)) (node (lf 12953559227) (lf 1008893186406088734) (lf 12953559227) (lf 12953559227)) (node (lf 6241820749) (lf 1062965521542905892) (lf 6241820749) (lf 6241820749)) (node (lf 3482023) (lf 6936804524210208047140) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9597689991) (lf 3260741) (lf 7010591507102250238000) (lf 9597689991)) (node (lf 10994736881380184383522) (lf 6862963493724590800912) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 57729259986953) (lf 94566456328236) (lf 57729259986953) (lf 57729259986953)) (node (lf 15503777959) (lf 9003074032256896827400) (lf 15503777959) (lf 15503777959))) (node (node (lf 10671497359) (lf 3408249) (lf 1153055657642852412) (lf 10671497359)) (node (lf 35737416605713) (lf 756688308335345688) (lf 35737416605713) (lf 35737416605713)) (node (lf 1712209) (lf 1032312) (lf 1712209) (lf 1712209)) (node (lf 13503521126143666995278) (lf 129753378816036) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 10330573028832560988180) (lf 13087604776) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 66524816023607) (lf 774706002426953758) (lf 66524816023607) (lf 66524816023607)) (node (lf 1728711) (lf 1080977167783411788) (lf 1728711) (lf 1728711)) (node (lf 8121147495) (lf 127556503011396) (lf 8121147495) (lf 8121147495))) (node (node (lf 1368103) (lf 107214598504502) (lf 1368103) (lf 1368103)) (node (lf 106115691405495) (lf 11275272232) (lf 106115691405495) (lf 106115691405495)) (node (lf 1585320401457315920) (lf 1062977069569114216) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3522833) (lf 8707908128071660404772) (lf 3522833) (lf 3522833)))) (node (node (node (lf 79791760533807327459983364) (lf 3539279) (lf 1153025970023153712) (lf 79791760533807327459983364)) (node (lf 59926403964965) (lf 9664708624) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107132035269) (lf 123157516910646) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789404841) (lf 130851414065166) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1225023080250851336) (lf 3408255) (lf 9003074065242245660740) (lf 1225023080250851336)) (node (lf 106114751766697) (lf 10201235480) (lf 106114751766697) (lf 106114751766697)) (node (lf 62127843418129) (lf 1008906380545622070) (lf 62127843418129) (lf 62127843418129)) (node (lf 13577312605488510992464) (lf 96768432144426) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3959676955) (lf 927836092177694764) (lf 3959676955) (lf 3959676955)) (node (lf 101717040758936) (lf 10604232734) (lf 101717040758936) (lf 101717040758936)) (node (lf 8120901657) (lf 131949852033136) (lf 8120901657) (lf 8120901657)) (node (lf 1040507) (lf 17181818990) (lf 1040507) (lf 1040507))) (node (node (lf 31338833174565) (lf 109964249989192) (lf 31338833174565) (lf 31338833174565)) (node (lf 1441187619047702584) (lf 900812289551695912) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925349) (lf 130851011411976) (lf 1925349) (lf 1925349)) (node (lf 3473695) (lf 6936804525309719674918) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1335435) (lf 3457325) (lf 7010555475006696325162) (lf 1335435)) (node (lf 101716168335525) (lf 6346364587667236257808) (lf 101716168335525) (lf 101716168335525)) (node (lf 565315) (lf 109962706092076) (lf 565315) (lf 565315)) (node (lf 7315693637) (lf 8707628889501600137224) (lf 7315693637) (lf 7315693637))) (node (node (lf 7379454317793297612932) (lf 3490145) (lf 7674701319752812838968) (lf 7379454317793297612932)) (node (lf 12819243179) (lf 1080943082922934288) (lf 12819243179) (lf 12819243179)) (node (lf 44535388921925) (lf 12885934144) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040943819) (lf 8707908115977032499214) (lf 16040943819) (lf 16040943819))) (node (node (lf 7748434236364146507923) (lf 107212048416784) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1089973376418857106) (lf 7600959361861928157208) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1080987069898670224) (lf 102263038083130) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 141303419117745) (lf 130853695766576) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10551960982613777367054) (lf 622627) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 7010609527555859234970) (lf 8855337962174994251806) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1826971) (lf 15839420524) (lf 1826971) (lf 1826971)) (node (lf 17248944352) (lf 6567833613938326896676) (lf 17248944352) (lf 17248944352)))) (node (node (node (lf 1220741) (lf 3244349) (lf 1153029268155433002) (lf 1220741)) (node (lf 128104984289417) (lf 6715371526736136437776) (lf 128104984289417) (lf 128104984289417)) (node (lf 1630279) (lf 7600896322462261133356) (lf 1630279) (lf 1630279)) (node (lf 7449944167) (lf 8560136001704948105224) (lf 7449944167) (lf 7449944167))) (node (node (lf 1187973) (lf 3244399) (lf 8560172059089269456956) (lf 1187973)) (node (lf 16040583335) (lf 711652309108768792) (lf 16040583335) (lf 16040583335)) (node (lf 100949364644900102929465358) (lf 131955220676686) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1080994218402152620) (lf 8707800032884510294036) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 10671562903) (lf 819744752982736926) (lf 10671562903) (lf 10671562903)) (node (lf 105015642841255) (lf 92369580261406) (lf 105015642841255) (lf 105015642841255)) (node (lf 974931) (lf 109959216463944) (lf 974931) (lf 974931)) (node (lf 8121131093) (lf 107764756545596) (lf 8121131093) (lf 8121131093))) (node (node (lf 1351717) (lf 983107) (lf 1351717) (lf 1351717)) (node (lf 1564735) (lf 94569274638376) (lf 1564735) (lf 1564735)) (node (lf 794719) (lf 1044957720237375526) (lf 794719) (lf 794719)) (node (lf 3227913) (lf 8707691955289546227748) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11208351879) (lf 3293511) (lf 9002839867066505691184) (lf 11208351879)) (node (lf 12550774955) (lf 774698308798349328) (lf 12550774955) (lf 12550774955)) (node (lf 57729796874249) (lf 1080958476085788716) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500755017) (lf 7674512145478718750734) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 113810124955787) (lf 3506553) (lf 8707908142365311565886) (lf 113810124955787)) (node (lf 62125695639569) (lf 6862963498122637312024) (lf 62125695639569) (lf 62125695639569)) (node (lf 44535523155985) (lf 837769591886659638) (lf 44535523155985) (lf 44535523155985)) (node (lf 1080995317913796814) (lf 93469628776486) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 84122774184073) (lf 107213658619944) (lf 84122774184073) (lf 84122774184073)) (node (lf 35737953443865) (lf 774706005379743774) (lf 35737953443865) (lf 35737953443865)) (node (lf 2023575) (lf 123153758814284) (lf 2023575) (lf 2023575)) (node (lf 8523800631) (lf 129756331606096) (lf 8523800631) (lf 8523800631))) (node (node (lf 88859811120682653817520134) (lf 105564055633984) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 106115691372703) (lf 8264961092519480180776) (lf 106115691372703) (lf 106115691372703)) (node (lf 1013431976714764496) (lf 90169080578056) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3277077) (lf 9003074047650059616292) (lf 3277077) (lf 3277077)))) (node (node (node (lf 92918464454791) (lf 3391829) (lf 8781587024572645507120) (lf 92918464454791)) (node (lf 59927477755949) (lf 7379535378184181071888) (lf 59927477755949) (lf 59927477755949)) (node (lf 128107668971721) (lf 105565599039546) (lf 128107668971721) (lf 128107668971721)) (node (lf 128108474212521) (lf 6789140487533087719438) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 9731956873) (lf 3539327) (lf 8781695128555888640080) (lf 9731956873)) (node (lf 106114751733905) (lf 10201579544) (lf 106114751733905) (lf 106114751733905)) (node (lf 62128917192721) (lf 864793388674187322) (lf 62128917192721) (lf 62128917192721)) (node (lf 141303419363565) (lf 104465013653546) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1532059) (lf 1080971124496269356) (lf 1532059) (lf 1532059)) (node (lf 34638710399027) (lf 819742001653530654) (lf 34638710399027) (lf 34638710399027)) (node (lf 123159866572952) (lf 1062965520066510862) (lf 123159866572952) (lf 123159866572952)) (node (lf 16846315707) (lf 6936723459416915230756) (lf 16846315707) (lf 16846315707))) (node (node (lf 26940786663433) (lf 13086916684) (lf 26940786663433) (lf 26940786663433)) (node (lf 106115691421881) (lf 1008898681950797864) (lf 106115691421881) (lf 106115691421881)) (node (lf 1925351) (lf 6272631650169745866760) (lf 1925351) (lf 1925351)) (node (lf 3195173) (lf 8707691956389057855526) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3162407) (lf 8781496947082539794470) (lf 77978150488493595035746308)) (node (lf 31339370061861) (lf 123158389325908) (lf 31339370061861) (lf 31339370061861)) (node (lf 141300197744817) (lf 927833890268758056) (lf 141300197744817) (lf 141300197744817)) (node (lf 1925315) (lf 8707601867903835865096) (lf 1925315) (lf 1925315))) (node (node (lf 84122371432581) (lf 3408215) (lf 8781713125362212110384) (lf 84122371432581)) (node (lf 130303739125925) (lf 864770301345923088) (lf 130303739125925) (lf 130303739125925)) (node (lf 7969930299079227113608) (lf 123157785346106) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1080992019110232232) (lf 7674611224670521081870) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 11879456905) (lf 10939924496) (lf 1153052360450097232) (lf 11879456905)) (node (lf 1466419) (lf 7379535382582227583000) (lf 1466419) (lf 1466419)) (node (lf 114912858284177) (lf 900822188109135930) (lf 114912858284177) (lf 114912858284177)) (node (lf 141303419363505) (lf 130853293113386) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 12550627467) (lf 12214362166) (lf 12550627467) (lf 12550627467)) (node (lf 94905178124558541550665754) (lf 837756397747126302) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 679963) (lf 14161330214) (lf 679963) (lf 679963)) (node (lf 1711434936395595868) (lf 1153012775078117412) (lf 1711434936395595868) (lf 1711434936395595868)))) (node (node (node (lf 1089541) (lf 3309875) (lf 1153018273038991402) (lf 1089541)) (node (lf 101716168335497) (lf 7600743184681767469072) (lf 101716168335497) (lf 101716168335497)) (node (lf 1613893) (lf 131952938975276) (lf 1613893) (lf 1613893)) (node (lf 15906709733) (lf 8560081958509419560968) (lf 15906709733) (lf 15906709733))) (node (node (lf 5033517067) (lf 3228003) (lf 1153035866164822072) (lf 5033517067)) (node (lf 16040468647) (lf 927820696531877904) (lf 16040468647) (lf 16040468647)) (node (lf 12249052440094493458500) (lf 131954818023496) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 7315742797) (lf 96766955749396) (lf 7315742797) (lf 7315742797))) (node (node (lf 1243039678052057092) (lf 878307490654584856) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 34638441930791) (lf 83570937397272) (lf 34638441930791) (lf 34638441930791)) (node (lf 1728707) (lf 105561572606016) (lf 1728707) (lf 1728707)) (node (lf 9445818464106941382832) (lf 130853829984306) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 999903581552459918) (lf 688163) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1548349) (lf 927828390294700062) (lf 1548349) (lf 1548349)) (node (lf 1663131) (lf 2097375) (lf 1663131) (lf 1663131)) (node (lf 141303352131776) (lf 7674638258362913259556) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 13221798021) (lf 3440961) (lf 9003074050948594499626) (lf 13221798021)) (node (lf 8560118005452542083208) (lf 756683907872915472) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 13490512007) (lf 8265042159511796252716) (lf 13490512007) (lf 13490512007)) (node (lf 16040927463) (lf 9002893888271801679880) (lf 16040927463) (lf 16040927463))) (node (node (lf 43432789811215) (lf 3457393) (lf 1153035866433257532) (lf 43432789811215)) (node (lf 1071961176731369614) (lf 711652312464211992) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 113813078204559) (lf 983124) (lf 113813078204559) (lf 113813078204559)) (node (lf 1957999) (lf 97867541135396) (lf 1957999) (lf 1957999))) (node (node (lf 10671546503) (lf 107212987531294) (lf 10671546503) (lf 10671546503)) (node (lf 9076653869361651925158) (lf 8855193846986918133790) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 974871) (lf 1080973869248577608) (lf 974871) (lf 974871)) (node (lf 16443654372) (lf 134153036005436) (lf 16443654372) (lf 16443654372))) (node (node (lf 10773348923200854310916) (lf 878307492667850806) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 69823350956087) (lf 105564391079976) (lf 69823350956087) (lf 69823350956087)) (node (lf 1827023) (lf 1044951123838697520) (lf 1827023) (lf 1827023)) (node (lf 3293455) (lf 8560136017098110894116) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1122313) (lf 3391821) (lf 8560136023695180660784) (lf 1122313)) (node (lf 15772115115) (lf 109960827043856) (lf 15772115115) (lf 15772115115)) (node (lf 114912455614661) (lf 94566456688684) (lf 114912455614661) (lf 114912455614661)) (node (lf 108807751488355205487820872) (lf 97866064740366) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 7600770206283894702214) (lf 3416479) (lf 1153052359242137662) (lf 7600770206283894702214)) (node (lf 16174686381) (lf 774702706844860440) (lf 16174686381) (lf 16174686381)) (node (lf 53331750412305) (lf 7600923349557583544374) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129856913489) (lf 107763280150566) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 972861642219094152) (lf 107213659029544) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 106115288719529) (lf 109961766567966) (lf 106115288719529) (lf 106115288719529)) (node (lf 8120901717) (lf 8855446074954330406990) (lf 8120901717) (lf 8120901717)) (node (lf 66528306077753) (lf 130857453863016) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 127005875314855) (lf 1080971125838446656) (lf 127005875314855) (lf 127005875314855)) (node (lf 12819292319) (lf 837761898123837480) (lf 12819292319) (lf 12819292319)) (node (lf 876645) (lf 101164197019656) (lf 876645) (lf 876645)) (node (lf 3424537) (lf 6789194543922755797030) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1335429) (lf 3326247) (lf 8707908129171172032550) (lf 1335429)) (node (lf 57728185999397) (lf 1080987068958376032) (lf 57728185999397) (lf 57728185999397)) (node (lf 141300197695665) (lf 92367433138216) (lf 141300197695665) (lf 141300197695665)) (node (lf 8929278100447367282850) (lf 6936723444023752441864) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 92919001391241) (lf 3391835) (lf 1153055656837546032) (lf 92919001391241)) (node (lf 11879686309) (lf 900799095949033488) (lf 11879686309) (lf 11879686309)) (node (lf 8560262142083443753096) (lf 109964048269376) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7315742763) (lf 8781496933888400261134) (lf 7315742763) (lf 7315742763))) (node (node (lf 936845489248256136) (lf 900809545336029200) (lf 1153051262549065832) (lf 936845489248256136)) (node (lf 102816619585683) (lf 837753101628162072) (lf 102816619585683) (lf 102816619585683)) (node (lf 132506252353737) (lf 1080966172667183162) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507057856689) (lf 101166881374256) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1810581) (lf 12482797626) (lf 1810581) (lf 1810581)) (node (lf 138001528627387) (lf 7379562407478526738462) (lf 138001528627387) (lf 138001528627387)) (node (lf 104576584825608356753915930) (lf 14161412144) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1711431637323710524) (lf 6936741473815424745508) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 2483200005) (lf 3506487) (lf 7231970447087142141994) (lf 2483200005)) (node (lf 97318121808009) (lf 6346391609265000529936) (lf 97318121808009) (lf 97318121808009)) (node (lf 97926681079912863791333380) (lf 819749695282135084) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443613413) (lf 6936804508817045258248) (lf 16443613413) (lf 16443613413))) (node (node (lf 1663115) (lf 3228009) (lf 1153051259327840312) (lf 1663115)) (node (lf 12819194023) (lf 79173293899792) (lf 12819194023) (lf 12819194023)) (node (lf 12249124504285802504260) (lf 688204) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 7315693645) (lf 114359142055956) (lf 7315693645) (lf 7315693645))) (node (node (lf 83572884127876) (lf 1080971123154092056) (lf 83572884127876) (lf 83572884127876)) (node (lf 101717107957927) (lf 1008889885857841176) (lf 101717107957927) (lf 101717107957927)) (node (lf 102762974726248130400632900) (lf 1008911876090396736) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16846332147) (lf 104465953177656) (lf 16846332147) (lf 16846332147))) (node (node (lf 319523) (lf 15033172003) (lf 319523) (lf 319523)) (node (lf 4362575917) (lf 86869472346142) (lf 4362575917) (lf 4362575917)) (node (lf 6510321749) (lf 1004403882979688484) (lf 6510321749) (lf 6510321749)) (node (lf 3285391) (lf 9002803831672416895012) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4764803079) (lf 3178821) (lf 8707664940288851722288) (lf 4764803079)) (node (lf 32438613270539) (lf 756683910691487760) (lf 32438613270539) (lf 32438613270539)) (node (lf 1646665) (lf 1008900880974053420) (lf 1646665) (lf 1646665)) (node (lf 16577847527) (lf 8707908112678497615880) (lf 16577847527) (lf 16577847527))) (node (node (lf 9731956875) (lf 3342709) (lf 9003074060844199149628) (lf 9731956875)) (node (lf 35737416605737) (lf 756688305382555672) (lf 35737416605737) (lf 35737416605737)) (node (lf 8781650092566125297806) (lf 15033417824) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 69826438324303) (lf 107763145932836) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 31337759285257) (lf 107212987891742) (lf 31337759285257) (lf 31337759285257)) (node (lf 1515577) (lf 6715389548831227346974) (lf 1515577) (lf 1515577)) (node (lf 1777863) (lf 1080973869785677896) (lf 1777863) (lf 1777863)) (node (lf 2023543) (lf 134153170223166) (lf 2023543) (lf 2023543))) (node (node (lf 8412490009117514285188) (lf 1008913531129298998) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 69823216705567) (lf 11274977320) (lf 69823216705567) (lf 69823216705567)) (node (lf 12986944728738600517712) (lf 1044951124375568440) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3440913) (lf 8707718976887310499876) (lf 3440913) (lf 3440913)))) (node (node (node (lf 40134926016521) (lf 3408207) (lf 1153024870511509552) (lf 40134926016521)) (node (lf 33538393350187) (lf 123154966773776) (lf 33538393350187) (lf 33538393350187)) (node (lf 114912455614601) (lf 12214435894) (lf 114912455614601) (lf 114912455614601)) (node (lf 108807751488355205487591464) (lf 114358739402766) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 44533509398543) (lf 3539325) (lf 1153035866970128452) (lf 44533509398543)) (node (lf 12953460881) (lf 109961363914776) (lf 12953460881) (lf 12953460881)) (node (lf 44535388905489) (lf 100064014467126) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129722695729) (lf 130853024677926) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1269787) (lf 837764099630121004) (lf 1269787) (lf 1269787)) (node (lf 864792845495894168) (lf 123155906297886) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 6510288921) (lf 131949851967572) (lf 6510288921) (lf 6510288921)) (node (lf 13872496543862660726840) (lf 134156257230956) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 8486322021408760414342) (lf 927851487487967304) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 35738356260913) (lf 864783493069537320) (lf 35738356260913) (lf 35738356260913)) (node (lf 942187) (lf 114358336749576) (lf 942187) (lf 942187)) (node (lf 3359007) (lf 8560081975002093977638) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1335431) (lf 3260715) (lf 6567833617236861780010) (lf 1335431)) (node (lf 57727649128457) (lf 13087260792) (lf 57727649128457) (lf 57727649128457)) (node (lf 1153027620231151792) (lf 100067101294636) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7047258181) (lf 1153012773199069192) (lf 7047258181) (lf 7047258181))) (node (node (lf 6198790635083801870468) (lf 3408225) (lf 8781496956978144444472) (lf 6198790635083801870468)) (node (lf 15906218149) (lf 900799098767605776) (lf 15906218149) (lf 15906218149)) (node (lf 15772278987) (lf 123158187999296) (lf 15772278987) (lf 15772278987)) (node (lf 15906726091) (lf 9002893891570336563214) (lf 15906726091) (lf 15906726091))) (node (node (lf 10134659219) (lf 1080971122617221136) (lf 1153055660864077932) (lf 10134659219)) (node (lf 837769598262853778) (lf 864774696976515096) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1080987069898670280) (lf 1008908579568877626) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 141303419314385) (lf 114361021104176) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10551960965571011592206) (lf 12885450816) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 105015911276715) (lf 864777997927317534) (lf 105015911276715) (lf 105015911276715)) (node (lf 2056413) (lf 14161576004) (lf 2056413) (lf 2056413)) (node (lf 14093884494345342271550) (lf 8707628904894762926116) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 10000343173) (lf 3391803) (lf 1153024870108856362) (lf 10000343173)) (node (lf 128104447385737) (lf 711647914015047696) (lf 128104447385737) (lf 128104447385737)) (node (lf 109964384813188) (lf 819749698234925100) (lf 109964384813188) (lf 109964384813188)) (node (lf 16443547813) (lf 9002839845076273135624) (lf 16443547813) (lf 16443547813))) (node (node (lf 13624500363) (lf 3244397) (lf 9002866895261339729980) (lf 13624500363)) (node (lf 16040583339) (lf 6862900447727854010392) (lf 16040583339) (lf 16040583339)) (node (lf 61028197523471) (lf 1032268) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507057873069) (lf 17181081620) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 2080563219) (lf 10940039198) (lf 2080563219) (lf 2080563219)) (node (lf 135802505339063) (lf 1008889887468552216) (lf 135802505339063) (lf 135802505339063)) (node (lf 974937) (lf 927851479636213832) (lf 974937) (lf 974937)) (node (lf 66528306159701) (lf 134152767569976) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1368227) (lf 16107724912) (lf 1368227) (lf 1368227)) (node (lf 12685107373) (lf 1080950780041494558) (lf 12685107373) (lf 12685107373)) (node (lf 761941) (lf 950356289538883622) (lf 761941) (lf 761941)) (node (lf 3514795) (lf 7010591500505180471332) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10134560903) (lf 3293509) (lf 7674674293757002055728) (lf 10134560903)) (node (lf 10994736873683535806474) (lf 7379472327789397770256) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 57729796874309) (lf 8265069181109560524844) (lf 57729796874309) (lf 57729796874309)) (node (lf 9076870068535266164902) (lf 1153051256106614792) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 113810124972175) (lf 3424633) (lf 8707746012778725933118) (lf 113810124972175)) (node (lf 62126769446957) (lf 756688308737998872) (lf 62126769446957) (lf 62126769446957)) (node (lf 44535523156041) (lf 7084387493895012302902) (lf 44535523156041) (lf 44535523156041)) (node (lf 16175194347) (lf 130852890460196) (lf 16175194347) (lf 16175194347))) (node (node (lf 84628054252196339615170568) (lf 864783491727163427) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 31339772715033) (lf 7600833264370896437278) (lf 31339772715033) (lf 31339772715033)) (node (lf 1728663) (lf 113258154016844) (lf 1728663) (lf 1728663)) (node (lf 8121147447) (lf 129755526299716) (lf 8121147447) (lf 8121147447))) (node (node (lf 10846928731713944436742) (lf 107214598553654) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 12953575611) (lf 11275321384) (lf 12953575611) (lf 12953575611)) (node (lf 141302345474257) (lf 78074452492296) (lf 141302345474257) (lf 141302345474257)) (node (lf 3178773) (lf 8781695104366632828964) (lf 3178773) (lf 3178773)))) (node (node (node (lf 79791760605864921497911300) (lf 3178833) (lf 1153029268558086192) (lf 79791760605864921497911300)) (node (lf 59927477723179) (lf 6863008529720864587792) (lf 59927477723179) (lf 59927477723179)) (node (lf 114912455598217) (lf 131953610063926) (lf 114912455598217) (lf 114912455598217)) (node (lf 128108608430249) (lf 134149948997646) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1225023082331250702) (lf 3441023) (lf 9003083072441500418116) (lf 1225023082331250702)) (node (lf 132503030833321) (lf 123155503644696) (lf 132503030833321) (lf 132503030833321)) (node (lf 62128917192777) (lf 1080963974583681078) (lf 62128917192777) (lf 62128917192777)) (node (lf 13577312605488510795824) (lf 97867943788586) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1302683) (lf 927848737165393964) (lf 1302683) (lf 1302683)) (node (lf 864792845495894168) (lf 6863008537417445982238) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 15101272265) (lf 14161084424) (lf 15101272265) (lf 15101272265)) (node (lf 1007723) (lf 17181868148) (lf 1007723) (lf 1007723))) (node (node (lf 22542605918217) (lf 109964250038344) (lf 22542605918217) (lf 22542605918217)) (node (lf 1441187619047702576) (lf 900812290088566824) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1990885) (lf 134149546344456) (lf 1990885) (lf 1990885)) (node (lf 3490079) (lf 7010591501604692099110) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1597579) (lf 3162419) (lf 7674638261661448142890) (lf 1597579)) (node (lf 92919941079177) (lf 83572547584016) (lf 92919941079177) (lf 92919941079177)) (node (lf 581699) (lf 11543347244) (lf 581699) (lf 581699)) (node (lf 7315693605) (lf 1153014972222357512) (lf 7315693605) (lf 7315693605))) (node (node (lf 7379454317793767399558) (lf 3514795) (lf 8707718987882426777656) (lf 7379454317793767399558)) (node (lf 11879669903) (lf 79172890886160) (lf 11879669903) (lf 11879669903)) (node (lf 59928820162635) (lf 13422395464) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040943787) (lf 1153051256509267982) (lf 16040943787) (lf 16040943787))) (node (node (lf 1220629) (lf 878296495538143256) (lf 1220629) (lf 1220629)) (node (lf 8929061901273685835922) (lf 900803493995544600) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8855446076609906933904) (lf 900825484228100160) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 9445818464107210014928) (lf 134152230699056) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 86441664369572064459407374) (lf 1335372) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 9224227824150620029098) (lf 900806794946347038) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1728715) (lf 15839518828) (lf 1728715) (lf 1728715)) (node (lf 17248944320) (lf 6789194542823244169252) (lf 17248944320) (lf 17248944320)))) (node (node (node (lf 1351813) (lf 3211583) (lf 8560226092389193351210) (lf 1351813)) (node (lf 128105521160329) (lf 7084306408210998558736) (lf 128105521160329) (lf 128105521160329)) (node (lf 5302198343) (lf 8855274919476792344620) (lf 5302198343) (lf 5302198343)) (node (lf 7047274535) (lf 8707709954294892953608) (lf 7047274535) (lf 7047274535))) (node (node (lf 1417361) (lf 3285391) (lf 8707746011679214305340) (lf 1417361)) (node (lf 16040386703) (lf 711652309645639704) (lf 16040386703) (lf 16040386703)) (node (lf 100949364644900102929432590) (lf 13825409102) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1080994218402152620) (lf 8707908119275567382548) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 10268893319) (lf 878301993499017246) (lf 10268893319) (lf 10268893319)) (node (lf 135801968418983) (lf 7084306415907579953182) (lf 135801968418983) (lf 135801968418983)) (node (lf 679959) (lf 8855365006862502707272) (lf 679959) (lf 679959)) (node (lf 66528306045013) (lf 114361826410556) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10773096719422698307588) (lf 1597560) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 35738356244535) (lf 7084324435803647606824) (lf 35738356244535) (lf 35738356244535)) (node (lf 778319) (lf 1062965521677123622) (lf 778319) (lf 778319)) (node (lf 3293449) (lf 9002839860469435924516) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13355835527) (lf 3408201) (lf 1153022671488221232) (lf 13355835527)) (node (lf 15772000427) (lf 774698309201002512) (lf 15772000427) (lf 15772000427)) (node (lf 99135754527527676485877828) (lf 94566053740588) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66528037642313) (lf 90169483231246) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 13892706443) (lf 3187075) (lf 9003056047545201262654) (lf 13892706443)) (node (lf 62126769446929) (lf 7379472332187444281368) (lf 62126769446929) (lf 62126769446929)) (node (lf 53331750412361) (lf 8264979114614571089974) (lf 53331750412361) (lf 53331750412361)) (node (lf 1974385) (lf 96768163708966) (lf 1974385) (lf 1974385))) (node (node (lf 101715094462601) (lf 107213658685480) (lf 101715094462601) (lf 101715094462601)) (node (lf 66524816023593) (lf 774706005782396958) (lf 66524816023593) (lf 66524816023593)) (node (lf 9076798002143725928598) (lf 131949449314380) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16577880247) (lf 130855843250256) (lf 16577880247) (lf 16577880247))) (node (node (lf 10847144912192639614982) (lf 107215269232704) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12953575583) (lf 819747499211669544) (lf 12953575583) (lf 12953575583)) (node (lf 1153045214564942040) (lf 91268592222216) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3293461) (lf 1153051257985663012) (lf 3293461) (lf 3293461)))) (node (node (node (lf 110510650499207) (lf 3424597) (lf 1153035865627951152) (lf 110510650499207)) (node (lf 59927477723173) (lf 837748703984304144) (lf 59927477723173) (lf 59927477723173)) (node (lf 119311039013001) (lf 109963645616186) (lf 119311039013001) (lf 119311039013001)) (node (lf 132506789159081) (lf 8560027918612425900046) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 11879456911) (lf 878288798419763216) (lf 1153049061915164752) (lf 11879456911)) (node (lf 132504104607913) (lf 819738700165857304) (lf 132504104607913) (lf 132504104607913)) (node (lf 101553901283135817486237712) (lf 864793391090106426) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507192107217) (lf 107763548586026) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10671579283) (lf 94568939765804) (lf 10671579283) (lf 10671579283)) (node (lf 34638710399019) (lf 819742002056183838) (lf 34638710399019) (lf 34638710399019)) (node (lf 761931) (lf 14161182740) (lf 761931) (lf 761931)) (node (lf 16846250171) (lf 7674593222366639472676) (lf 16846250171) (lf 16846250171))) (node (node (lf 57727649128487) (lf 123158389325900) (lf 57727649128487) (lf 57727649128487)) (node (lf 106115691421873) (lf 1080956277062467624) (lf 106115691421873) (lf 106115691421873)) (node (lf 1990887) (lf 6493992579054663139336) (lf 1990887) (lf 1990887)) (node (lf 3227941) (lf 9002839861568947552294) (lf 3227941) (lf 3227941)))))))
set_option maxRecDepth 524288 in
private def p31646 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf9c898525780da378a92ac50d09a1494e3ba9210a4a301b40a9513d8b9244f2922c775248a44b2927c56b09f2173a89ec3d9227948be421884911e6227c3f7889d245e0662926d20b026622840cc87f9909a1fe2925c329105b236441652499132491e46c87e6a3cb0fd43bd8175108623cc8f2524582da48428edd1db0331487690e83f4a487239c472878ca483210c42488f3113e1fbc44e81990b06174291fc3c7240f481c90a51d7a3ae23c291ec5c907ca44f291dc5c923a70f948e95227a44e1fba3fbc7f7243a0fda91cc13923f148de79783f31e2548d644f889ca467046418b5231a28a0552050c13323f1027e04f8009014148be29c85d0a45b01b4230522b8ef20eac3c5522982d602a402a9200a44b1704912522791e622528f2c5c123c90f762e483dd02920692912c5d1112a23cc8f2c7ef11e24792901c5c1240503460a380d0a44716ec0c951e98ad2148c8f45221a2660fd490fc89d243b227c42451eba3d621f290dc7752266484490cc895242f23cc47852158b821d741e38792a427047c0c940cd819a02f401252118b821d741e88792a41f099c307520d87c6052489e520b8ade1742904c793240f23c4902c8f310860fd2901c5b323aa47bc472853711ce225c2e85201825a04ac01251ff888612328fed1570f1547ee47388e4a3f3170c1e08175033147de441889f11da1e2a8fac46523e721f48f8c8e710bd21fe46c887ea3df17043ba91d50f2647b647291eb91ce23d28f4c53302aa479e43e88e70fc947960cc85470f25478e09e8168a3c31e2c2e89157a2ae23928efc89f0fed477644e889f11b9476e1fa91d98fde475e4798842a3ab1dd43c551d3827a44f20e1c033038519561b0857502b1194e32a86530abd018e0db865500c5474646e87eb913e1faa8e7c81f0ff547363138682a33b18ac2348684919f189c35f4289837202b41444833835a0e1413a919c906317fc3a341c5835a0712403c32106e1179634c80ad119d076638786270c9a08943414001835a20c441988df117e201c40081d903ae179400081c490271a448e541c180a206b440981db0bca17ac0e091c92395204e0d688071012237c47087fb102607042f391cb814a095a8e4d18d0ff51cc60dd87310635471e0dd87330635215e4498856a38b22d43fd41c7835a071a8e1c62f0e8d47061418268a37f107429684308fff06b413680a504a6205446887ff038d46f60d681c0a3770f041df8b6085130a2413451b9907a0ec2467c28b04d1018e03181ee8f671ecc46748af91a222ba8dbc6930d7906160c38185004946d637e86bca36718b48c847a98c5a074a003c7a9000d1eae3d58006a36318cc35e47db8fb6234441e51af8dd219a245bc8d1116d46b61359190a3571074310852d086544860da9120903f237c40f47ed82b21ee63dc87eca353208c468881483a306d431681d0a34f18cc8d2c1b503a110ee210843aa347018c2af48cd90aa22fc46641cb836a00fc14a81ca9023204446f884ea34318dc0e6c1b50399467e0da803f03a122e63d988b8916b237c403480b916a1ad23d6c7ad101546763478254a3371aec8ccc6950d2e16aa0f6c60f004a07b430780250ec2052c1a551978e621d1a8cac1b5007e072a412c11506111ebe3d7882483a706d40e95191836a46428c9c1b50c6e464601f81d2977f0bb41788bbe8fbf1084023863908711ec63d887dea31f06d431681cca31b237c408518b901220864708820a313154c1a5518791a2214a8c2c22d230706d40e55181836a011c31c81cea2ff23443ff517d8c3e00bc0e348a78d4602dc13446c58f5a229c2f846c18d8217d4362517b85221af28bcc1b100a2076a8bbc7cb1a7f23cc3f74d378c8e1a025e0cd3722ee2f0427684d7154534de69b8bc11526136c5464d379a6e34ec26e8d3e9a6f13d42748d36a14f429c86383ed21b545de27d84ef09c635523dbc7b7222545d65398afb223301b46544bc195322a742708a8a973b013431f81da90c72f043318c4a8f6f445c37091188d131a245a08b9f0cc22e723dac8db11ba1ed43db88630fd6118c2a28156a2e7232443151718b8a15dc28885dc95872aec561865f15892d1e5b38b730cbe2dc2068c0d122d91a263448b490cbe2d1a344c6630cca2eda343c6890be61a1a8b7c1ff03e638128b6c177034545ae2e3914a88d311e4234855ea2d345a437986f1215145a682c86ed20b5459e34d86dca2cb0e948b1c77f0efa183a247c18100491226247854f091145860da863903a51a6e34e869b0b55457e24b85ab0d36134a8aec17902f600928adc57b02d5456644b867191ce21f2337c6710bca19ba8abc8e7112d455624984a6a2a7126426951519d9e08b478a4247836a06dc123514f87ca34222a0c5470a821e4a8a6c5c50a06452e22184d0a293110c2e285030999451e0ac91458fde23cc3f1439f8f2605b63fb889f11f505960b6855302c90e761cf85a90739450e31e86910da945060a1817f035544fe3148680a27b060c0d2513b812a122a89cc9bf1376183a89bc57506b61db289ac3c5225944ce2de85630b5e1742898c177034944be57d8c9b06a631e2896c139033144ae2de84fd0ade1752894c5b10b7a13cc893c56f0b99449605580af0b55448e30485f52243010c0e9511f82320c6a88ec1ad0385446e30e86251fb5) (ReplayFast.packedGroup 6 0x22fe0dc91c0917706bc8e548b38d2a45ea454c1fd22dd20960d98824914b08145ce489f835a45f20cdc5c30335075e0d781d68bab16f42ea430b83660c2a186c1b306190c260d9830883b706bc0ed41df835e077a12bc1b104ad094e0d8825284b306c412c42558362095212dc1b104b510be20e842e886310742184433883a10ca25dc5bf097514ce29185328a5f148c29745d38b7a174a3c9c5c10f25067e2e1819e832f170c0cb419d8b8606723cac5c10f291e462e087908f3317043cc44c18b7e130225fc5bf097d12e62df84b8897b16fc25e41bf835a06fa443c89f110d1f4e44f87d28f7b23443de488d91c222323d5c8e10f55214647088508fb323843ec47fd91c21ff2434c8c910d12076464881c8fa323243e8454991b21522451c8d911ad2226473888890cf239c433488b91e6222a41ac8f31069210642088c091272104459485990822162220c89308811f1e44987c68f7f224c3df47dd917e1f722f8c8df0be1001e46f80069123237c45d47c391be1f0a2f8c8a30be1223e45485f0911b22942f8458f9122163a445c88d0b1d2226447858e8a9322242a448879116152242ec8870a91110642e844090b7216c22053098ea64a5e3bd8175252d4c1e31f81dd835e07722e6c5bd0b994c163148746a60704e40ccc5c303314c062b785cf8b7a173a97fc177027a06923cbc5c10f2d44de3ab9136a26b170c89a52c58af64b128a5c505229548ce0dd9232a35700c48d548138362204a068c5c901a145b62e4916ca2a7171c8a94435884210d208ec52b0239073e0da81ce83df06dc0f745e18b8a17822efc5c50bbd17762e285dc8bb717142ed449b884a126a21bc421086d10e62108438899b171c26645e38b8a178a226c423089909a60dc8268899f171c26744cb8b8e132a268c5c709a1134e2e384d2863b06ec18e431f83760c7a18dc1bb06350c5e0dd8316863306ec18c511f8376447a0d4c5c90351068e2e481a2834b17240d2529387c64a4a2f2c1b90bc9229e0dc88a6a28317248a052fd817a02e497dc025240204ec0b352b789de4ada931c5bb0b8a498a97cc17725ef05241f381ab8b9206aa92cc5c924b144c62e49130a5eb11142af52f38b92034405c80fd004a050c8b652f189e21aa488252ef832e162c25d52ed8d523dc2975c015025d4ba609a91278ade16f40ac9249224d4b9e2b791330fdb1fb445052e581aa4b8e0c183e5034f17240d352e1a4721db296fc035012d4b7609a832aa5b702e401248b7906e1fc2429c8b710a54ad6476886b913e21aa905c84d11d947c621f915508c222768f888668fcf16f4905889d1132227c46c88dd0fce15d41b180710cca4ad22e8c5bd0ba14b66289809102ce156c24652d38ada4b4a96bc3590eae1db296ac3470f154a6e099929aa3a315d41b180710cca05648e8876ea5a723943c552d191aa1da2967c5c302660662966d24702b1475e8eb83f8a597210c1fb486191b22182964c7e711b2211c1fa52c78a6e482295ad2b502b14b1609e809102cd452e36d914aa50f170494352c381aa043a627c4d7189d4a1e3bd9286a5831dbc46988f191e6170447887929047234441152bfa3ba1dba95ec77b0b820f343ae8792a44b489429c8537073d4aee2b6877b079e489295cc7570edd4ade332806f085211928a5c5c901ca452a298c5230a614a162e19284a56b151c3b752b38cc2199462452b1887e118a957c86d0f954a76214845e8fdf0f243a9835f0b8604cc2ba929d0fdd49362e1924ca55b04cc0aa52ab8122144c087512d80d6056270ac5c307a244b2704c1651107059c0a08370909b227c44147d5909a1f523e7c151248e1f3a56fce511c1207e470a486d91e621b250ec06b00de2b7a0adca5700e228720a8c15b0a7205428e9c5c523a54aa690b88c2a54f491c42352a58cca15c4037843f09c6118a951c3c707e9231e46488c6a5433d441f78f48a53f210c1fc529d91e6210c46987e307f21dbc10b8158a5371de43a99296a3b7170c8ed48e58eda0d1e1a388e4a3b30f0409983f523b247e294cd1fb10894a5e1e7839f8b820e7a947c575251d4a5693e876ca413170490452938b9205240c181aaa523031407a52658b7a16cc3ba92648fdf1fbc47881990b1a1e4a43ec5b710f94a3e0aa91d10ed90d1e47388d4868b0d142ae834690fb1dd43a985230ace1cf443e439f873e0662946c5970b320e82945c5230e7a14ca906c5c924194a261d583f4a50f1d4c1e19208a50b06648ec83f8a507475c1fb52818122456a93fc5c50f36498a43ec53310fa220c473889f11aa23d447687690f221b843c3527d8ce2235293dc08700f6009293cc75323dd47862de856d0b66478241bc8e7106d49de29184290a5d49d601a80c2905723cc415527391aa1db2914c5bb02ee172409e8579226245b42ef8401080a48a40c95239a42e234a442c8f3110a1522902c3c5240a48e2938c58d242149be2e2850f0aee176a902c7ef07564812425c84d109549b642187e307ea05541d39212a43b22741d5921ca4d723e4439c8c910e549a60368158a48b170c1e89244a4cf16f43ab877b079a49963c992190ba1498e28a85e0a4c315c492fc65f0edd49762e29258a41f458c907525b87aa0ed420843dd82ee0f722e6c56b09ee1732294c5290b55483e1f083a107460c4490752598292)) (q (ReplayFast.packedGroup 6 0x50743a9942318e6508457a544da4fe45c4a26546d869e047c3a9942324e23212a35c73d198551a61e683d116c540d6136827b04f240d2834c27304ea41a2975c00925d5519e02194658c6e074aa31c00b003604ba597c56d165d5186022843aa8bf01b4893545d8b021742a2dd2190b9d516609c813515892cbe2b38575165d11f62da853288db11f4236855ea8af192c324855ea8ab1b741624d6d966615bc6b6545384e609e481354518eba5036a0685cea87f18cc14b81d2a84f1d4c3ab8a7aa83f04d40aa5271a4e20db408f803d025e045c89e836d06ce0d3ca138b6d19922bd463992530aea04d4a0f543b99920f4463954278ace47a42db943f287549c61a7836706da047c938836d02fa0f64a13527195f631e466a8cc716e604e42b4927102a9513e3a99422a89b331432f8ca2a89710a42985449a416475286bc6b30852435a6acc5b70b723562a23c77525c34b843c95445a46a173aa21c76d288347742e7543f8ea61d5c582543d8ea61d5c67a543b8e7a4e02a1cc3b505d2105a9dec4292779094e0528252a86f14242f054358b0616041cf54338b76177aa18c3d7285f09741d1542d84ba0e92131c2630c1d50ae57d8c8b18f233546638135257a15a4a0f54298816177aa13c1a50286509601e812ea847159c39e85b72701508609a92bd283f23dc9238154a83b33242b3873d0b6e4e04a0dc75718f550662148f58a82f15dc2ef54158bbe0ff42a981a4a82744dc91c92bca8231cf463c524b8eba492c47b540f812a0dac0a0915aa7ef4fdc242540d91e22252913d22727d1502e39e876ca28b4d048a2938ca81347ec3f8540780160262a00c65f280150162b29328a61f0ba4987540381620092a00c2cd0df120fe35484aa87a7223441f83d2a3631a648d853ff8a121b6c39353fd8b2a176a896c36322594fee70a8894a7f3016496f53f7807610ea9fac4250b554fce3ba873d227d4fc633588af10794fbe97793eda3ba44ca9f5d3df1859104e1eb8412a7d316bc2e753e78a9e132a9f2d22722654f8e21490baa7c30f2c0ba88951a7e4c0a9efc175079e1dec91253dd8c6646429edc7530ed919f61248085011a009233bc6770cfa183a9ecc06b06c6449a9ebc88f10ae10ba9b2c86723f64d929eac06b279e0d8c46e87eb02b14f4e3ba87530f0e1da43708790a7a30ba45de52e7a2662264451876d0a8e4b9a9e7c3630cc21dc29c2c0c7270a12f29e6c58b09554f2e13383a2a793031c0cb537f82ea4dfa9e3c6a9183d49060359240a0ef21644024ebba0ee14b475d53c5889a157a9b0c13926c14f0e4718786a783031c99e53bf8a5e21a425753bd8b6a4554434852ea77721ac47d527da4fa1da29dcc77911154ede44388dca76b04e4929875d0a9223da9d9c8dd276348d42e853af8e5e1d1a9d6c14102d54eae22184caa753020409f8166a74f162425553a591da48d42e953a3812205929d0c041086d4e7e063819aa73b10fc95153258b5e158c275842926494cae9958532a73706ac9ccc0db01c200929cbc7671e69202e2f8880a91931b6c4645395811e05929c9c75d26394e4631c843aa71f21cc44d538d87964e2e0ba9302a71304fc97d53878d9a12fc25e8545270b162c0cb538380824d3a8fac4290b6a47d42985381a52a14ca9bfc3cf259d4df6399911ea6f7482c3c3537990ce12ba9bbc6db09954dd625c926b0f214dce923917a8f731ee447753718152030a9a2c50526894dbe287936d8b7615dc2ee536b82920f9c0d25369887e031c8bd936790c2118a9b2c6a926c712ac2c4878683cf079c3b08656a6c305d498a535f80aa02629abc7750ea64d5a9aec8730fe94d6e3ba8790a6b3151c3b653578d9a1e429aac58b094d4d4e2c48790a6a316343c9534fa24a030a938c7e31c2b34fc90b92711c294d363ba934b8ea61e4289fd211247244da418c629106244fa232c46523e747cc297517b8fe621c48bd533787a24cdc9085349806a030c0098098a68f1dec34dc7530f25132634d84c909354ae61ad92b8a68b110c266534388524cba9a0c13506b6056299fc75324c94cf621f84baa67719a499cc88d1159470601d84368297052c8e0533791f6477c0ce533581b2133a999c0d9021d4cc63ba8786a65f16bc39e913322b34564297532da4321742995c671112e1742994c4290a624c9e252886990d22202992c5310ce2225c2e7489d88be2274252532382860092990c3bd263f1d4c98ec7750f254c6e35486f6a63315bc2ea52738aa645b23a6d27d0a5d1d263a685f70e9147a62b4873d0b6e14cc8f486710a8e49ca98bc5bb0bb94c563bd83cb073d114e3ab85690a461cf42db913711a62354442867108a614ba989c58b09754c462d7873d0b9e456429952e9a5d21da2987c1e104914c3600387d6a6171a7c13452ef8e7a44da969c159248e4b4a974c54308bd4b6632f8770a5a722642ea52bb9a7e4ade44a85d4a547124c25c529b8b121e32933c0d5252549560f08344a49f1b3425c524186ae4ba2917c14b2397016c2af51c1828a00928bec4db0d52129425c886d10c945ee2df92eea2df16cc96951618b7a49028afc5bd245d1ed62b987b4973b15ec96c48f382ea4a6a473c175257523862b292b691bf0d5495148d98ada499a46bc5c722bd234601f91609193171c92a48c18b7a493a0e1c6250385) (ReplayFast.packedGroup 6 0x3feaa64c8c711354ace1818416a02f2f4c32f8bc89c1b383410581ff042e37ea706d017042207e47065017a02e37fa810d02120663f1c1369066a043408413782791f2940867d482732041218e5de92b310c6318aa63c03701393c8e7638ee103f23c8aa62c2731e910c7e08c831ea16703fc08584cc9fb3432c82282731fb12846508865f13e13f06a6290b31f9e09f47e050b384f209ec85954c59f4641c413f9060a98707e40ff8fa2a9831f5445054bf85c60a62913d38d0ac6489aa5ecc79178652ee3308c76a9730d647d954b7809e0dd2a5acc8b07962dca7cccf991fba09c47d7503ba07641d413682711fa212548725441a8821dbaa59c08901020092827c2e9083140a613a8eb2a02f08147bc4fb38ada198495f85d09f3b08bc8c14f8b9f163e74827826d1f653e7613882751f393e2e814901704f63e2aa53c633039901160228024a93b15b42e854798aa60f7c898545f8b62173aa1fc5f90c161d1aa0dc753283545be3bc916ea87316c427885cea86b03ac73c53fb89e631ba9f6c56f09f201b42ea924926814ce699c866aa78f4df457e53bb8b6617429bec1390eae15b41e89435261b4fec2e8417380524b3c0ce858702e605c40258549024e107c98653658d564f1a991c5b1196916163fa88730fe6170c063843f0a92161425d52e78aea055296cc589097149c60d485a70ab6134a92fc4930d9a12ac9dd8790a28b321c4798cce9357097413280c2934f165c2cc83a2930f1264012498389a2133c2ad85a70355223e1d1937d0739123ea4d81a9034e051c24740cf819e034c0124495807e50fa027d145009e4fb46668cc306ce31d424a8cce8cb71de43c5452589ea20fa24ac5b70e7a1d5c4d989b10eea44dc89f88d311aa2dbc90b91fb02ee1e4c3c383bd034e4c8c65880cd8d663092027d3ed06ce15bc0278c7919aa1d74066926506ce31e41de83cd2872322a066c04f069e4fb4663836718f204d466a921b16e605dc2d789bb137e45141b684050f3a44c4a4d80cd034e051c65a8a73015213cc0129127006a01048ba867f27c91156355844185b23c6a066c17701a2526c06681a6822713e4a2f404f809e16bc22a93ed0ade0d9c1a7873d294e44cc99792e7112e2264213806711464b643b88c6d0cb2122426a936518dd013e9f6856f0b6617449f6836718e604d43ab89ab134e11542b7834f112a225c44c88a3248e497c89b92b90e6a1cec32d815902aa32bc01488670b6616f435484f1009e1294218884f10aa17c43ee8777024e14940898888809f16142498495110a223c027844088ab4fb42b78367130631cc4c38899114644dc22a92b8930f16cc9f687b18ade174222ac98308aa32bc6628ca30cb24fb41a7836718e604d42b785b30ba22264923815900ce225c4338895242e1ec45b6925319911ec62d989a9135a0d9c63987b114da13cc4c3842727ca44f4a3c8c84930f12bc8aa87850d6632e4611850507723cfa3d8c17724e20d9ca1080bd01720344012843b293a050c08e85f7063111564c1873b0e6a16cc9f6836718e604d43ab89ab134e15bc1a7865d195e13ac2e78895112e2264433924709d616cc2b785bd224e0554014845508b622142c28525094a1a9c44787b1024d260e9f6856f06ce0d3c0f885af2266225c44c867123f6228c39e92ef0eda14bc29987711306261c2a387510eaa048ca59845708b6449aa59c6170cd622ac45685f110a21ddc21786a70f0d52c606b92f3821e02f497954af8cd6224c40253eda28a0db41b3834f15f62bdc57a8ae9165e1d5c39e93ed0ed952b63bd940ca9573c3478883831de952a60c181a6a7cb154c2ad848aa6074f9498147c590a21f127c8c27b1f21529e9f69136a94b2da426c8b6aa947186488e91c503b550860499420a9431d7493248b7916e0e1a995c5af26554b6e05e92daa93f41dc217532387be038406d913101824c8aa4ec1432279526e0a19130a93305dc0c9549780ee52563df88b0a927131428e549189b2523e24984bca91b09741ce548b828e4c8a927c4ed092610fc927548981aa069aa43c6c1222d52162b38571163d520e1eb8416a9030f7c06a81a8a76f4edc3b74aa78b8216fc553547f806a4d7a94ac73d252951ce669865f195550c61d99430a82b1aa43bc878ca7e715dc28785e2a62b03940d35145a4e20db41a7941528e64c543ab91450ace4fcca3f88d3281551fe69f9217257a4e345ba547d88523d6aa3dc73d1eed51362149295a52a14ba9f9d4150b7651c45b18aeb27e632328a2d473262a49c42dd947106da451464285bb15ea51342ba92b911a6485ca3cd2bd199151660bc849b0b554516938941516da4c54a3992710b7651c41b691450816064c0b7945915ea51de4798cc8a8b3491468951458b76505c65185bb0bbe158498a947324e251c41b68a6d190a2bd40369144a62b49c42dd947106da51cc645941516e605d4a2c8cd50eba4c52a3ac179032551ce1b38c7924e251cca0ac5bb02ee064c2059414a8e749c41b6836716c22ba42dd947118d223cc63d547182fa0ed40c953bf8b6a10a49df546f8e923dda918c13924624c0aa36c5b70e7a47de8fb8532a8571d5ca11541d8d661e32938d271023e0db41b3834f283a50aaa10c67f0a261222a0ec11f06da0d9c1a7941d0ea6508ca3694210aea2bd2a10c34f023e))) (q (q (ReplayFast.packedGroup 6 0xf0c5b1555d812255742455593891a121c315843aab230154ac7c035013556362bd816702d202541b84aa189ea13c426d8aa0ab17177c2ee850f0f3d562629185b5111147ce2b885b908521cf43b8d1f308bd1dae3b585370ee1561e276865f23e9561636d93aaab071d4cac0c6cd0f2e55fe935948e8e9b16d42b3865f08521d343b853b982ea4ee2abec141011e0dac0b5537b8ace4dea49fc0df22a524f649e893f004955ee09f808302cd55ce1e183ab2ae555e63a983c923dd55de2dc856d0b9e225caadd1fb10ce1cf4aad55758db645aa9bac7530ef61b349ba55738ea616d439e91eeaae315dc28185dcaadf1aa43598b5aaadb16e42149294aad706a40d385530b32177253dd31f14f552e628585dd0a9e154c26685a70345512e2da944a822f051c08b8024a37b082c8de54158eae52e29e7c5b9282944b62ba912ca68715ac9a153418aea4f3a059c59501654cde09c9336a3eb15948fa41eb836e07aa5c0c3c7170138861078e20a0d309b48344d6d965e35b2997c563265d4ae62ba92b890b715d49a0441f883e216aa9cc5bb2a7152163ba9214a7f3088c9fc4f9d80723e720e1c575290906b60d681c2aad3170443e513d827a44f2ab3c5bb22e155963bd83c30d3555361b4814129b548963ba83c9244920e61c38839106e477c47a954c930f1344267844b130d132669f85c30ef247e40ba853f111502ce05984c891cb1d4c47291d4a2fb124c2dc917caac7124ca6e54cf8ef6533aab0c3ab282948de91b83ed07de3c3aa44c1772911557e0bb94dea9cb0bbc4b551f785fa25aa3a5c0bf0e964e5417e91f722730ed44b5c3d708211d2e2fc86070c161804aae91390bf2182c3a58faf12d60c0c30385f90d8625544db95590cc244327d7c73d135925ae4aa85f90022074c30386c329ca3ebc4b589a10d664432aaec6010bf21a147088682a3ef557408f86070c1618042fc8991135a0eb43bc85b722721cf42b391f6a88b5114476546d8ac651b2aaec0bf12d5556e2dc9362aab3556435486b312f9556650086ab12e5555e47a9555a3f61e1a92fc4db24bd554e21284230a1603642664f858842108c30085f90aee1444242848701261a0a728c73d22252b7e7288adf040a08447c255518f0216aa9bdc73d26f543f687d90790dca43f2aa0c5f90c16181c3009138a0231d4ca564e519ca240440fb8fd6942328445074e118a26550a454ce0d2a8222a47c082091c21122e21084230af6122aaa7d3e522b555360ba954b879e55263c995478a8e0662893c06b224d0e661cc85aaa77f13bc9df5545a0b640b413d9018a0b709b413a905aa73f0f6c20b513b8af61084211867f227527e61e7939e93df27e426c84eb13dd27e64fc84df13d9550e2108423012215ec24353e389ae4f8aa69c57b29a555067068e271f5207dc7f7553f8462463a913c4fd244d54f64ef842913c927de50289f70852283245fc0ad117d54ee1b092e6aa73142c2f0537b8b6e4dec299531b89ea4c6aa9bc6c70cb21c823c7c2d92a6d1e263c485810f1d54de35586f6aa6b16eca7453118ada4c42a99d21925794aee2b692baaa6316042c6924caa5f0f441e78c2caa5b0f5c2f2552b8012004c0614bd997e62cfc1e88bd8aa530104318843a8daf1b6436b860eaa4f07841a4552597e21cf45f755238b8e171428e48a5835e2292a90d1c50389473e8e7830ca7f3041c9fc551f9b0a36441368d8caa3b36146cf827b1b2109563488254aa3705d496741cf8c5a08dc01c81ceaa2708aca89551987920f0c5c2551780ee1efc40146bf8bfa1afa2cec70f0609166e2ce859b285d545632881eeaa071c2c8e64dc3a35220920f5c60103d600926ddc64d03dd36be02c805505892dfe2e48b7f1b5e2e046dcd503173136be5bf85c916f233a466bc3cf19ad36b6409881522fe227a6d4cda91b8636b40fa8db89b5336bc6d482071b7536be0fd81f31b5d544e326951180b207baa87c68f04ad37262d788e68d6b1a2c35a4dbd896a450a01bc037013536ce6e48db31b52082c6de4db383fe07cc6d94dc99b5a37240fc8db8aa1b012c03b53618eba4d8228bc44f0a2d542e8e294faaa1316cc9ef4b7f8b922dfc5bbc3c9078e0f0c5bb4b7f8b92542467183c116fd54262e483bf078a2e32a16c59d0b361724a1683e8aa0f16bc9ef4b8187a20f345c05505809a53daa81c3cb1a015406052825683bb01340ee54af8b8e1724a5754e78202524aa57c0a9295d028e05194e6a95f03f4a7351bd8c321ba431e94af237953fe37494fd8c7a19aaa7dc05129ed53e602881daa9ef190c0ed54f58dbe5352a79c0a901cd53c62e985d50afe14d425d53e98ac64fa2a77c1db29db19aca75c893101d539e02a80e69ba3539c6e88dc3041636baa74c5790bbd539ea738dc9041e36b2a73c207042a36caa72cfbf215a082c82e4faf842a083c7d74e218416084471054e380564472a70c07710b21f02a6fc3df29114aee06384e72576066aa6ec43f09be12ea4fdc9fd13f60092a6dc57902d153660729292a9af0bbc20854d58d261aeaa69c091173a059c33c855b0876121a9dfc565277d53462b585d4a99f139436694cf0f2214dc2a185cf271e12e2a67c8f911f621cc91a84b90a6a173aa66c03b0c5611ec21c54cba9963eec7c082011c09532ea6581f5041a3842a65ce3303ee) (ReplayFast.packedGroup 6 0x1f443c886c7160102168a28ccf28d61d4c0998575010a1db446e87eb14de44b4046836717a10236a3587491e6d02161ea834f06c626cc4d88bd105fe19fc0f08677068a02140468311061e099401280a9058110ae071802481a7034c2158ab527de2db2215c0d3085615b42d885d1112a485c9298afc885715b4aea88990b624c3445192ef1991107e291847d0a5e221408a842d00a6191409287d9083d034e21595eb01a62d9c9a18b6c8caf0a64061442babd6034c2158af526862bba215d5eb01a610ac58295d5112a34fc2d8865726fe58246518c850fce57445e74b05abd610ac0698b04a52313ac2798a66960b575445087d5112a485c69f85b10cae1d4cb0487750f22328c53686c709d61f9c0368bcf05e20784580937f19092c061ea92910591195e66493431955111666c806d14ed10ae580934318e5034e0698ab501a610ac1818b6d16ea1cf43ba8445074e4782222c7532bf602fc5a6442b889e10ac3bc8b6d16ea1cf48f083ad2c0110ae5b68a3116ea1cf4894932f08564fc2069c445160a034c32b4d658b623592b07c1752c1d584e5758af515fa05d43bc960f879e1f6e25088f5263d195e57e87db15e9034eaea8899248e228c44a8d3f0266113c2b680d311164dfc32b960d8e7a3212445cc8d11163322069c51306060ed4a3883d524b64a341a780bd017206ec187833102b2019c069843b091219643b7876b0e7a1d4c66440d38bf2034c0124d6595fa4f7c5754657abaa225c8fd88951a7e16c46b24445888a195aabac5052ae957b624e884d0a5d195e57e960915e91116582844f088a0ed41dc95d5112e47ec2d895ed0e7a308cafe8c84888b2c14aea88951a7e113c22295ed0e7a32149bf8656abdb575444b91fb112a34fc2d886571acb4dfcb064657abaa226492388951a7e35944458c8c888b575444c9247112a485c099817d2c1e57b47d7873d14da26a4664912d0ea61dd45e787910cfe1b1c90781e10ec2111432b55ed86f6575444b91fb089e16c4af6960d8eea58349f855ed94ea1d24af6560f87aa575444c9247112a485c099844f0bee17e4b07873d14da332489687530eea2f3c3c882ff06ce1b1c0f0834505860c3c132560f8c220dec3a495d527e229d4af6cf7707aa575444c9247026644b4af6871d08220d9c5eb53f1912e47ec2b685b10eea1e1c35993f0960b113c580d60f160a2c02b07c5b10ada1744b07888b18e5583eb0796118e7a31cab07c89723f615b42d88c7b0eea1e1c35986af27e158363578786a88b13aca2295fd8ef257f2b05c6b70c1d46262a89188ac1316c42b685d1112e47ec99887db26865802b03d31f0eea47b4afe5605879e4d1ab01c3db082157f61d6941c9acb2aa459a8d130266546c0ba912d077a065c60780c5018e0bc40f095fd1ac958062d8856d0ba2225c8fd8895242e16f439e932f263e1dd48ea842b09420e049f855ff8e7a575a9f8c8991146225c8fd8895242e1d4c3ba91d50eda1da43c883b106c618f49f855fd8db60b22afdc56d0b621cf499888e311d2485c451931f0eda0ef41a78410a6631cf43599330960b2c143edc73d0fb557e63599576abef1acc25555858a0a5612afac77b2be713cca064cf78ea633da08bc1772262069c054811693a70f7463b49d193a2274c01255f1a81e220a3edc7750ada16c42de85d1265e222c8f08897085a19c48fd84a125161e1c0b886b307621f6c09255ef8eea5032af6c4f31ec157ae3ce87492bb63ddaaf4c03508220d2c083822300b2026a250d1fb0ce216e42b3873d0a5e1284ac4515989d610a48ac85ceabcf133c26984430a41579647183cf2bc7485c98f55e18d66445aaefc6b30f11577636087492bb6309c3598f6e911716e42b685d10a464cbc39e889723f622542e185b902ea1de444584a189421e1aaedc73d19895766099912cabaf47ec43385b90d664d8aacec0910af655ec97e530f8af60244abd959d02cd2a4e2758a928cfb0f6ca6b467786ce4c3a223c4472b25099e2ba81590ede019c32c824884cb06e417481e104ce099433b867cabab16c43d855d395f20d6c63b55d186ce0bf492d55cfa55a49243d8474d8e7a1d32ae6c36115dd572e0999296a377197c3308a4096ef2ddc8dd8b8ca3b30eac8ec51ff8aee140c8ff55c98926031c0cb935d0975571e1d593cf25320feaadecd3f242e56f2ae2c65501d60672918c3c923b616349045211826a055491887e30b1a485c90855c382ea0f049424ebda2063af429690eaab831e349d3c581274d23c63a983c907f24a14421858d11e156fe3548788ab7b0f24addc69b0b1a4b3aadcc3c323ae5592adbc57506c21dbaadac769068f0d1c3c35375892610fc9ba55b3837202b401255b18a121b6c2ee854f09a15096a128192a0473eac8349022ab5f1d5c3a98ce8ab5b1cf464a55ab875a4f3aad4c17d076e50baa2ac60303721824a2a55a784d217d40e955978846149c2af5459803614aca2c5389a39a189c35f50478aa64e22069c0d303d2565a812c54b0aae059a7cccf99204a09ec1369046a04b422413a9024ab4b17d42fe8684ab4704ec08e55a18a96155c0b4559f83d607baacdc5fb0c065184acd48838af6024444193a2ab3b55742bd8091017a4bf42fd86030876566e34193e4ab331c2c24a824aa6670bcc2869332ab2f111c03255958792)) (q (ReplayFast.packedGroup 6 0x23b44268cc92517159c94553298d5216e42c487791a26342427693289673013c59c561d8c4e055ca8144c3898616aab0cc3bd080e4ee48448bd705ba29d2b0bc1890b55583ea1880c2a9cb18c434b86baa8db2bf41ad8c7aa86b1e1c3bc8c8c96730ba420848639a8a01fc35488630dbe51b47bb4b31817e1b02431cd4500fe1b7c3ce426587721b047b741578bfa1aea03fcb392bb61d247bb815704ca518c1f5819500fe1d2459c88630b761014b0b817d284a00f408c948d0185055e1f5819500fe559c1328b39009e0d3c08f80bf19a62cc43ba8156a3a337e4a1a8f2096730fac0ca807f0f364dbc132804f0e923ddc39e8cc915ea328c5e7875302664742132c3eb032a01fc13283b90d4e1d2459c95db1e6d2ce659c83eb032a01fc13283b90d4e16ec1dc817d284a574c08c8cf096730fac0ca807f04ca0ee435393f10b86334c644960f19891a9e3cd82fb0835099613295db007a1a9c0974b3196721dd459846a7823e0994a72803d02321a9aa72c3b50fb7576c3ed42658e920fac0ca807f0b761e6c9b7927f286e178426a8d65076a09926b7c6b318c933c61ea925b05060e7261ac2e32c051a9e3ed817d19e220f41ce83a507aa1dcc67b8b310d4e30d2678d4e50fb716e42e193f119e21acc6328c3f02ea1f6a678d3f126f635bc68783cf277130d667895ab18692cc65988ae52b571acc9bd4157826615d42dc8cd30ea61db445788dd0d661fac6248bbd00e2055aa3bc5bb0b8a062489285ab0186142c24d4f29818e12ea6a2cf290e925864ad5804f069e16eca388d45017e51dcb09c5c32c3951de35485b90b86584c2ba94770ea61dd44575477826615d45eb93d514e935166a286c10b761aa4a3885c32c263dbc39e9476abcb198480b55abab561aa4af2561fa78e073c7b255e58b76064c0b794711a8a170caf2961d8e7a584ca3bd477190957962dc85c31ede4d0c20883bd27725794b0953b98eea4ee2af2c1330b863234664877909421fc40cc55ab8b7651c46a283b90d82586c39e8cc918463214af295aaac371aa47b75429966a10a45914863809e16ec1dc94290816576c3608577222e1a1c359886322255866b0c8f288fb70f3c3ed56198b7651c4b0c47db98ca1f6c62e56199a8a585e57c8c8911e6334ab0ad3c71e6958263308f6497c31d5c3a98be099ef1d5c67b56078ef21dd45f356019faa08347275487a1523ef41088e34a78f3acc0a78df2a51f081c8404b05960a2bda924d24915ed3ca61f581950b1e1aa46a2928f0e9251ac7bb946b0e923dbc2058405081e51ac3a4804f0d820a2c14b8f292787269ca384f2986ea3d1c7a7842d27860cbc7944381a8d6460c867908907023f72947c3eb032a163c3548d45251e58049e383b928d6521ab00c6a928db51b47b855fb85b24222ae8c0352aaf0a0c41e546da5ce470a9f8c7790eea346a9e1c37d190d222e3bc888b27854f1e20d93431ee14ee6aab931ea6870a4c36053358a9a16aa997c1e105814b9e2fb86050d754ab61718410a51f35143ce524986b631d26b2c2f1083535161f581950dbe01fc9b7879b0b76178426a9471286e49fc3a482659eee1cf465c8af5190a29b4651813302ea0992445c5c32771127e2b385711a890e0613c8c2480ff57ac03f858f16de0e0455a8757023e0d6c445438187022dd424f811f16c20c0c3a9925b069e222ea118b6c87030e045ba449f823e28c4279931116d90e063ba856d0b6216f408f8b6316da4a2ca36849f10f60e04af1458f80fe163c6b2888aa4231364a2f4d65823e4f1c09c95d506b64924973488b80fe163c57b811f06b615d4667883b87a24842353c35b02724a3a2c7c07f2bd61a9c41d858f15d1127e2b685b1093d163eaf5807f0d4e20ec2c7811f15fa1d4c445834f28462bd2457c3470ed9222e99795ea907b02b4061458f9076359224fc52326224a2c9bd849f10fe163a41dc83b0ada047caea88970ce216c49458c7305e215b408f95d51132491c9a192ac9077575444b86710ada16c408f928b0266222c9848c848d4f2bdcaf5933500fd0ec63ba87530b7204cc2ba85c30a461cf4945942326f621ec338887f06c61abc35986a7242e221446a88e90f2219043b491d5076220f441d88af112219ac21f86d4a66b45146678c7505e24cd49a1c34f24b54cd63a9922f823e48ba997c2f124b548bea118cc28c6f18dc8d2513f82ea1de43ed4e0da3d64a2a582c36317a1034e3f592ac80ff034c5b7807f01a62bdc667877528d644fa580d037204e09e47cd47d98fe6491c89647b98896134a03fc0d300fe2dba2c8c25d058d01fe069807f15ed0216181841080ff034caf58c75010a02fc03f857d876a19da199c50d0db64cd203fc0bf060601fc33b8303017202f405f83d528e2574492d84170b22164c94691830afa06ec187832f06660cc4acb855f004a017c917810f0e2e22a45e8407f817e01fc33bc5b9190e333c61283cf2c0d01fe05c80bd017e15d41ea94712ba2496c946946b03760c3c19791830b7226cc6678c2517a200943a987750d6601fc70695b4885b3bc476c8f1f03e62f42132c43f2b9102160429144811b1ee40ac4085810a333c046875304c90c4612e82c284cb15d4652956d198502362ba836314de32945e8806d05fe078427787750ea616e4a358cc3085214bc43d8881242e) (q (ReplayFast.packedGroup 6 0x2f120e0c57902d204fc0b280890b761774084958e812b0f3c86b4089821a16ec2bc85dd2a6a1e6c2e2808913ee074c0ae8095011e020428d8d45038202ec17a842d24010706174811f012a1f6c360815d1a8a0204047812d03e210b4900849922ba037c41e8c0f045608dc66e85ab26ca374c6e58dbf1b6a37046be82790381303e3ed85c3181d3516300860b0ec6565a607c6c126ca303c7b241d393ee0434044812d023e16ec2bc85dd09aa54d43cd85c5032a05ac2ab813f03a645c4ab88d4501760bd4073912325f606248785123836e5152878c60b0c0e1094aa84d458fb634de46b9365269e1dcc9bd4cf1a8c202ec68b934e83a715e40b5813f025a54d43cd85bb0bba17140e982bd1a6e091c900851b017633c269bc5fb0c061a02678c55b0aae4d3c0618d17015234dc8a942bd8bf21804340424782d604fc3a592fc83a715e40b5813f0ab604b4a9a879b0b76177412381d301760bd497d8411049210943a5851b05760af426941d38af205ac2ab812d0b761774174824b03a6448c68b94768933109424c920099bb16849c049f7831a022246bccc9197229b466e8cf081131d2408695350f3616ec2bc85dd0b8a05a40b295a1272a4ea4098855b0112025421b851b11ae488c0b785a9269e0bd4208842d077a45742fc86011f5e1a047ac8f371ed227dc3b28775073d235e3cd85bb0b8a0ee42068401095e0cfc21b85c303164d3c0618d170152235c3c085ff0d0235149b28c0f1d7d35163a493651e6a0d2c2da8f9928e61d9c6a293b89f333da429690f09a8b197ca3983cf18fd0d2e6648cdd1a8a328a19fc5bb0b8a20f49a78d1703a61d2461395db1f310436a9a879b0b7615e42ee85c506d20504aa6816b0e9204b41a583b502fa0f5492d810d2686555c1ce83a30b424a34a2b957108de157c3b0833f22ce555c17193710595515e086803700260b8c061528d87aa0ed41b4925b2aae0e740dd817d07460504a0782f5045e08f49d095e9018618ec3b0801f22c50d2eaa6812d0256047c1b481410af205ac2dd85dd2a6a1e6c2e1928d28ae101c086834b00b2026c24082e30d82580e3ed922f26ca5822a2bd54d031a50f61b49602a7871cf46644e0d998a334c2dc8e0c8cef29c46628bd30cee329a946c5792a6a55340c6812b02820da40b5928d2c054e06a2b8d170d014a362038223069548be5e7887d17ad47d632f866117ee21f45fd4c0f8cbe51cc43e8ca28cef01bc277866523e915f62fd86030d0510b62fd8603036e06d434082428703159c9c040cd8e9258843ce807f0cee0da41a7943d245e303c33b840528e2165cad48677080a01fc2be8c0f278651c49468369287a51ac3a4840f06da0d3c066883d0012003401f831b0bfe07bc21640cd8b7202f46678775019a51ac1c088af0e22534c24f4c0f80fe19dca35874906d2034c60755d1a4724b5a250c5c302ea1de425046778cee1e7289fc3cb21c519de2be807f0cee0f5c042841105f644fc08f8ccf198630943ba95aaa27f10440b295d1278519de2e18677077a333c661913f190d383698f85671c1919de2be841105f619dab11c7492c4351ac7bb434b86960d143af831c8afb0ee42be4a2995a601bc5145613809e0bd420d56078cbe50d2023c0472721579608f9470807710dc21a87df007618ac12554e580d637e2a63c06d1bf150d63a9877b079e4b02994c5f50bfa1a0a8fbc6ad0df1393e3b688d31a7e485c9a892ce9a8b197c86e4d178bea17dc3c04cf582320c72678c0c72b05337e1779138981f10147a748638d3209a2257c3b90d8112a6254857f095d034e06983cf079633d2069cd1707a2337a03fcd4510c6034c678804f1c9e584c1da817d007a1cf403f86a9181e4bac57a8bcf14da025c0358df2981f013c01e86df0d824b9c1458c0f0efe1aec31392eb15ea2f3c53680970cc201ac6f84cf1a3ee393c2dd9613076a05f401e873d00fe1aa4a318af5284a030c08c8f3519e20d6cb0851f7ac260ed403f86df268625aa727d6130e7a01fc35486df2ace02fc3608e4f076a013c8fb4e4f8dbe1a1c9758af5179e328c20994c700e2393a66ec3cf07a233728a2c753263e23dc45192610ede19845fb4b1185de2c163ce841a9553539431885ab0efe1aea209c6df2bc9034e57b85751a8a01fc36f811f0f3a333c3a9914508262f4458286610ede034c46e4413876a013c174841290c7351403f86a90b72218ca1a87492c0e2c447b783b502fa0d3c36f811f0d824b9c14580bf181e1dcc9bd8787155223a43a988a3115e1dac2ba866115a5303e1d183a507aa447a554cc0f166a2aa42ba813327a92c462dc811f00fe1aa4b03834f2c4a1d24a1a86df16225884ab386c103861a1c9949623221958962e187530eea21f49dc83cf115e15d45865621ac0e1d24a1a807f0d52047c05f8b11869e3ddc2078f1f2c424dec8f487791621588660782dd1551581e3a4807f0d523dbc2dc807f0dbe1aa43a4818d286a047c36092e72c0e05f49a1828b0822496c1de93b92c41581e36f86c10d5216e495683bd27723cdcb12937b0ef2581c1b18b10ac4b303c1b18b34ac474dec3308c0ea86b01fc35487491ede16e403f86df0d52013c0c686c125ce0bd420883bd277250d40be925b0516588608f911f074a1dcc9bd8cc8a86b16e435483bd2772047c35485b9286a) (ReplayFast.packedGroup 6 0x47ac2974dc189ba12ea6dfc4ef09264f026dac03b15d936c639e8a6c9afb4d9479a487d8aee110c28184868077023401d41d38e7a291a059c4ef01f500ee01d887d0166074c1db86df0d821e7c97640b390fa00ec05981d299e30ebcaef41d386c205f409985750b76074c9e183c92b7a49b20e9c3610b7627dc0c9811f23d23322059c03b06c221f409983a7076e34dc0e980b306e61d249e18f3683a704cc1b08d37278632ac277806d0caa1f94aeb8c2a816704cc01d8361074e34dc43e83b70e92074c1de93c314ea57740be85bb0b8a14541798f371b4217741bc85510aa607841a68393072216ac16080b30585074e0e98c2a8afb219c8fd936287630d6c635403b80760ec4ab385bb0af92556ac98041090d15f636f857702661e7c2ed8a6509aa140c6498c9d018e33c21d8c5750076323c64e85b90d5215f201dc03b10fa05f41bd8c9d0b76064c64a811f076100ee046887d076e306c01d86ad0aea323c64e85b90afb1dd432f87532b5a56d201dc03b011b15dc2dd958a807721f41db8c1b074e00ec046834f06c60d6c5e38a651932323c64e8c6b0b721acc3ba84ef00da1e3447683e105da07843e9834501ea0e442be408d90fa0e9c1db8c1b007604cc2ba8a65193a323c2dc86b30eea01b4046878c80771d24ad68955069e0d8c5e38c951932323c180803a92ab56b42ba8c9d0ea61db446a867112a934de3a9923099e31b34a47887510e61fe447c81970b1a4d2a66ec503088615dc9fb91fe997b08ec1bc4c0f8696211c1fc49f786c215d43a983c91c9d274606c95b0935f02ec0a5487d90fa0d848ec898b02aa32324d5d17701ed14ee2e18493018e1374ae481970a7622243f849558b72239469992771a4500ee01d941891af09b47e6487d826631f49848c9c8fb714543cf474d8eea1de468045a98eae0d543b6457d818a0b02245c5b92bf90d2e1b088a3248e20b495c91372a761954194832b0e5a0454186918b114908ae39e878a83a716e41d786b307ea476c0e0c8450b1a490a0b9caf7006e325c4d78ccf02ab0d8409985750b861d4c1e487750f26057447b88fb11a61f8c8ef876d0caa055439e817282bb34fc90b95ba821b078417582c0819b141c8b5408b90ae10c2044c873110101fe01b8c9715ee321c1b091d8806f01fc06695350f3616ec0868037069e0db42058405011205f4a38888f023e04b404591711355022e3a485c30d0e05748fa808b02f71cf47b4408b9992328c639857107a24512044d535006e0db41a7810d0b7615e42ee84d50f36170c044811f011645c4ab8815d11ae1aa4a11937b10fa1d5c3bc8ce282bb33dca118cc48117170c04591f503821d3443e8caa811354d401b87490816103c1b6810d0b7615e42ee84d50f36488c04481d32af655c4245815d0afa587424c915d01824d9446b873d1edd05762bc957b244605ec0bc85a90b4654d43cd815d006a01041a5415d8b761714115934f004a56cc2fd81b502b9122e2bc81d32af60654a9a80370816488c044817b0b7655c40738749080a1e6c5388c8919a632f41e780c72bb63a421a5d3e502cd074ea9a80370e9210141b6834f021a1e6c343808b0826070439e874d21be31fc1e78caa838333246518c850ae250d20aec6090d760a62045ccf7194e15c4ab68cc4811354d401b840b244605ec207836d0f3616ec2bc85dd2ace02fc08480bd0d0e460c0b3822b208e06dc0e088a9202d00de08685bb0af21774a9a8037076a05f4a38812d0116101c0858088811744e401b4089aaae223a01bc10d0b7615e42ee95350f361714044808b023e04ac096803722e255c41a5815d010611bc240848b0fb64d0c0e982e30b86460c91793650cc227dc6ea86768fb735142e1819508220ef4706922f0cc21f6c05d802501ce448a3edd18326ca25544e886778ca607ba245c11f0b860ee42579602869716ec01b9171011604b404495350f3615e42e2816b2b3604fc1a5849925f602ec24544998bf21804341448baa6a1e6c2e285bb0af2022c01b917102d6043409f81d30aae55c4096811f0bba135469b434b827e155c096848b27ca33c497d41d3823e1f6c05d8498806f022c0869233025a047c04495350f360d2c17185c32a6a022c08f80890f3604340e9812d031a16ec2bc85dd24660d2c05d867723ea17140ae8d450d0e1d24208922f006e016c02c807b0b721aa44e891a72c3242a41ac961093a325544fb89d10abd27de7ea90a903ea403a4e8d2e702ae1d8a4aacdcf1b8e081c6d841578be6055a01bc0372402142c08191228cef047c24c807b0ced0d2e34387490b861b048c187db23ea255420393651e6a0d2c86e910d21220c8ca0849558b8647d491793651faa4a3c85441d3aa6a1e6c044808b025a1a1c086812b023e15e40b5813f03a602ec24c895505c6170cacf88a9245d25560da91a50bf24bea24cc12d0256047c4e88e0d07a2334a0e9c6870b861b048c187db23ea48bc9b29601290d07060db81b9115240845de408b811204342dd85790bba1354a9a879b0b8a05a40b295a1027604fc0e091712ae211dc240808b03a6488c2d4934f045610b6ad9915d0bf606d419fc6090d7652fa115c7491f5e3da44db866112a9074e3cd85c30772103420084af03a61f6c91793650cc23afa0e9c749067e4d9446b8f991e6a1984a5e8767227e))))) (q (q (q (ReplayFast.packedGroup 6 0x13c4abb8af4962301fc0aa8aec883f48d4440407f80fe107c1da856d02aa4dec9d492fb023e4a9c1a78b10a5f74bec9ce53a9832a163c65952fb820e02fc36092fb26ca103cb0a539d876a2c14a5b83d527031e7420b537b8b661ec444c88a3112a485c2b681950dbe0c0c2c78cb70ea6494c637925b069e1db439e8caea5f702fc36093651ee1107e0aa8749083e325203fd2fb00fe2bc297dd2fb00fe32c29b1c133228e065a97dc07f0b661ec444a8d3f19024dfc65b407fa5f601fc0aa81950b1e15b42dc84f10b9e225c8fd86a92aee02fc642848b18454d661de83a708214bee0aa8aed00fe0554aea889723f631f424580bf1835222eafe888b2bda23b2926c5b324994ba63a9877525d14bd63bc83ad0f154ba694a8e97094622ba95cc7130d814a9e2d995cea51f0154012528d8ace502a5cec73d17394a2e2b8956ca4db00ac0e25135a8ba1a6a4d5c0c50339234e4d5819a8d1b16dc194c73d245505c6346856d277622844258899114622544158d3f0eae0d541e281390652234c89a832b0ede0fe40ce873502e2014431f81ff061a462c0ed468d905e1a326b7c73d1e6d1a362b693bb1142212c44b91fb112a20d469f85b302ea0f041d5868c99cb1aa46b7468d8ef248ac26491f90712066c1fb83870f1a1cd43468137014a0c2c1388ce4a4870b7c1fb45e9861a17a40e349f982ea27e2917c3af05aa0fda902c625038d47d695383fa8fef490c42241998fee06628edcb0b09ae2c1a848c4d72739278e2b683c90ea604ccade953113b32254848839e82ab0fac8ed8dd311f648d40aa87a12c4622062b693ba82ab476c44081550af2374c47a867113b20d3c1aa8c6f028247d40b449d99ba623f442588f50ce2278c4ec83a7190216ec0be819323eb32bc08f899d8b6e4a2a0aac881133a055457851db910232da8d3d3c31eed45161f08372a27316dc91550f7a1ee34ec3328bfea1ef198432f8bf4905f0d5490243298eae04e4194882f246a477c87b48d38b52234c46e8d3f246a43de89a90918b06174275fc5b31d2f15b4a214e4f8a724d62672d1a904ad335e35993a71b692f3646388ea973b13b45ce49e38ea60f243ba920893c30d541b08ae893b30f0494448e185b60fe2440c0370e9216c42b685d1112a485c1f585cb0f423ddc6e993c2883f172c39e81738f423dda01bc173083e00dc64a44b787820f146344173806e05cc84895350f3e22040b990910af216ec2ee85090a2a107c25b4881883e332225bca6d1c9e32e2253c3d119ad107e0b990912a6a00dc3cf8037083e12dc0b990910af216ec2ee85150a1e142453295ad179a220447a925319ce129c6724881806e42440b985790b76177420f95ad09aa45142508c7c896f107c0b990910af216ec2ee803702823afc1a7816902d6047c03384b70a2214546479587193112de25b8173212254d401b879e896f05cc84881410af23afc1a7816b00ce05a4096811f083e16d42b385bb0bba1354a9a80370a1e142438287492b5a14cc43d888110fe21b48b988e9179a12dc04089d90852118421f89e113c623824ecc5b50ace047c299887f11d227644ed88e1a662480405d8c1a896f10dc03385670136015464784291d2e43dc23088e1096e2a12470cdbf11c22fb25e6cbcd15113afe75f875302e6107c84885790b761774a9a80370f3e159c28795ad0eda23543389139234b10a46474ebf883e00dc64e4bcd8a1e14246918d2d085236fc0449138883f05cc848841f0af216ec2ee835f06aa2f3475f9535006e1e7c2da871d0e921cf4abc917187e63c7a75fc34f0af22f5c63d8cab2afa050453a816902d6047c033958719a614242538cc0979b42442dd817322e24dbcab891a50ea60f245e6940f14c231dc75f8c70979b2f3451d8ebf17a546965eb940f18f5107e0b990910af216ec2ee9535006e1f6c39e91a502e605348d3841ea3b310a489c441f8ace107c3a983c9288d107e2b3841f284e55b454b441f883e31ea8d3d0910b7605cc2bc80372b1546960b990910af216ec2ee9535006e1f6c0b990912a6a00dc3cf856702e642442bc85bb0bba143c8d28a672ada1d4c53a51a58e7a05cc84895350e9215e42dd85dd0e3a143c79b8f1f06d60b6c5e4842927423d628bbc3ab14c52e762da84290cbe2e728b3c4931b8145160be85670ce257fc23e8c1b023e44fe1db8192883f0f141aa87570ace16d4a26841ea273159c2da852e883f04e43ab85c30ace16d43b688d311aa34fc4158671033a0cac19480c7083d437e1f081e105da0b223b0c76125e9375606384931ba92f761af835517b9371e142883c973b15c46e345078886141cac94883910619fc5ce50dd86d64e5286bc037192d424601b87a12c4536d62dc83af283905ce01b8db502e5129e2da84dd092610a46df886f10ce129a807c49111113e660f082448bb715dc28185da9d7f13d406395809d230a6435284aa9bab06749ae8dc09b8f14bc440867122e623549744db59b6a375401d8dc715e62bf4727c0c709260f246e988f911f621cc8ef8dc10a8a0672351c6a30935383616f83fa9b8f371c2dd95709bab371c01d9567143d371e6da803b1b8e2bba6e9c3c9263d371e6e38dcf8e7a2bd26e3c1c30b722bd457e84291b8d372e06384930b72170c0ba83c10ef2066c29d87f10a7e22226e3c3c9263e) (ReplayFast.packedGroup 6 0x3c641078f0eabbb14b465755b59db23a842968ecea973194c9e2514587ae45124f0c3eb13c244ba195c75d065550a617183b308214e162d884f30ba54d4ea148b288b330fac03f44bf897e12f42a1935281af035ca5c85950b3213342ad81a2a4d7189c342458b86d24a02260c895242e559444c8753026a0f1c1a5419789ce4e1444a95b5032d066e0ce819b0a8a151c2c5858d098249ac3cc55cf9e723c3c2068f2cab930f1c9419484a5130efc94455bd8e7a4782addc1750782066aad9c3c9242e34fcad9538590da34fc9c241978ba617542bf8196ab2316cc2e954b787923ca6273957d112a3ca25bbd4b706e512de25b8b76893f15b424f544b8aca512aabdc0fd2b2155862bd957aa6f316d49bc53d58aea4f52229c13508a548962d992248b0b138c2c253b58b824ed2232c56508c947c626b91f0aa9716e4ab05547806a02629aec175242e34fc3bd954a9e53031c27395470baa160c2bf853503364d7479441978a72065aadac5830ba5065e063819709792fde70a8bf6ab67066c0ce858d0a8156c627c94d0aa8f139c2e9957d11291e5e69f92170f2a1e5c2c69546ab3f0f24421884922c2485c91a945d0a812fde44a85d2948f291c0368bf6a24318b4890559b83ca0922acbc7750f19564e526806d17f14ede1d793b686a30d441fc558fa46a4eeaac0c06b2b01562e91a91df0f62160c96752a78ade4a9aac3cafb2ada31e2ac0c35702b155f64368d3f018e4c4e0ce819b0a8a4c4aabcc133033955de2b793baaadb16cc2b7930c87630ec4576555186c22bc24ecc36115f90576a9881330ada1d4c0ae89d88ec75694391464f8c9e1d8a9d3c4f1274d19ce33c86729b8f00fc6e3553b8aa60d32339c6730c1d534e1aa83c507f14fd629393f4a97f0b5407b548f89fa1752a43c7790b664eeca3bd1570f1951ce3ee8854a8c30fb48375457875e4782969c2d5075e0fea242c67f090910ae27c806d25a5037e06f842aa8ab21444565385818e4e128fbc2d923ed3ece1b18fb2a70b4e142a284bea89b1aac16c86f8a88b1cf43b44d33a3b234ca294c60f22c614a2a21c4431115509e187811c9c97392c7e981f7201949f693e8532a83b05b40cf541195da0d8c5e3540b84ea3beaa00cedb03e63bca9fbc02b0c3e07129f2d3b31e71369e6d385aa96070d541b08b02a77300dc5705135a26a0fd29dbc2d707ed4ece79083f31e914ec6420880ea7531c440875321806e2ff2987c6c70b230f842c852fba762212297ac75325821dbc2c093b2a5831d4c96052d78086460a94ac35f06c22b2289ac56d1086212490b9235226948e601b8cb09d7b0dcc79c4b1183fa5412582c3ed07e23c42464d2371e7522be0dd81b9073918de0218636911703644644461887e135c230407f82aa324403f85cb006d220e02e81ee90eb1e8479c419790ea1fe40cb483f8eea1d4cada457d8aea0d6c3ab93b68a0f00dc648448d8a261232228c2111db501fe0aa807f1621107e20f88dc80ff220c2b6807f08a2047c096888b115e15ec0488507107e4a5403f888308a204b444588af012215ec283883f076a16cc2b68caf197213642e7857d112a22649409217114605049d48c73160a4b5c17e8bce907f16cc2b6873d195e32e426c84930b9e225444b921710ce4ea441f95da915f220c44583b500fe114408f85b325ea48e4988899d10f619c490b88d5115e4bec75e8c9ea5f70ed42d9856d22b213c4af58085264232aa91cd2f51106222c1da807f0b6615b46518caf09d6173c2be88951136485c46393a92472331297ac88311160ed49fb807ea4732c143549400911701fc228812d023e220c2b6888b0af6024428392390e7a4a56988899d09aa19c4ac988d50ab64a041a783690eda1d5c63784d918e148e62d98c85195e32e426c85cf112e47ec24580bf18453af675e84f719653af604283bd263e32da457c56d069e0da43b6875718de4564636457d869e0da474b875718e51146441807f25f6220c987807f076a1d2405f85b30ada4e84a05857d27ca114436092f5193e32cc35584f70cbe3af4886810b0d0e013c58244518ada16cc05f83b50afa4f9418188af193e32dc228939524b62f2c63792d72472494a228c7530a4616cc2b685c3069e0da474b929518de11449da48af8b6615b48ac86b319561d4c3ba93b9115e0ef41a780848afb16cc6518c23195e1acc275857ca81701fc441930f076a4fde05f85b30ada1cf46518c23195e1acc27585cf112a226c90b88c72752576c32f86f9059a0b4c582836d179d4ea61da8cc9263e494c1de8c7306d20212987c88300fe222c97dd3a306da4c3c28980bd29a5222e9d4888b25f54bd6afc84f12bd5222e05f85b30ada222c2e7889723f64f94afc92f51901222e05f85b30ada4f944458c9f19021de41d6878b11da23a442688a30a5e115c3b48753196d222e29185b322b21acc4458c7ea7cb307c8ac8c1ca78323dc4518768a5f702fc2b692faa75302fc2b6873d25f716cc6428c23195e511465148838b6615b403f815519221d24ad68c9522b2323c2bd80911106047c09693110a0e13646494883817e220c60d87a70d82578286bc7571d2d01fe0aa807f1623435c658407f82aa01fc97d8b108b1f16cc2b681950b1e1aa4278857d8b9e15f444b539da63e4dee8f5899ca5f70654578858f0d52)) (q (ReplayFast.packedGroup 6 0x17be8688fcd04ea40da2f1c361250d11ee1e4879725950cc620e93d6865f232491b8b051e590a461eb8268838f179c2f791cf038d08a61148a4700e201ac547422994522c7a0ecc4a308b210ba0d9c22908f619243c181b305220764198832f1b760dc45bb82f12ac21a1a197c2a5065e3b1c733829b054e3bdc79382751b590cc60ec82911dc2592419844698af2178a198c7831d82361c6c48687089e18a477886bf0d6a3b9c31584690d060cc408d88528d7f09ac13f8ee508120dc41bc95f1060918a631491968d6b187c017808b113d0766148878303b23bb43878293271111b629691bf119a1d0a0ecc2a50c9a076476a8f251b3a367c739802f065e35a4a898dbb08da46746f9829b054e00540248f5d1eae3c147b6873108b203b431280a5096a3dbc06487c5237d0a463c18ea11d523a8c19782910d7d06ce114847b0c921e0c0d98ea11d461ad435fc1d91d6513fe37184fe8d6b0a4419a8eab0c3e35fc6c0864d1ad20a6c1538ea51d6a09d4419881b117235fc6c0846d233a3abc75684a30d690a461528e5b1afe36043268d692a2636ec6ed829b054e01247528eb508da09d475780ed096a204a0d9c22908f619243c182910c9a1afc0d986290d061a144088dbb05e255841bb48118c9a18a43418719054a0cd414d8f0b17523b6a27fc4b509fd06ce35f82a50c9a04540d988111b423b6473b8da31ad24674017861f1eb210742368f610946208c6fb804b08b210bc4278007014a0a6c7844823aa260cd414d882288db1c6c236868690231afc39682a50c9a0454151829b10222ea46c68d8b1ad2467477f8d9106425904413881f10ae1fec8d586b3113d36466c58d8d0c9a0184785840f0e321e9c2bc83769ad3154c19c80609753591c34782750ff646344198257014a39aa408ce5f1d9a3b0c347881090473b647a78f092c8e472441946bf97521afa2f4c81522fe208c2f44ba9854a045431486271ede39cc39682a305360a9c7a68f051eda1a44408c0a5070a096c8d4830c8d7f19340ec86830e323dc2148c2290c9241dc77288111dda0a44313870f0d7e4732408c649045211ec83b8ee508121e0c760830710223bc4314837106f20c840a0834d1752591c6c84ba9822a54043fd4811845219243c18ec1005e41dc7728409022a20443fd8801103e1f74b20832106ee0534b1848118f063b0401788111dde41dc77284092c8e227c76e826b1de61c643438305053e042c0668e611dd21b8c25a8d6900fe2ea496292f906ed41de3c18ec1005e5924343844f233e184431586290c4e3b9c7788eed0a5a540c83b8430aa0709fc44f519f9b0e36248cf8ef3081e1c641bc86870d0605042bd8760a33f58ec1b848118c8e20426c8c29d1db9214e2ff831a8c9308a432487838c5a467a030c06303de01842af46499d4e3b140178edf0c9a36446c7847b045219241908339065e46747868f15022a18943c18f1f0c521a14227846d1e2e214c78d84a3085e213ca80c81f06161d1e395874690a7540c79047838c4a0454017852d2c82209c40f88570ff646ac21881c7089e1acc34286271e351926753864d1b22363c1a7865900c6544c0f783751bc60184ab0855f233a1a142bc8f150c52189c78f8f1b0a5a330c6638c7319461e0c3ab8459288111ee11485510aba11ec19d964302ce0dd2045c8030a5a022a23dc2291d463b7c23d96491bbe00a432491cd1dda15642a886870d06113c308862d0c5618a47608ee7090e3bc4296843110ae200c44f826b04fe3b940858409060920468e68eed0e061a1c341844f0c2218b431586291d823b9c778852d0862215c401964705423b7223dc2290c923b7c8e68eed1d4611ec7738853055a1c0c1508e610d0e1a0c76e84810c5a18a43478ee91d823bc4251827523562044a80485384523b7c324847b1dce041c8e68eed0c3a3bbcb1d964b0d0e1a0c18284810c5209ac7748ef1094646ac42986b4ac973b7cb24c7191de558ee2078ef2a39b1c3c8e64229847608a476f447b88f658eaa85d50b0389591e13a889e8b3b0a442ce400b8026002c04d56458026002c04b423f866e08fc20183708d6b1b8c35a56438676544a241c1630906027ab20c72d06152066311802f0389204e05288130f8f03243e38818ac7f18640e2400383b6000c12b4f519e923d441ff8f20ac7b0d4c944541f86a6507ab1dc62b0d0949a62b99268ac731e6ca1b531587be4c52b1bd44b011212ea0bfc17f034558d60a480e5035158ce21493a11bd9035e28580d6ac630454092562f83ee08247f9562d803e0044061562b803a003c0614497892e134aaf0c6e90dde4452ac1c4db2b05577e0ab91cca8530f5ca1454418ada5102a60d4c101ed405eaef95e0994f26244c293988827104c80b8665194d5896b1290850dce41fab12c6eb0dd243fa948d2912c4a29a2b14c17502720f2c0cf5627818a1b6c163562589e613e464f56238c2e22942178851101158863fe81c4ac3b3b2c1368efa88c714e42a284629b3713bc6f746a18d4209a26cccd991b3616aab0cc5c902ee4fd2b04d60324325592b01c56d0ba958064369217097d4b3e1e487750f2a05b496755ff8e7a27daafed2ff29320ff48f155f982ee4dc40d155ed80720742af4cf9f1f7607fc7bd55e19d8a3b2410a8ed2834f05dc0d355dfabbe082c1038f32abbf) (ReplayFast.packedGroup 6 0x14b4018880110061f7442b8129237e05342f8c44f01310c7613586c1031a18c4317826d2b6a29b418e8ddd006a17c218ec0f1063917c6135818d0c6218bc13695b514da1b0406180a91cbe03bc18eced10e223b6a186c2512a3e09ac0938d8b1dea3b0c13c8efb031a06440c58ea5005e466436186110c4e18bc3188f031e123bfc105852d038a200440187dd10ae04a48df814d089e116c9a48de084a31254093c26b0fea540c6cf8d9d1e0a06c4137826d1e863b540c68191007e3acc9a780c328ca006c0548f6f063a39cc9c88f251eae0454396841d0c4214b40188a6d024e03ac3eb87e11be6207c42c87b3039e0c348df87431eca094432e85f0aa0709ac13e827b04e23b0c77d803f031a3a94a328f090d66464465786390a5a3bfa18ec3930e660c723facef51e3609d413b8ec51e22063413586b31d4e00fc8c894650c723c7caee8f1486a30b6c1a8434b8eae0d2a3cbc1e92971118e23192688a7f1e7ca19453d87921e5a1cfc53f0a7a0e7a25fc7f911fa1fd443980c70d9a12faa6ec5770a064ff49d5545191ea1fc43bd854123f14c4e43787f126254d461e48797253d4a26035854723e314dc0ac51e386c256e28e2cf13081a3cea6c4c0d525f1329e03684e301e9299e1e491c4897704f48b68089097604b40958589136626c49cc45898b1212ec095812d027a45b44e289c32731268e24995f69027204c9f445899346162465384d509ce299c8f18d892a8624228f1c13d22da03544834d89a6a212ea653c4bb025604b409e916d23c612ec095812d027a45b497f93e9112a485c1de925907ca329c6c492bd132136262d785631b124e643bd898c934712ec095812d2a3604f44d1916c8b1312ec095812d2a3604f48b68589134726944d193988b13137c25d812b025a04f48b6858927d2478e4d689a92731162697f813d22da12ec096812b018a225443694dd0afe162426f856b077a49646c48ca728a227126c4d2592732329ca2889c289771afc25d4a6789b2327a25dd51b011204f48b680c525fe0ef425d8c93192e326c4ca899914ce478c6c48c8ea3c715b426f91f129ba21b4439889511f2173c2c0869a94cf327425dd51b011204f48b680c525fe0ef492c83e501aa563425d8ccf198229d465595b1112a21b4ab18cb6897712ec5338ca914e631e464595332b61299e5338ca114d6478c6414a67a512299c63f84e72c114a2626f91f129ba21b4439889511f256c4ab28a62a3e315b43a985890afe503225dccbb14de329463a8c8709c610fc95e88f910e612ec2498cb0a3df04f49bd51e389f258226e0c3552511362609e916d24b2036c07092012b19022640d84d52a6a15e409e916d018a4bfc1de8d890a12143c3cd91ef011247c41a791e3023e4e74a818cb48113206c26a8d890a12143ca9a879b027a47bc28a916d018a33546608a75196e32ac21f849323b202246e051ef992a331c8f78caea3e3206c6c4850f25fe0ef48f88ca92ac3159ca2351f18b6e15e409e8d891036143c28484d522da031497f83bd0aca511c65a8cbf2a0610a408f816700ce47c2a23c73d0ea6511a6c4c5bb0af24bfc1de813d0b924b141ee95fd1a8a047c91489c3137626a46c48984aa3704f4072916ca3b31cf48ec51efaa3616e4651857119921dd43a9956123de50341d58037198632148e98b6caac30ef41e492ff16d9546e39e8cb91946124c21f81551cce4bfc09e916d077a031425d887311f24c7c9e15503998e32fc654843f2a03124cb1b54558e7a4caa9f9c44f085213bc9d08f52a77b15c439e93bca7af53042e9537b81aa45b29a8c13d22da04b4095939891e304cc1b088f0a67f228c946469d8d3a126a962c79f2a694a8e3e98848a4f33edc7fb81f320a922ee2af847102d50d160dd81b70689000e3218691000517ae45a918d22f217ac45d4e4ba4f23dfc1028e4aa4f306f41088e4aa4db076ca758668a47f0f240998dd4a46f3bd478882731d89473e31386baa39b16dc39e9278a38b1dd41d792830d3546ae9cc82b52935467e1d583af188146761d58b62a32f04e4ae1517f96ce10a45b6515f806e2dc28abc13d22d9451e343823b047a059289fc13d0345447664d90f79922434601b8b64a0ef05f489f4a33946600dc54150699f5e26fa344cee10d1140de2dc95f6a03754f44ed4f8f8c12126a03ac8590f8201d2796c15514e53c9e3318a949ddf04fc8e54ee1806e43da75acdb114e53abead68c9a9d5711bc02d844c9d53188c9364e6b8756322a733c73d16d9130eaed8cd0834306842614dbb9b7640d4834901a9b773e847e482711f1d36b60358569228e546a6d1c753278258126c8c20d04023df26c4d37b27251196277842908c9361e014861508b614b421894550cd9077601581dd238a44726c0c28d1f3935a636684e90eea4c6c4618c5d90da485c95185430f212ea635986a918b92c7e0c98117807a045a582c56f24c92a3e1b4925a948f13c42e94a29ab1e23b2466c79b27e523261ef8410917315ac275848b22ae517a41cc77b02ea0f3c41c489f8ada4cfa429d2fb07ed20ce0f082c4904f1dd435a48238b6615bc97d963c903715e498b4813ac022252408c56d265a55923e2c8432b3e457c90b853726a11e0e0a491308e630f9cb1a46bf87be4bfa041c13f0106456a35ac353247d19263a983612411))) (q (q (ReplayFast.packedGroup 6 0x3c22238c1f1061a3bfc0178ec304d611c46bf953f1b02086c7848f031bc23b743b3863f1b0e1d0a238c02f1d860c3477f861d0092113c0f8826b1dea00fca328f09232218b478186ef0ece19bc45688510e8610ce01891be861b00bc761812984d62342024c02f1d8609ac02488d11dfd01260178ec3009204a4186822d04623c0c6f0845b1df235fc784876719510c360178ec3037b09ac8ca4129805e3b0c135803f23063bd413e8efb031a00bc76180491bc23a9400287df1dfd001601481f104d600bc761803f1dea5194784861b0252215442b88590fba22c43e081bd1df2053c002845b23663c0a0dec1f1043a08d476e8f030c7e116c377866a825300a4135802f1d8600fca328f090c3646fc22d87a91e0501260178ec30d4a09ac01c81cf1e06184c0248ef50dde5194784812903e2087c1198edd1df218fc3b38669115622d4a7c8e6301fa049a094c26b00b700e48c14049805e3b0c1358f9c805f1a9413587e11b1609ec30f82751b1a3bd41868de1006a041c094840904720c140af81bd0136027cabd804900b601640b081630abe3b74754802f038a35dc0fc863f2a42076a0e2c703038906f601a8ef5020e09ac0de80c282bf015c0af8096837b113c77a8239020e09ac3f08409060a1b7c6c68d8b002602bc0549645268a398c0af816102c608fc6bb81bd1dba19dc32982a70676157c75590290e3d08fe38184710366157c0ea81c5847e0b2a0dec1f90c7e0144a774129837a364c13d82751dea0c346f0861f0d4a362c3f0826b246e3aa40948107006a1cba094c2750d4a187c13d8ef5061a37840de8d93246e18847808ea9005e167409494cd1aee083c3b386ed038a201444992b90cd104a613a86a50fc2167430f827b1dea0c346f092370c423c04754802f037a367c29684a30866215442b8f0b0fba200c206812910320d7464a46219d52041c400859d006a09ac3108eb308ee10da400cea9020e00d46c587e104d61cbe06181911b1a44943978801260a3c0a400c02f041e07143fd881f10024de41dd8ef706f60e3c41283231df948de352818d0fc120062068f0a861b09d435287e1061a48dc3a1430d84f609d477a86a50fc210240de88011b3e09ac186823b27120c14983810b08b23c02983c02b0c3e0c1407480ff02164c1c7318f0103ee07642518edd230e0a9c43c84ff1e0d4e2638c8f0a861b1a940de88011b3e00ac13a827b1dea187c6bb821108b61d24186930781d203fc0858e631e02012ca7081d8a57318fc31e8edd054e3c1a400c27504f63bd430f86a51b161f8413592b9100205340c8818d1d52053c77c840927123c2431a8cbd1aee4e441b983790642088476e863f009a4c1c40788930cd64e5e2278434a72318d40208d8d0dda3c0408593af269d4e2613d82751dea1a943f092b910020634754814f1df210240a688190ff622d41bc823b044235dc4528edca573063495c480184ea1a943f087430c3e20029bcc39307752006020802b1002071295cc211041a07dc78181b31df1200640088030fba1efc002926d889e10da91bc1bd1b26047c033812582ca48da002c079000a049291bc14f1edf1acc5784da78d562be26cfceb31d9d364e76482751df135fe135919299af2144449842f0d5a19aa3ebcec31daa09dc765459d9e1209d47b7430d811609ac3eb86230b3a19646bf8cd71e160c346cf8275081206347b88eb72a523d6c6d386210a5a1c546fc848908b6328a66bcd7f0fae16740458d930fc20e9c0c6840d1d52335c75992370f3d362e6c582751b3948de20693a120534dbc3d04f2589ce32b2759cf5704ea3bfa66bc767059a09ac29695dd14da32541fd88451092219c8fd9235270a330c6d3936f194613bc66b4da78066188c1828da703e2215c401963e9d5340a47524da78a5a46fc32f8cc49b2709ac95c808a9aff09ac3eb808b1afe364c95c8d9fa98a3c2a6c9d2b9031a3adca948cc71b1f14b47ad4d7f996a29cc3eb808b0fc20e9c6bf8ccd0b6213cc2e9889710ce47ecae082750d5a3c04785871d19a135fe0c683a7196a0b346638d7f19a21ab427a8eb31eba3dc4296840d1eae4de464d93a1108a0fec23b834f278e059457d4d7f998e32d49b793a1195210a49f9871d1eb522ce8ba84291bd916762ce88b31aef3c0c13a8f64916709ac3f0818d0fae022c6bb88b304ea3a9477f95dd0a5a1ab42518cc50e363c026bbc62b087522ce7598623059a3d5c310852d1be622cc11d81b303ee2f3a459d61502ca2bd221dc04108751f863f0827f28151f8678282731e85167613587d70116167445982730fc23c0a459cf410fc31c3c360459d832206340c592b92a523dac38786270b3a1f849c488b30d2e08f46d38d7f1b2e56846c98d77119f14b40a78af48faf022c1358f0904ea1f5a3f0c70f119d1f5e7b792b91eed1eee31f926c8f6708e40b083788e870634752459d881208ec2ce472d8f76197645a88a48c5f3dbc9cb8f64863b3ddc186cf6b04a31d9c79c408b824e09ac128951f061a0c7431781910316022c8cc86c28c5f48dc137961c863b363c1368d828117063418e863101163b3c1368f14863b3a9c1368ea0811718bc313861104d600c418e8f1f1d8a3c643108de304223aa422d808a8c4314b401880350186004c310881903e2002cb22844f029a46fca3981288c43) (ReplayFast.packedGroup 6 0x1a943eb800504e201e476240399d9a0e1401c40c98c5610d203ac2010361014605284b50f8e096a01cce5f014a3b341918dc304b500c60058007000a09c401881291e2a3cc4135803f28ca3d640c68ead2a7e3d543b38d811bda05940a78afa8063001c002827704d6234479e400b800e00141388277005e1a94135800b0fae3cf4788822d2301002e0059191039618e48a8400b8062184c7628ecf0812010406480391da2002c10d81f104423b0431f88a5101e224c21b844f0cd61b7c3cf8eda80173b446ee8477001500e606480411b0a360c01c8ddd0472057c0288ec100b24fe404d816308d6157c19d867680a308e420484711cbe0c1437680510c7e04840ef880f108236f403a8ed6824308e4204880680731bb4309845d0072397c09082a51d82049c1568ed6824f18f4335865d1155048610281208073019c06280a5009603b401c40c98c2603a408380ff0216377472f8ed1014a012c376803980723b5c25a9143024e032201ccddd1cbe117401c81b1854e3b0203ac7071db500e631f82050cd653ac8bc4031806201d476980391d9d049e42087c880733b14204823b0d1e049c01c8304824f3b14204823b038a3b4403380e901fe397c052804b024e1b7c3818ed7096a03243e488410daa190c0c681b2824f049c11d8409031a451c23c8e08824f102465e4075843e234478a4007800a09c4017826b0462001c09381b100ea087c8d98f18843f08b40e540759d8a3b4c204823b038a3b4401c830501fe397c03a814d06f1071638d810b060906c60938067000e08c40028271005e09ac10f8ec51b263b4c1118ea102ca053c0d88ec1044a0a9472f80751da21c6c08581c480eb012c016861d08b207640768074836300b4213841d1d42053c0d88ec70c5256d457a41b1840204540d8804d064a075c40488210f56093c1844223831a08c210fc127000e08c410e818d04d600fca328f691e66019c7588165119d087613591b2824f001c118800504e209ac093821d1bc654fc6f8421d84d6073c6c08f18824f00bc6ee802f000e3b4c1358005046209c4762823d020e049c0e2c0790609049e003802f1da600141388ec500731c6476d40318062360c6c28ec51bba3b4c2048239006a041c0af8483060a11c401c809f013601640e28eee807310243d9823e800f08c40028271005e09ac003844f08b6115c0c680390017002c018c1cb045a08cc6f1400b9d8a37740188239006a002c0614039800e116c118800504e200bc01c8ea11bb636047534039805e00e46c984270e92049a0e6c71d0f4d049e76c95b5039900e6003845708b608c400282710d4a35fc01c852d043a378c78b8109024d087601c8d811bce07363b38cc680733c7c6c08df68063041c0858dee800f08c40028271005e00e400381cb1d89001e01c8231039608c4002802f000e3b0401882a51cbe029430e868f05460a9c7668ed70dc218f40e684a31da2069c10e884f231a224412d86d31db60f0c1e7840d0e3a2e5210ec18d0062109c21887492b69086e20483050e3a3b6a0e6c61d085e1b84427889122863b6c25a840d0f3e1c747684079881a3b6a003c02f000e3774024c20508d9001e024863f005e001401c8659046209ac08380791d92041c20484711cbe0c1401a815f03aa36146c1861d0d1e06440c6916d1d42001c25180c3269e3b44005870908fe11bc165855f066e0e3c1f4400780a202940ea841d03620cc4217872b109e22d4003917903be044408a8f2306420c6a03cc0350c7e09ac101859d22f24dc472f4049805e08c4018c0310cdd00e61188005005e012401680310cde00e4138822f086500e613880391bc501260028271005e09ac03c863f039a3b1476f803f043a087ca328f0f1bc6012478f41cd80f218fc017826b04460734116821b1dc600fca3280491de1073601780790c7e18f4310407983e208c40028271005e09ac03c81cd0bda3b1401c8edf007e10cc10e94651e1e3c7c3b38d87031a3a9a2f6c079039a09ac2f6821b1cc200fc333c0a901fe030a2f6c02f00f2073472f8121854a3b0203cc1f10b3a08c430e841d000a09c40d8802f014a45e42f688ab115a22c442887bf0862199c111804b00f2001c0908669043619be0c68ea08cd30634751466783e20014138802f1d8a3b7c045821f01d254346f145ed83e21874135866d0cd61b842f68ec51dbe00fc10e94651e1e1d9c78f45ed8bda188676082a71dad17b6116821b1dc61d9c01f94651de1088e1118ddf04363772111c223045e3b022cec61d1012335c40741cd83e211b4118800504e200bc13584330b3a00e61358ec5007208cca328f0f031a3c7c0e68ea68b3b08bc72f8471806a041c9b8443384d637746f1822d007e379ca32818d1bee376c0e6c767039908c6002827104ee00bc35287d71e2210cc0f8822f0462086c6f48f411dca11b631f845b005a1874b1188a50d5a53b2219c6a5005e06f43eb430d84d6460a0e6c0310c3a10cc23688570d5617b4458866680931d9c30e802d04320124359842e8093215c45886ab0cdd0016017826b1d86012477c80051df600fc13e91851de900160248ef9061a3bfc0178ec3039608cc1168de1000a1d0a024c30d009200bc761826b069e11c48c181cd008600e43168ea51bc2553c7818219029e2b22238c02f1d8635fc2388efb0f0a)) (q (ReplayFast.packedGroup 6 0x39c32f8f671ce21b34063891c8f67172c01b89ec873f1cf472941b3933226940d9839f0b7626941bd86070c161e04b0c87b3140624646e5894e8f6716ec305837b0c0e1e04b0c81550f7a251a1cfc5c506f616fc29387b3092616ec878877902de05dc3e48a1714160e7c4a747c980fe1ef64a4957312a11ece1bd85c50a4e16ec8788a0300fe05dc4a3445fa3da565a0d9c99b136626844d2856b242222544369563018a34fc2d88493133206cc22f87b313aa0efc3de938b129d1ef68ab882312611ece26492f9129d117e2b59211112a21b4ab180c5112e47ec2d8845f22da455c0a4877907561e2c39e8989104624b222fc56b2422225490b956500fe25420d9c9b3134226942b59211112a2264430921709be10fc4cc8011003214640d9809b0f6655943de89010cca117c3e3c42914d91ef695289668f6724644b2806f1bdd06ce2b59211112a21b484886c7112e47ec2d8877907561e3435287a103651eae04b8486805315d41b180288f531cf44f247978f1647ec96844858842108c2bb850f09091dc62b191588a7704cc29d439f8b6a0e7a3b0c3c30e7d0e7e1e19451073e22223a1c74f2b951cfe3bd86cd0f291cde0ba93028e5f10a4724472b82fa0fa238fd1fb22711c6e1e394a08da717240c193f48d4f1cf42d9856d25d11a3e2b694548cef08dcaf6466f8fc21f5a335c4d52a8627ba334d4c10b9d199e1da839c851b0a348d0422f826608ba32ec6b92c15194621f842922f918e62b2865f288918a66f08de5070637a2310c3b90d4d17b69dd8537263916763cd92628b0f135c21f85230b6a10a442e886722a916163668f748abf15bca50418187be0c84030c5c901aa4b94a6f948105de157c2d181810aa6157403085fd0ca209a4163455f81aa4b94a6f82ef05820b240c0930a897f1b3462e448389ca1b34409434b8696211a240c35b026a1d5c1e395b9181d10760998e1506a6107223fc43f09c21b3496c934a88c701b432f84fb24c2236c46e91730fd6118a238c1f520b111ae631803718a111961788a8e88670da49d6442f8af21e6ca19441d8fc649a21eac42924590e4e1e38e1506a64a7a19dd35d2595066e274819a845b08b42e5833b18aa11c420e433b845a0cec2178c1b07aa16ecab8956726de107440d84d50726314452c819b18990e4e40d84d50b9600dc63185cb0726066c62d442f87aa206c26a85bb2ae2559ca9a85cb08ca11ac23f8b4d086610bc25f89f9187600dc620442f885e3132219c43318a911fe09e92ff08020142235c5cb120a240c2359229145d11e62358a2e87ab559c528936f184e05f42dd956726de206c2bc85c508f2306ca3883b50d821d24096962d2c56030c41e80af07aa0f5c44743d586d20504a0783d522b6460c1d18477090216843bf863b0ec214a223cc479103616ecab882df09aa308491d819b1ad22d520cdc3c9033511e62e58c5524762d7c238c03718cd11be26d86a90eea565c366846d98ba238a235ca59006e2972232c5cb26de318c628897b12fa00dc9148b5a8867172c4c0897f18ce48a401b8b5e885f172c4bb897518b648a401b8b56883b02245a6439394b2295452f8a5d14b600dc1e19583145e03148ab4385a6de4b1219dc22d067602245a9433b9896172c01b8c4283371b3425f80c703350ce61d59286849f0394971422d983a2b6419c824f045908e615682ab034d08b6ab38a512ace307c60d82df0dbe1b043548f1b060a07c460d833b0642078477683851e6a08ec11682391eca3b546f9863f0c3207721c2c36118510cee60d83731e6a0d841a98c3686734dbc61342cb8e7e1cdc99c424f983a307c12785bb26de55c4165430987be069a165cc270b720f7435482cb18ce30dc62d87750eba497a165cc2b18420a963a9877504b71aa42dc925e849f093c5aa85bb26de16e4ab88b5d16b655bc5ab8b5f26ae1dd45ac88f50e7a5552127c577049e16ecab3936f2ae217746298a5918a2313426a82a518a9093e12d824e854b031c9ab84bf11f221cc9c3425b8aee172c2dd956726de00dcab885dd18ce29746318c5b09aa1dd406384bf1ad24cdc9bf82cd05ba30dc6208bbd06ce496a127c5cb15c200dc573423f8b0a15242c393c8847b15cc9284233887e48fa118c0c709c610fc099937324d108be2b9806d26d1088e5ad8b5d0cbe2d4a110d1a32971087e2b2842909ae10fc3b8415f8b6e057a10dceeb041e3b020e2c1c520ae3fe40f98fb8838b07147d381fb1efd07160fa82071fd9011604892810106059409d804483670bb439241b19ff6082c7f3415f8aca14ca0adcd911c1d049e29585a3284904962b78121826a560203cc2f1290501d628293aa80e717fc342405182ee57e401e8192807313cc92040318b6a1192017c33906761e5a014c06b02ea4d8a005ca1d02b5001e00384df189d001e62384d91885001613586a5005e00141388007001600c46c18d850fae3b146c98ecf032206347508079077600a41c79383020e04946ee40298d4a00bc01887d704d601e41dd837b000a002c1388ec51b26001c767818d1d4206446c28d830d1e00e41c9938301d2041c07f810b1bba397c768804b029e00a4052805104b63b5c40a80750f7a01ca01cc02f00621a943eb826b000a002c1388ec51b26001c767818d1d4201043478ec70cce00e203cc02f0062) (q (ReplayFast.packedGroup 6 0x1fc35d89df0a3a4bc229ec02302aa5502242c15518350e06aa0856d0b96161c0118195134a007c00c807f01ce1b4c2ea889507021e8473c4381818e14f448640298aee50ca011c029132216b44d9893b241a1f74aa089a50d4e154c01185bb28661e7ca38811f070214fc24289332ad224b229fc9d72ad22732242c75706b6508c50682a513f90e0667b8c770f662824497835b0b6e0e02011c023134a55043ee86a70aa616fc210860b0bf200642dd9433090a17743cd89db0e8a279428a8927138e54f4aa3873d08a6391a011c7dd0d4e154c00880230a7e16ec2ee8515025e004400f9077018514fe1f586a70aa614fa353d23d127511fe43888f708fd16b649d85ad0d7e41a435346d389ce136448946a78b0e0f64aa089a500220f741da94a90d4e24b449285b30eae24ac26c93111d2e047c1a794710822269c07f95568d4f0f74aa089a50d4e27343ab835b0b661ef474b46a78b0e55041ee81830ada26942d791332656225c44c811f10ce228ca3891370b2e203c24984d92bee50c44b645ad9276161c2d689c5133255043a989a50d4e0f94a4492ff14da24b427383611f5e3afa353c6d30ee6550439e85b30ea615b42e8889f23c222641f6933e8b5b165c3b089a52a8215b440a9211112e47ec44a92170b5a165c3ba931f077a4bfcad486a710262792353d3310d4e306c1b0891e902b55042cb89df13fa1dd439e83e52b52515c4b9476193d628144d295410ada484444c88a3112e47ec3b085a919e2275c4c083e32b51204e6da8978901f272c49593ef13f9201e5e695969003491ca0f47f9876a01e23f5c215041e37fa2c8c2e70b2114f6173891d1c2a14f4987890a8fbb1f7449d47df8ad652823eed23b0b0d198e366875d0f21161e014899088d3198c958431da42e52120bdc515103504f63cd851508d10236011942480535504046837b134a182c29386010bf204f418e85870fba17142dd84850f36498c2f0874509aa43c40c5962d05f61884b098417069e1a143ef83bd005205ec49489110fc304cc6d6417b8cca05ea014ca6d125a031c01447df92b6257c9de895c8fbb26cc09e87dd112a22023eed35d13891f5e3eb865f0cca258a3ebc9f30cc2256a3d9c73d1411161e4d286070c0250fc83486dd1ee626dc36689c4863b04f404686010bf20c742c3874b06da1a0caae943f0f66172c8348ee11ed11ece04685870e960da41a7831d134a26cc83489ad0b5e26dc4c484e521ad161e09e8195134a007c00c80e7287e41a44848585818e39da18ec13d011a269418e85850b0e0da43a5891c8b0f1ecc83489090ada38442c389cd139627242d791588b0f1d5c09c85bf135a26842c3899a8f6710bc4d94585803204f40ca801f01d2039c4d280c7287e41a473b431d811a10bc09e8175134a0f3c2c2831d25760f3c3bd842f02ea281c4ff80c70b7e124c26e958926251616046842f027a384424f89b30cd6581490c87c8863b24546e48a6c83671e6ca74413d927606cc04689a5027a0c7417883dd0b0a0f740bb85c906f6149c87887790b5a2cbc1ef8411069e1ecc3eb89cf140e0f34a2347d78fae0f344e686a713951f5e3a99447281a1ef626c89fc8f67275c5098933140a28343ab835b09b21cf475f47aba062407c13c8f92863b02343cd9479286506ce1bd8527063a17142dd87b303650c7649d813d063916161d39069131226cc491875706b645ba18ec08d07ba16141ba86010b0a17e4341860b0f3a1d1418e4585811a1e7402783df209d04f635f808d8f7a55044cc89a5027a023406395bb0ff223f4ab28329806e32da046c08d24b224ea0d9c947129a181c30585f90e8a1aec4a4873d2c3504f604687bd065255040d989a50c0e18043eb813d0f561b7450987a50b091eae7c2925d11fd04f601b89ff1f0a244a046c7bd065255040d98999134a023409e803713fe3e14417890a827b26dc0638175078213a416f88d2811b1ef41949541036626640088023003e00640468c77127a273c2bb8f85027a242c49282df13960d84ae3408d933206ccaa087bd06aa02343d547d7922e3e1450747c9a8be4fa44fe47bdaa8226642d983ab0ef2478440887618e7a2832194c9a5133206ccaa087610f7a1f241948779075636c48f04329934a2664aa087bd0ada139c2ea9609112e47ec2d9832914191f2670887d70ada1f2465b9211112a34fc050925912a11f5eb0484d913411f26495893309b258223dec1b30f7a55040d9899926de44ec7088961122a284c1af82db2b711d86aa081b313321d843de857b26de44ec70889cf17ba258448a82db027a465c4a5413d8b9204f46a247bd890a26ca3d5c7571b82211c451928d140d1216ab384848ec355044cc89a5131215b40088023003e00646e08849246a44cc90889fa8e3f1cf43cb44858842004421180190aee121428787aa89bf0efc39b42bd806e27fa0d9c9bf0c1617e43b081b30f4e1d1415e84df1422394450344df934a26640d9876109be139424f85b30b9e225c8fd90692455137e4f98a15141e282426f93e90e7a1c7c44b457d826a15f23b0c5c506f6149c2dd87610f6705dc87847618b9606cc3b0894d142a00dc5004761933226943d989f5142e1d8447c8873249e280a3d9c9a50f6625144a884e126ea251a3d9c6070366180436e82bd0f6601fc4d2801f0032) (ReplayFast.packedGroup 6 0x2b9c1a18b26819f008c0674a0187860f245c5433b87920cea275c4eb253927fe21f84d72a011f0e09f807b02d5032e3e180ca93fb45fc5b4497786a625da0c1c18307ca50ba4fdd1eb289527e6a9991328a67512429949cf8ad2273a4f8c429173d27be9508f2093db450418d49d7802a04ec9e24113826a044a4ead1db161113868fe93ba88d3138423449cf86a64b24a0f49cd826648c2079c35d00d60fec95180f28f9f55fc9a640f58f9e03d237bc8470a8e4b3225ec6f71186231443691fb253612f24e5c54326cd27261498f70938f04fc0b549c581b2229c16349b3abce14724d2c54727b11e660ba877b079e1e624d1d3e1291d26669ae8895291e14e429b9296932305d41e7924c87a71cd41e94989a3ba16a24c1d12d0a8e3eca4c0c4e52c0125fe08f823c84cf1d5c1ad826692f303941634977878e15bc1fa89770d691a8e2b7921506a61a8c09a88f711f6491c91a815901e217524bbc58125f51a8e90a835323ad0d0e07392b51b690d06351839884430d041a182208e7f0f3c39f44698ae601c423449758d4616aa4b9c6090bf646d24b6c1f91fe9259e27594d092cb390c7e682112195258e01a810e92c30f9436d898292bb161c89748158b0e2bec40a8c9a92b7423c7f082091cb11eae5e88bc909d62f2a2fbc7ab0bee09cc4ad45f792ba3f12039c5f700e5257e1b69394888f02f4048857b088e4bf21a6c34d058525763d5826f1f4d256e818826d20c925464a8895b04e609e477a495b9d8a09bc76149519d963bec1368f1091af2c044a888d720dd2546a29826f1f61253e21184250996008a4a6cdbb129a253c137827d1f2d253e7d582771f1125366dd903504fe408a4a5c423084a008c286937681a7034c5bd8b89079a2ed24a4c0ad04d11ca6056829089ff16d427f46d78dae3ed4815826d20a51b5e36b901904f23e3236bc27304de3e7a323c7250c8e1ca2003c00718ae31342758c44869b1b6c01186d686270c4c1a64933a8023c82494c933125124be0028f34891f4e64247492992523e7a496c92d125d24368c192d71219251e2768429095124f60028945127a3c6a4a2c0051e0924f61368ed4927715b42e7427184da09c47ef492f925e3e8a499d5451f1a09c47de48b78ef605d41e788b726fd24c635085aa925f41c413a901c925b24b47e7826d207124b61388f9092570c6418b8605003609a2494d05b2031249e249858e924b013c12549239ee2103478d491f82fa0e8a10dc91f04363b8a48fc91f1e6607d4769491f83f2080c764491d80da2d0248cc5532865037606e9152922f0e748e383a2922b245452584f11485245627e84f317fd244e2dd85e0921b021c0b24213921a08341098fa8921b41641048fba90171e7c2f0461b8c36202a485c5b32a9613c49d247998996133436380c5283a1e62484c491099524061b694b302c923fe9ad92a90de923f62db877506c223763a9873d25aa4a322f6c3f71086212490b92350bd9236e941931e91a305241f3939a919f47d40ac48b188163c82077c8b101de03c46eb48b19bc603b473248ab952e350c0638ba0914b131428d489189ca3d8a2cbc5a50b2e223e9f385dc90f335b459785630ad22cda438d0e92142102c85b458b8282162a42ec50b16d521660f0834c8bd3052406a81aa86ef11dc8e0425986420dda11ac6ff29a9071e0e385e904b1074611a81d090ab1c4435d47bd88b61ef2428cc290e7a308a427c04b01d601da417c0f11481149e01a85270a5602a494748238a964cd2410c18d004a062c08e41d981da128c0ec481f8c8653ec40cd3b10da920561ae8bd4902713e427e8d3a89ff159493b44c7898e13d42788a90898f2a2c27e8d388737171c2aa84c70b55077632181dc87330e6c1cc41d983b211648c3887909fd203e2d9856d28b64d323eed21726991f2638494928f8b0f243e247bd805a588a3d9c56d25e910ae2b9842a8a7b00cc29e40e78b72039a10fc5b5043d00e62d8803883b318740ec47718b621dc23b0c28723611d2eaa980228dbb0a3ca9f46d3852e529a351c0b70d4507b61a281ec8d4f159c93e466b8b724cc230fc7132b3116b627a91f68b1f16d4a024587a52a5042253c3c9094d16161e4922e8a7f00dc5ba453d8c4a527c0d644719d76423a0fdc1fb08e23e9c0ff8fd288e307e40f9907883f740347f6820b1efd06c60d884712bd207ec1018fa8836314f40d88207041e3fba29ecf7b1ef208547c0447183e607e4238448589b22a8a184c3b907be0c2445380b10d4217240bb91310aae06442d543818c3e538a15ed5a50e41039e26e89a2811b2e4c39e8b9680470e04aa08023057a039c0468faf07d6163c4d042bd811a008c15e954081cf0234aa089a501ce1d2c027955d1f5e121450389ff12c227c42dc8665043d1216aa0808d01ce1d2c027955d093e3ebc1b4834f0cd61f2444c88a30eda1d5c3a989d681cf161c046817d00460654aa089a50022007c00c80e7090a245453686d32622047ca3885972c1d121630585f90e8a3ebc2c2408d804655044d286070c1618042fc85cb0e8a02342178faf0dba00dc7b98a010d9a2812046c5870b760ed40be808c8703008caa083810a7a00dc4ef43818a7a55040118381090a26942d9807f121a2204273889710ce268c4ef4381aa82172c01186070bf20e043d3853d13ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1402065d18109124b5c40d887701960d7c1bc81d881970e9c40d8877045216ec2e585dd0a9e154c268916d0196076c74d8e5d0a5a3a5243bc87700d601bc5904877952a01c451541db8cca22ac0ed806b123a031c58e41db91fa285a065c45d019639b472d852d1ced032e06580ed115611ec51a41d9a14a42ac74690a903b2428a005c1af05ce1c7438c87130e0e0b340ed82f300162ef4280c5bb26de177443b855322da14040768e708e8f312c50c400b8b76206c9b785dd0a9e134400589570e8e03b452284b515be442c7eb829b1b59076e0d782e70e3a1c1c16681db05e64dbc2b8cbbd074e15c443b4a57ab262b52520caa317f521de2dd881b0bba153c2a984d122da140448e8e6f018e301c5338c088ae311745208bfb17f2206cae48a6717b6497448e4501949a293c5338a2c83b706bc173871d0e321c1c166821105e6076c22e850115be3a0415180ed26de295c54a8a9714ce55ac51a41db8f36084410c871d03b63ee2280c79b05ce0bcc1088219035e1c7416686df0b9611749b780cb1cfa076e40d83788197012c07684b514ae2a5454b850114ce032c43b41af85ce1c7438c879b074e06bc146918109120bcc5448a5903b62fc45f98bef17d215c4540c5b70e3d076e0378d1f1a46076c6904a5994b254945f4845d08b643b252cc06f0432256668f8d231a4223962db873d0ace23920d7c2f3035d076e2db85670e3d06be54182e70f36306c38e87190e260e9c0d7895903b643ec3598bea83b71e6c1d38719150606bc0ed8e7092b3306c3a381db12af43ec7e98a5904ea0a6c81f47479cfe3a740fb82751d0a0a6c74441db81da12d454291ff151106be3cd87070e261c6438e82e718362a0c31e8db112b2255c51f8b530c322a045f68e990d1609d4743829b1d0601340ed8049035e202474a8e9b111a18d43a34bed88ba2fa48a68bed09ba2faa540cc1b15022fac3598f5c96a7397c3cd87190e3a2d4c5414db18422397c1088b539da22a0607684b508ba2a148ff8a8095070bcc0e58a82951328fc5438a8914da2a043a987750aca16dc5a94a8385ce1c1c73a879b0e0e1c4c38c871d18362a0c0768f5e950728fc56f829b1506442c7eb8dad84ea410a541c2111fb61acc541417f9afe05fa395c5f30e55367e2428aaa8e5717f4361417fa18a38ec22d90ba8287050c0bf44cd82ee1caa211c423084a13326c9c013280d36460569274852f0a5c9b84d8d801e00840974cbd997a3e84711821120cd17ae13a85ea87030e0402695169b1701b46f44a8d951a3c42290c44f0a4117ae2f587fb0701361e02b91ca9b0b568c93d4d83947601b45644d81a056425413a8fb4898f13ec263415b9b02056c7fa4d819b0207dc6c88fb49b03380c0fa8e2e959f290c5fa806d159d35fe6bf90bd08ba38e26bfc45708b238f26aecd5d219135de8628fc5042238ea6b6ce031c7e09d470d4d3b9a7640126aecfc704ea40ca6a2c1f7103d34ee7be82751fc533dea45916c8357522c0d54a8d99ee39a2522ca45144e01c45464d39aa6a00a404f4003a31a000a67bc0eb1bd1335e13d90c8997b32f470182171f8d32f610582091c79329e227851a953b3b2c13d8f42909f116c42740c9819242fa40cc64310325412350c1b922c61a820d7c1af0dc218f434594f70f76202439a888c909f00b430b884f292a53fa29ec4a30a7913de27b881389e6204a242c485153931763fe93f695271b84a7e44f789ee13c454944f7953a13dc54544358c6210d259bca1516e51916ae68ca880a7191402981da96072c0c59b835319e5030e13580c2860b09ac1824c5789da2a6a55dcd511a7a341c6a095cb0a8648fa558c133006e0d8469b8cb6923b247455d806f1561178e5d08b9f0bc62e0a48ec06b123931465878037161130469908c10989f357401b8d72989b144c2234a0f82ea283a4f8cba313e22eba58acb15006e2c62625ca2b006e2892623cabd157e10a455d40a1aa9650240504b0196022ec2622c5b92b2d310e65b8c43170a0f0c5c84c4387920f3c67d4b25806e2fe2560cb25158200dc59b4b0196022eea610c2d9079e471238fc7530eea1c7a607cb170e7a2c6246ec77519fa237467f4bff800a3d0a02dc1fd1f0d010e02d9183008605925eed20b23b12f368d28c9097730e4492a4bb5976a28fc0388a80976b01b40358be884c7458c1314b95881e3d225bdc7750ef234725a9c73d0cca1e5a597c3df262a03949384b0197722e945ce8ba095af1d5c1aa876e891b0244246498184d609b49ee8eca91bf1b344c041e583ca0d321d1c5670e7a14ca131c26307450d2e1e388df026a0d2a551c06d00de2b5a237c5b908dd2a3e7338b72930f253c4c3496187d62052458c0e512c11f2620488b083b300b40ec4105820a1f22030c3df00c1049e2c981268bd30f9c2f448bb8af622ea52dc44f2c65011621080448343171c0d0403b829a00ea030cd8900c129660338e4a94970f3ca2844d789ae4ef250ec1b9235508be271822e942f055450c4a1586c22ad2329c65306990c461738310903f12d440f4a138d0a06c239fce4b1bdd05b60b6873e942328349578ca68e9f1d3ca93416b87ea0d3c0b54a0d89262832507c3c10331283626b933c9417027c7214a0980d60d740ac4a0789b252449c785d2899b13340114a0596ba2eac1a18ba29407) (ReplayFast.packedGroup 6 0xed41d3857925fe10cc3a489a918ee130c4388b7107960f4468d49a9877212bc6be4957ab9e255c6f34975879e3cba3dac4fb0cbe01b43da9260891f526c247495785b2255a4accb9f00da28da0b6c16d26fd0b5e5c08b7883831d5c96e41998d560b5c9db81990b0607023fbc77505be0f2409981992486160c3fb495780da08b246ecb2915c20b5cae4925d15fd22b605f83ba814332d45b980a119151ff655a815515f50e561ca897488d711ac5ad44bd8d5e12ec906878914c2305c97182df0d5603140728c7318e216dc36684bc8f8f1aa462243f78eea29c45b88c2707920b541fb884523f636d465947818bfa17fc3c047bb98de11bc63847898eea1ad4ae482df143d1abe3578af88eef06340b2433b96e60cec645475587d61e7a38cc26b07751abe35a925d18ed165606c850b01950886005879e82d704cc507406982d6348a005c0690f36326c034879b001632720b5c73d23b219c443f88d511d244dc1158ce9241a1d32005c0690f36002c25d816a801701a4005879b074e088428a9567021e035414ac07f171e2e4c5c887750ea90886034879b074e08845768295076e0c061808eaf077a1e0c635835b2826237467d85b519f90a563cd806904422bb49b78a65074e0eec7578749241a0dcc635835b0b2a2562110c0690f3605ae2e590f681a334fc062957880d3034466a80d100161e6c36f936f052a206c28a85090e221c5c25d881b09aa15e42e283a70e320edc5398777140232d40b593a1094a0b6c034416b8852358c21f816b13e101a67a58f571b2e37b47aa83e90d5e088403487bb1dcd1dde5cf8d071a7a372c6a04719903613543ba82a912121d249d084a505aa187662f8c5310a25062252cde31e2a116c78c42a9952a2a9454f8a5d092616e46da86b311da21ac3e384a4852b002c154878905290e362a980230eed0a56154936f0eea03440058afb071a142438287110e2e29cc9d0871904d632a40368de31bda37d46f98df105b6187431e91af115a1ff40d682951bb91c66484806d0e3237b462f842918a524261168d3d068635021c6d36f01a20e34654806d1bde13bc65a44ada4ba33aa1c6c77501a20e9c35a925d14f10aa6068800b0f364dbc2568a7315f62dcc154850907920e341db8abb196a08cc65f438d8776022c61442a9895a29cc5b983c90e92111415483b710a2022e16a808b071a3c4a256d36f0a2a4c5c087854f017e03142568b730eea0f24abc88218fe247ec65a8db5185112b66ac8775158a2ccc5938b2115ce0f242148db50d66238c476886d242e21ac5068795095a2cb436389088f2f36d494c922e888b32d42228ca922ea366a222ccc7196a322c2228dcb0922561465f452f818e3432222c7750b82148c2db8c8b149605d4444416b879255f46ea8843026205aa068c52f09760344297879b13b24f0c3a487971e6d0aa67b08f1f01e237da068c52f00161e6c1d382a90a2a035c0689317021e15c40118553015202fc05e83bd077647341c589a910410aa6297936f00161e6c1d3844506f60edc90689e106e6233c47e834b055230ca467c75315e22bd49458aee888b1dd43a988ab06c24a1c1a59209077a1e0c1b984451bcd22ae5788af52ae62baa40fd1cd0c922bd23f7c515262e154c9bd4797a4ba0dca3c4c51525851dde1c5838f10423e3c411475597ba08aa3a8d1fb1b691c6616a92568e0f1dd438383c3239a192455f4707956e23f45c3453f8a7e32da358c775169a2da41a18b6a8a6716e4657452f82aa4dbc3a48e6727420cc64fe8f5885531d247878f3705aa3ad20d7c5670e7a16dc299412386c24b4c4239247114621148fd86710aea1cf42db91e9251a08ac727878919e214bc09187550ea21ddc93486b1066103ce0998d36801703cc3cd8c9b00161c7415481ae8b2b01b471b4301a63e1dd447a91fb045632520eccb1b239a2c5a0d7c71d103603cc3cd83a7035e0c04ab3931700fe158459f8b99172607645404541973200dc693428d962a2ae20d7c0f300161c4c3cd829f05da0b9c60d828d26de2ed40d7428d85da1c7440d80f30f360e9c58d8acb0ea61dd49b781d9162e303c0e185b70f2d03ce005871d051a03cc154c2a90ae103ce40d80c5059a0e9c17682f30a822abc60a80f3167515063ba8961074e15041fd8843108e34fc923859507922d240798a368b2b55e49048b49251228da2a0cac507920fdc4218d3f242e15040ce428d859a1c7400582ed055215c4179828d018a206c2ca83a702aa2d2c0798ac68b2b206c3ba83a711b60f244b083fb108a47ec1158b6c8ae316ec89885530bb90a3640d83a70519002e176800a845716dc115435f8b7649cc2ee41db8aea0d8409988ce80171c7438c87130e0e002c1af81da8a0304cc1e483f7108e491c8f8923086bf16ec40d86df26de032c2ee855322da14041af82e71bde2ef46fa8df31bae1a2c002881f0536377a280c2e71bde37d46f98dd7096a316c6b58bab000a0f2414e8dea86bf37bc6fa8df11bae12d43328d43163a1fbc5cd428d942e29b40aa88fd1471032e06584d083b71e6c5e3871d0f361c6400582f326de0e9c40d8def1be207645438d2109de34920ecc66512b20d8c58941af800a37ca065c4cf0a9e16542ee400b8e3a1c643898707059a1e6c36f82e7035e002c146918109120bcc0658bbd0ae2)) (q (ReplayFast.packedGroup 6 0x335200bc115002e015c02a8385196e022c6648cd502aa12ec5c68ba117ba1a32045c01719aa005c0aa8b7523a6015602b8055115a002c02c801716ea055466a4059a6de002202ac01700ae015402c8b7500fb01fc66a405980aa0edc00b800b00ce0e9c03e8b35176229b463080591ae101f61d389c115fa29d4615812319a9016616a81da802f04540458057115a005c12b808b0a2a206c02b8b7307924c5c2dd800b0b8a05f41798059225e0dcc05c8f2f13a20e3c41180350a960e541c6869d1b5d016604580570a2a206c98b95670b76002c2e289d102fa152c01a80fd01720e5403e82c1021a016404e407d806a154c2a8838d0716016403e83790691095e04580570fde1e7a08ac0570f3d022e02b808b0f3d03460a0836b02d1022e00b811501a2206c284808b191629cc5b98cb502a7372c65f408b8016005c08a80d126de206c284877506ee1c7426a83b705521d244848a050792022c30e41158976034602b879f0662034400b805700160e9c36f83bb04d62bec051c7751402019c35a8265067644bc4b08b7319160b3409981752b9622dc9ae8a4b259e14dc3ac875b0fc620dc0f086c702a60e2408a824d0d220c2c16288290f5e210440b86d504ae12c40514331801616ec004936f2ae20e9c198878924b21eea198c7750d5d034602b80d10f3d06661e48775245e210c90b87930a8e06641fb42d98ea22112068c2d9002e015c0058067076e0e9c5398c2905aa2bec5b983c908f6140491786c7225e258442180d121bd0b661db800b074e00242bb936f0b76177426a87750979005e16c801700ae002c1c2874923820554547833085b3015c16c807f002e0e9c3cf8a150a2a4c5c2b08a8f27b623548fd88e50a66475216cc2d9002e0e9c3ba84b9103d14ee54082d50e8d12e61e4870685b3002c02b879f26de0edc9a440178976005c06b8023142e01563f7801780ae002c004936f0f3d002600480192a8d0026aa38d930012005c02a8cf684cb4b1c1fa86f724110256a8a82c680af025402b879b076a0e9c13289a907ba574c43842658f36334204ac0570f36334c3a4879b00ae130c20092ff076a4fc41d3809504ca343c5d683cf1e9d09960d7822b023e238caa6921718ee51a434d40958e921e6c02b84c308024bfc1da89571e9d015e02b83b90f3602549e1874918561aac132409599aa015e005840100ae040c3a483b90f3610342e583a7012a12bc29d89d2812b002c20080570206559c1dc83b50f360e9c61486ab095e47046ac959711c621b404a4103834e040c2b840958d5602546578d491a222ebc276924f079e358c28590d8812b32d45b98c8b012a32a202bc3b9076a16ec3cd840d0802002c1d384b905b215fc02b9571195e0a9465c405780ae32145b688f315e915fe3a486c10a750b66200840d0f3612e41dc83b500160e9c2dd8a5900ae55c46148a7305b232d46b48cbe80af44c402b954689730ee42e583a725fe12e425787490a7632bc5d48a6d006e2a3cafd8b588a771dd42b385b70e7a08ac38f88e30cbe485c116934d0d561ba484444b9877212bc61492ff076a1aac25c853b07a20f3c670818d2a9914ee3a48a37151e57ea25cc74920e2438c16c8eb488ab141c64d4433993a201c2194441a72631aa110c1750a75002e005822088671dd43558a330f1e230c462886d242e47ec3c895970a8615fc2db84b91a51002e219800b0b960e9c20083b507721104ab384af0eee29c451a8a390f061152538c5cb14e251b43c1832894e3172c97f832986522c0251ac34f0b9629c43c18a83150a4d9451a93c6950b2ad401b8af094e3559c2e58a7129122a141ad8a8798de00dc5b04a8583861dd457a85b704561c7c4718ac3242e58146284a71869e172c97f8165146b047c0d789d3995e00dc5b6477799a20d3c3bb8afb18521aac51a4441877210341da840108660d3c00585cb095e274c2208a390f062a0c4d44a39aba64bfc22ad15f1965110622a936514ea1104615445588aa4d9451ac18d278d129e534803714611156253844f045a28d422a8a1e946b0d3c51c8a70894f0d3c25385cb0f062a0c3a38a3515034ee455944a7869e129c50f8a7182ca29b408f9568894f0e9c2538a39869e0e9c0b2811f035e32bc5428c2293a70ee41da800b1472318c6ba8d191abe122c4719217257a274c9ae8bb69473002c25783b9081a28e4227822d0d5611045394a3988660d3c20683b9150229c4219834f08020ed420683b9150205341d38a390f062962542c6a908812a0e2bc93ac95031ddc57d4a71955e3544633806d05b2378a52cca73191630a46108b72947329cc6458c2918f245d41e682d91c49129e57d95d315ea129c57784fb143d129e5778afd143e2b6432f84a687630ec48974a359b4e11022a0c5411a6928ce3668c929433378c78c82111d89285e05c80bd01ae03541af8cf7141f042c89149f19a4a01fc5c8497594662a1a403c4e919250b5e16b8db919d110ce00584330f3d129e35585b7100e513216bc4a705ad10ce0058401081610cc4ba49a999a62be45b888f3191125d63a484c31e6d255e6ba8d19079e2eda438ccd119a62394662443388660ed443895672abe1d244ab81c31ade33245b68c852c0e328a4abccd5191625d45b9487187720e9c3a488711ade29b44ab8af490e329cc4ab8afa8867) (ReplayFast.packedGroup 6 0x30445a243b384ba0f5c30e8667061e0da41d983d704ba269c0be94248c3b0f5c1d9825d134e56a43be8667223e51c2309c5b109e6449a2f5d073080a423a2f1d28d179d16fe2b696110cc2173c8ee876a8b071d4c3ba873d068e4a322c0c13907a2492c929420b9432082c1048df08aff01ac29d434b86963daa20fc41f27b515066fb87851be514ee2b781330fda1ec2299c5d1112a14cc9ae8e1519c114ce5c5834916f9143661b930d18cd141e5b18b6106922dd2280cc17261a30aa271c303083513861f188ae898f452c649446f8f9211ba25fca6314ea29cc53092bd0ada5742247c3df091d0c9679c8f2b064a3bca25ed1bb1e4d0756370907c8383099c0ea81c0897329d4530834914c512de6698cd513062f5a246cc8b1912260c5e2426184c2245a23dd34d27a61b2c364873b0e6a1b12118c4f3046111be5ca8f1084cf04d413342a985e60aa2081c5b3020511b626d84be88ab0f1c351442388464bca0e0c35b03810ec64f083b0889707dc2f5444781d2131a14bc101052d111610b884e8883184c54944338af612321fbc00b24450b5e08480fd08460b5a1ddc52b13ad0e56aa18446871f002c79d438d8b62281a0eec1f703b90e2e072802327310e163bf93ca8697103c78c42f985f20bf40c04265879209921a4d32d25790cee06a82d7817a0b5a199d3330666222c06c86db011e229c03182c486631b6c597430ba6c233ca180cd3f13550276286888b01b24ccc4b1844b01390b660aa8d1c85af02e467b42a98db6271419942958fba238a132c8430f8a34fc90b85830b025522066c0d9019903e627380f8847f16cc27042338b6628a432d42318b6219a2117c2d510a5068e440819da43e4b4a0ccc5b3000a040ea3b8880818f32bc39e8cb4811b32d464f8b6914d22bc402b8cac80d34a4c4f64017879228c2005c00b074e01a400b953924c6335465a8cd108de32fa00bc01714e601a6034800b0e9250cc2a983b9002e172c0639263095e023465780371752445ca408e66818f1d2475a8f768167172c25340698e9201a400580170b96129cab3807f1cce4e844fe90f880d3002ca1981770aa6068c06a800b2866154c0bb81a5077a15dc9d08017074e29b43a48eb521f2040c21491cd196d005e005953500d2005c65a8cc700160ee401480e926924e844598ca881473adc6c78f7680d301a4005953480d302cc03480e90016172c0518b35005200dc9e18d4b0e922ec403680091cb102ce03480170016172c1d380a328660ee401b85530166238c90b931f077a44c45b640b38b721dd4acb878b0d662142051c00b011b1d24a3d406980161d24a3d8cae802f002ca9a808d19360234576808d192200ec00585cb074e028c00b8541286615dc03440a381d22e4ca1985770012531c68f4017802e0234648803b074e0c045b2408d818e023457d40a180da02ca046c0c719aa031c00b800b074e06641358029033a32d4074808d16e608cc65f80a119a2028c2848444833b03a400491191bf1066600b83ba818f005c063800b115650cc2bb93a126a63d6a063c01700160e9c063410da50e2d8a063c749234e0d8494388fd1909005e00b8c9b002e002cad6946e802f005c57d800b018e0edc00b83a7033a1b7c36082310dbe16ec074823f033232fc35485db0fee2564086419981d2314c0cc8ba2833b005c0638cbf19a2002c1324017876e031c00583a7033a1b7c360801715fa0b7c46d83c925da237455e401786c2383442291fb002e32dc9e195be802f0d84706884523f6005c2dd822f0f8e176c64f419d833a2be41328af2833b0a5465b891305521b040ce42a98a12330214ac37b01d20d2c11789130a120fdc9068c7684cb1424489425785b24b4a118ccb7033b33947b840c7876e002c1188cd50eea280c3ba84b1047e281409980c7079220840ce423fa866154c91e4231876e002c2e583a7046232dc4ec803716ea483475e42318962172c1178231286648342bb89e1119d08c63ba80e9150214ec5338343157908be3ba85cb156219241de86b12866154c89841d989863dda081ca95239a2a5a00bc06d0ae60d8400b40f385da0de2046c5e30c8a03cc6544059896e0b5a02bc43f09c616fc2ba8133018e08c4117917b0eca08fa00bc4fb1c1a118c32f89cb108d002e04683a70016015c00b805902061f6c40d41038b960a3458c8103077a0762046c26504ae005c02b85cb074e0e1475782950a82048c8ea88e311da485c426808d055200dc621931e8553349469084ff1a610a5675792ff077a048c3a6878b11c623b490b884d052a49642208d351a66348a14acd271a4a4d1c67d4265802e015c1db8c1b04ae206c2e583a7258a0e147578509247625d42a0877502461e2c476886b109a02342838d2501ce34aa046c08d1721095e02c801700ae2bb202cc0570f3e0164ab3801700ae172c1d3829513e2095c13242958fde0162132c541052a2e5a02cc01700ae172c22a805884af00dc64d4059802e015c02c8a6483b74af463b4059824601640a680170b76015c00583a716ca3244004880b2ae2135464c86a90866306c1db874d193a324c3c68a3308d9048e2db853280b3053400b80570016172c02c911c811b02345c984ff171d045628590ea821b2dcc16f836103b6383442388a3248e1954045ce671c9d015665b8b75006e))) (q (q (ReplayFast.packedGroup 6 0x15d41ad87570116188408f883b16ce1ed45b84221811a02cc0ec808b0c4216ecab882a504421d743ba942906162e8c5db825b17550c2e99b93610a5d08860458d611ad62eec2dc942916f6088468e42a5811a16ecab881d9029a022c310835b0aea0b8c250830b023e20ec152430b8116023431081d90b7655c417184a1029a0ee40c9816f248a0a9615289a885c702342e5853e84c700dc5d841d983b22bec04681d90b962a120ecc08d0176022c060826306160b8c08f8cb503b2331c4fd8ca885c7536c09f89bf05c50c2e2dd95710106008c17189bb24010b8e1fb89bb22b9098e046808b077218842e582e30616098c08f84c3077a4e744e942638116023431082e329b604fc131899b134226b45ce89b68617172c19442e381160ee42dd80bb0c4255c4041802304c648042fd81b503720cfa131c08b018218841dc83f702f210b2059c08d016629ca130c3b901160b8c46441d996e631e49298cd4811b0b8c1dc808b11920ee4131808b08220ef41eb81d90d5e0cac0468bb283b321e42d9830b04c2141c25c853303b10c2e2d98317061629d49ef8a30862f0c5c1ac8c7b16c223cc574426389420cd413182f5999a12ec19542638b66098c25d8cd516e64f7c645426381160ee417a8411077a506c25d856d0b66098c18b8c7b18de57d463443178b66123418b937d0afd0c5e5ba87371991098e25d8a751462298c131831711e90d6644f8ce2866b0b8c25083b9011610441ef8375066a12dc1304335882216cc3a483bd097e0d6419a8c7b0a922d821acca8f0a924f0a19ac3350afe2dd219ac33506b23cda25fceb5097e28ea2bfc7750ada1d4ca0684f316d115261de889f18f2486c6634263a7264c7c53c4187830e458c0c2802507420c5413142a596d20a945b540818102271a11ed1e7047914e6320854886af0d8c1ab8a788a6b022c61a44c381164ab2250c08b28510ece2b3956106fa0d64a5d437d8ea61cf49e0931e83b32cec6b081d919f10dd65b782fba4723332130cd111a3a158c2d785328117013c130808a83b34f84894408b81160dd41b38b3d03b20dd417d83b906fa0ecc045837506ce12821bac04f011607641d98375085e2cf4250c61d066b16cc5e293df17ad022e05f808a82b304cc26e957d1baa1f8c29a81588617288453f855f14ed02361858d7281170cd40ec82fb07720ecc04584a106d2129c04681f1199a2bec3cd8d3929c90236253808d16de0df63cd939e811b00dc1be85bb2c722334046437d95820df462744a7894e29ca250c08b03e20dd42178ccd085e0cae91c8b6e811716cc2e5834f09420da4261856f0a7201ac29d93bb1132491c0ac832b0ade4eec44c88a3011514e651885b327be29d2261cab50b664f7c57e44a1894212de5b985b327be3352250c5b30ef215b42508a3116ea1d4c5b08b6928d257ca250c5b327be220444a8d3f271a31ea19ac4a103b20bec1dc83b303e205341ba84b70d5e23343cd809f082e1d24645960d066a423c72c81fd202912de2b793bb1132491c6458a632bb22d8a250c1d9076612842dd9639119a10bc5858b0713aa2c3c584843f0cca47cc58644a1876612841b48aea89430ecc3578c69191612365b1937d191907660ec84bb03b20f745bb43cbaac22f9a130c3dd0d7e0dd20ecc26103b20d9c5ea826103b20ecc05f836915f60d3c6458b7314e6331c3f083cf19a90cae6668b730afe29ca130c0bf065607641b383b30796098459e88f317ad09861d981d906ce0cac1e5826106d202cc4d48779091a399c9a088d523f62db42db87870d522da2246c5cb026600dc06393d487972d8c6448bc5026658349ea8a62865709840ec85cb06d22a12130c1d906560d3c1d9836704c22dbc1a783b306ce48e4130c5b304c228c459e8b710cce13f44d242618b661ec444c924704c24f7c25b8a7484c316cc13087b086570d3c1d981d906d20d9c5758ac90a722bf218bca6d094229a2130c899248e123453141d9809e0dd405f836d07660d3c0ec8c69297a2d8463c8c730ace50d463d41d983b21d241b683b907660d3c1e58a7319162f546668b7319a252d416e85bb103654d409c831709aa3354202840f04c24af42c0906111ee23e41c18785105a231c80e907106561be43b094c2879707641dc83b3069e130c171874906da0d3c2df85bb2a6a0c5c20283cb1462399c59e8b7105ba09821e5c3cb006e17ac662956119a517ae3a485eb0cb62f3cab08bd68cb70b7406382608bd729b4ab08a748b7f0db45e88ccb16de29bca3582dd079617aa261cc8516c632341e8956083b30db41d980bf0b660d3c0ec8a6118ee2f0c2df8c7883b316cc35881d914e6331c5b9922719a107662d986b1069e1d5c0ec85b31462399c32d8b7083b31d5c2b685b3069e0f2c0ec8e971d6a268caed41d98e92130c35a81d889871d2420286b509863d3a35ac4fd09e229a2358cc8b178a31a4a0a8c88862f48cca3a83168d5f2e2468a80371a1516fe27e85be8d470f342af469d95920da45e1469186d22f7a10fca23144e087c51245398ef62be455a8661079e4b0429c93088cd319946d146678ada198495f948e8cb713f474b437da6fe04cc3ec4261a0e641b41be9050841728641058ddd042e3b4a02dc65b04c258bc02d465b84c2382c0f98e1684c338acb178fb0830f061c00d82608c3b) (ReplayFast.packedGroup 6 0x16bc2e88895242e001c60d8c192aca30a2003c0ab183a03340038093010a00c42d793df08ca3062066c093000e0da40a0915b00ce503c5de858b0062158c2d78c2714a213f416e85d111421f5407d4093810a00c42d78c290ea62b649ef87b102ba22641de8c1911460ed459c8bbd06c64a32042c00707ba2d32003c007076a305c3ae8093112a485c06b812524a64e4c9ad83bd0d8e03340ca86cd033e0c0c0428115009e06045ae419faabe2d6a0cad55f16ad049660b80310ac616bc9868b4d000e44f40498895242e305c3ae935b0d8e04945978ae30d9a2b94178811515cd049660b8093000e0f6444c924711460ed4977803116722ef40928a5c81af02ac60e4093a26600c2003c1b301ae305c0038c270eba02ac01885630b5e148c2de8c19257a0f3447d94ad033e2d340c080931839001e05580310ac616bc00385cf112a485c95e8c3f18720c0c289822c800f02ac01885af0a4616f426a800712f625f46248c3f18b24af422188f5032a2d6c17c94b0832b1dec3ae8222800f13540558303045a001c0ca40938606508433f8093008e2492003d2bd11f6477c47a877509aa1d7401885630b5e148c2e585bd027255b40ba93b52c52222421e80c50922043c3cc800701222b8a116c03112e225bc61c8c3d29622d44ab6839515b906ce06b8031182e06cc61f8a5524362d441168331187908b601884e7006216bc2b185cf05e2045462041b38366305a0cfd1df027205d40cf84b3110d088e09c8175201e1e620d9c9f90061035e0188223185a035c5298999169e05dc1ef81b281af088c06b955f169d035e01885af01ad088e0188223045a2954aaf921b16a108b63ba82230062158c2d784fd2436173c5a8889502ee485c98a86631879088e3ae80310ac616bc1e694ad09e2307a0d9c1a7262a03142418c30815730a401885af0156173444c88a30ea618e2055c0310b5e309c61480ab0606527408ac753112a225c44c921723f6228c08a834f251902ae0558a511852309c1f580310b5e13e49808895112e1f9c90b91fb177a2efc0278114815702ac56c4195aabe2d3206bd3eb006102ae06b80ab00620d3c1b488510ee2314cab083d1185d035e61380d70156337c0ca803118a621443b841958062158c347873d023e1dc44af8c3b0cd22ef206bc0ab0062158c2d78a5127be230444a8897242e47ec06b82f1022a143492d8c40822b1dd498f93590455035e01885630b5e0da428040ab8d7e2d32018cc250016123460d822d1852308c39e85b70062047c6158753273a513c35383bd069e19949e884108063309461485bb0016064c0bb803116be00dc62a4031984a123460d800b0b76064c0bb94711852308c08a822d089e02ac5a88031036655341118b4f079a0df2018cc25001616ec0c98177015630a4611873d022a035c116844f156601b40ca822300622d520cac11501ae30942468c1b045a002c2dd819302ee2acc0368c2301d2113c3cd93a126921cbc5aa40ab984a123460d85bb28e230a401b80ab15c230a43a995cb183102ae612800b022a30a42468c1b12d216ec0c980ab02f251c4611822d03665534a9783b306fa2ef432f897d12010456612822d0aca308a06bcc25091a306c11685bb01ae0ef40ca927f184611e408a84bf08d61cf401b865f18aa368cab495e5187511e62b88101034d065661285bb0016240c482847902ee2c7a06bc195184a123460d85bb001612fc0bb8193023e12dc93f80d6896f297c52e939d1845035e612800b0b7605dc0c9811f045a035c61184c318ce314c63184b718b5130e612822d273a31545ce8c64897f30942468c1b045a16ec5ae8a2f16aa308c93f8b9d16b50656612848d1836065425f859d08f112fe0ca8115006e3094611822d18aa11ac32f837c822b30942468c1b045a113c2dd8c6714ba49fc2358c530d824e8461184ed0d5212dc214811518b512362468c288973035c06a80b900460d7c67b8515141d123661584b906c2309461195ff091a513cab0811f077a0f1c25f8b510f0630b225fc5bb001605f40c944b995b2055425d8b4c891b0f0c1d5848c82d70eac0b544b78d9a194461144a18b6657ba246d1cd1845111e1e481332b8a23c2216c843109221b491a94f0867f0b3419f8358877317bc1dc8fdf04ee3e6a1dcc27304fe41221add625211a4444379910683ab075483c90810dc6420a0eac1d50dda1b9c84341d583aa41ea1acd0fd0dd61bc4885433f8dd21bcc880433592ca32f438e8d76865733541328b72865317947b843178ada139446f92b686171fd4137894485c73b6c7a8826d1e1509862078261054b0a9413c827f1e350a96762827d1da9098654e846e84b71dd411f42219ffe41740f981fd03fe3efc71b86772159076666a958716e505be26d846d0d9a230c37a40cf81b2033a045c0bf011504d609a84f71522315c5554135902604d2040c5790102480209ac4471a9a13bc6ad40b3818226ba046c75b0a724d6a045c08b077214d2045c261011631e4046808b0b962a1a045c261011a02cc0ec85bb0772088412d808b09422dcc09a9253248a23dc9b0816f248e341c4bf81928117022c3108d511ac235d45dd86a9285234749c687f110ce251c6b8425b8442023405981d9029a022c31085bb07720b8c12d9471032605bc9228b6713522da45ce8b6c84b7)) (q (ReplayFast.packedGroup 6 0x3c045804500c2018c04a892b0816022c18181f101a6016c0b0801e81a70ac415992ab01a604ec326837c82771a142f2872081a717cc2fa8269002607ba04ac011001e022c03080630606001c022840b03161d240c6959d017a10dc05c819107fa40ec97f81f1066602540699025208e256c0b38a8f0a9a04ec8cc86c30936345c411413ba8760c94138847081a75444084872b0c8d025616080fd00b5018e03081f1039501860f8808b232a07c40308303082e022c00388d700c60ad495540638116001c46b80ad2a5a09a415b82bc80c30044022834f001e04f418181f10116001c202806100c600747e080ad01a609a434f8c4d2b4a1c8c26a8109066a0eb42d98c8b093e173c44c88a32c1a4f6c64640638bca1bf40228405060607c404582c3058e1cac4414045860607c40458043042a022c0f8804500c606c4219830300863744181813b031a0594ad0807b2af60a6404a41b1811607c4021951302ca06341234045811607c402183031b5206c4022854b048e04ec14c84190e020b0a123c30303e20856a6b821509c5011604581f100860c6418181b1001e0114ad2808b048e55ec4a48303058a0b0437d813b0039011628992ab0122121c054804486330c0c0d88da90116153c2ad85590aaa192c3e188bb0666113209dc011001e022c1eb83330322063405c816524f6007c09d831902d21814399854d28b10856200867d0702024410a85fb0c0606dc509438188020e041a283b30e2e0ede15781b087670ad408743818e161c440d882bb021d08560488401011604241c0801b042a0d14148869f0ec50856abd84010116001c21a86fd0e1654b481081b10dae17dc107821500c63e947d68e7b09a2115c25a8ca08703004403d927b015a0074385872b03de06c21bec72b0e41097612e8006868b022c337800686630ed40058c87199e0f3c1e68b6f07ba31d2192d04d1d7214b481e43238022522c898430b805607dc1c0430981160c242d982e30396464c8c8804f0c5a08dc9b284af061618bc65a430b846e0e9c278830b112e50e49f4856d198d0c2e43391fb274e1e32184c00b095e022c11b936505c6072c8c991910c5a013c3178ccc85f30ed418442e3895e022c003823726ca0b8c49e808b000e54746ce829885c7022c11b9365095e0b34491429981160ed445380ad0316064449840218532008417184dd09ce356a171cd9f05332a8414c84e509d22a6a14ccaa1153213f46a940219ace12142798d54801f003c010899481f70ef489a402185c60a644c689c3004224dc0ba922480430a644c689c307860b8c25d89210ade03ec25d802085330a6417184bb138624843ba856f277622544509217109648544c2926709c20f8c48383b7068a001c1a792d285c726c41718937137600dc4cf42e185c2001a171c4bb1b1a099214cc9bb02aa24da0f6c6090bf6177442a85de804326ec1b08920803b0a644a68006801f0be41718401081a022c0dc81b7001e25cc161400f8022182401082f905c6102c007801d0bf6183420081ed081a022c00381b9036a06ec4948f8b125a0c8c4c242e38022182401082f905c61024007801d0bf618341ff81ed06162612171c1b5036e0b8c499895285c7013c04582f908320ef40da83a7000e06e4171430b836e06ec19242ff8116001c30481b9036a17ec17f42f985f2022c0038609037206d42fd86bd0cdd0be604580070c1206e40da85fb05f20c0c17fc6c312990be6045962a846f00444da823719960be45b88265007a123c0ed40bb8176001a0edc2ff15f233142b48c9900220be45b889b5046e332c1328117023e0bfc57c925d03b631dc40088f685ff0be425d8b7085f308dc668803719650b96ad4800684cb16ec005949883b708dc66583e524ba334c0ed8c88846f172caf58cd0811f00440dc940280470044177808b12be023c90081e30045007e008807b010e457400f422d995a32fc01b8b6a832b0edc00341739e2a0b3c05fc0bf000d0266045872a804709248908240803f568c96d4019875a08ca008d069004605cc11695392a6a004400c85bb0bb602642fc8601032a1a0400f800b0c161d1421091131cb243e486a845b13e627d448887d7075e0b7c00382e1211d08b600f83eb032a1e7a00fc01f046e05ca00fc01f0f5227a20cac19502e5007e00f81730e9608b44ef401f82e6099400f82e5046f022c3a5962c803f17e430386bb02e6002c01184210022109400f8f8510fa140c8a48cdd129e0ab415c8499046e195a172c9e913ca276c5ce89e684cb05cc0118509129e1b1c13282e50f3627a44f289eb13b64d348f591d885cb099401181730a12182c2fc87450842181c87c91090946445c361808b203509969b78173a0d2099430585f90e8a05ca132c08b04ca556404586070bf2099435e879d0c1617e43a29069222d09964a5822c832b008c2848194845b022cb16422385ca001a0d9c30b17fd067e1d795c8832b1b6c4a74181800a3d0c77d89811e2104962b68989110103ee90e93ba800f001c61540d787920fd2066c2ff24b502ae13283f4810b15bc22a84c128b900c62b69010800f308c04280cd241a035c0038c1b0062158c2d785d1112a485c055948515b502ae04280cd241a02aa06bc4bb019b2d340038c1b02aa30a2055c031000e306c60b8093878e157a042c0310ac6) (q (ReplayFast.packedGroup 6 0xdac1a781f1032a0ed400583a703c2035c64d8c97193a0e2c3ba83910331035e005836b069e06541d380d7199e2bdc66687750ea627345b7926714de095c65840d780160ed43d0836b069e06541d39259072e33545b9832b01ad0e5e1d3815516ea2ad43ba87532aee040c44a88990d4a1aac90b88a303b64d6cadb82ed2a6d0e2e00583b50f420c8492c83b50016325c2d98aed06f62d949538f2b1de6209429d804d2316075a1c0ca75002e29920dfc02b037d0d66027841a867f1be4a6485d483ab075419f86ef06b1035606a84228317003c0c5426b80162c0c64b426384c60992070d1572932038408740d384d62522059c26b01a5001e0598006830f061c003437da91a001a045c08b000d0db61359370855309ac154436384d654aa1a3c26b1b2105be135816e8677164400343118622001a0c1c183000d0cd64e48006827f04fc003433384d646da192c26b270501461358050863309ac8cf43159d22001a184d077000d0a46135829085ff09acb1542fd84d620f217bc26b2b4d073e13581ce85cf50b400342e38b36001a16bc26b26c90b4e13594a6859309ac8c042c184d6229a142c285000d0a3e147800685270a4c003428b8516001a060c0c1000d0a1e143800685070a0c003425f84be001a15ec6b7000d0abe17b8006854b0b9c003429984d61b02144c26b0d8509a613582688393072400342718d72001a131c3e5022d098605e84b8808750cc48985530085091eaff8a6c842b0ba404a420f8716058a106c2d507520fea095c12b071507be63c836915f5000e45a80028397063cb0b41b1875a2baa0d5c08b0322001a04ed443013906461528f431d9609ec78840818ad62bba008c011010102ce00880b2830f00440c340df8022037a0c5c011067506160088c4c82df00443504163802233da0a7c0110355052e00888d0827f004432e413d8022287209dc0110ce504b60088528822f004408b41158022052a087c011240103f6008920e817300448ae409980224592048c0110c1d00960088024810f15b49e180191919020e65b801f196216cc04187b105de0454657408380262bc200fc0130116001c005859d2ace4e8400f8083010e32bc0488b291ac2197c36086ab0e7a02646ab850b2a7202e417e804f01fa20c488190cf21ea422422c82791caa073c7ee40fd8116001c87d910d01fa45a4a33961e8173358404580070d0e300c1b182d32152103c8404099810e02446b08caf0e7a007c04580070d561674360955f174a170c041865f00262ca42919567001610fc2be8cef07b62ce43438749221902460438caf0106007c04580070d56048c65a87750ea61cf41a38638810f020c00f8087173a007c041808b000e1ab4043809910be10a42769567274216740098091167602e46b5850b0d8243aa05cc4290aca13b404580070d5a249c2308469029e30540278f308123022c00386ad013221bc927842909da022c00386ad0121026643389468123559c9d0859d01161b04875850b197d021e663801f0106557c2e582630cbe13b404580070d5a557c2e58753006e1dd447f816f0d8e16545d34083aace327caaf956716ce172c01b9567195101ee24984ff08521acc9934043820245b200fc59d046d004e00f836d0025007e021801f17a9010e0088043003e0534045800700260d3c007869d17a61aac5e787490e7a50ac08f959d0d0e104c598910c8087004409e801f0026003c6268369069e022c0038043227a187403d8be1179e1cf43d58ebe80f71a4460a8c0d24362d22021c4bb0121008e1d68bc480270044043812b001e4b6c04c8cdf003e022c003801301061f0c03d857905de106c05c8023092a218c30f87110f5617da011c09905de10443e1854f00f604fc043800f025a04ac0118345019e0abc0324023801e022c011804281730264177841b0f8615e43ce4099831a021e0b281070132002c17f80868133003c0b282d70116257c9d18cdf003e001c048c375178a2f2c45c8bc8804702e40114087802215e498b87c302124bf200fc2ef003d018613f80611c6a07d47094061841a07dc7fe405b80b63f54139904080b709fc13b8f94808b0114107896c808b3df41018fb4803f011400f8308808b07c400f80450d0e0244ab3808b231e02643ce8417055e016a022c1f10116011405e9182808b004404c8061001e0da400f808b015a082c03d80870212206c8ae804512560e5c9c040fd81fa3f1c66b906681fb03f413c827f210103f67ea827d1f51026600f81f101164654360801c80c307c4045804300c1018e045872880c30184208801f03e2022c031801d015a0a442fa85fd0d060eda031c08b003e1b02030c01f03e2022c48682e2803f07c4181801f0b160da492d806307b6106403095a50e02063414481652af60b1a030c08b003e0da40f883030086405a00fc01f0606022c003809900c2018c00e88d7080a1c2c37e82c701fa082a069c72b24d502660f880958116465200fc1f101164654030801f07ae025415881f100c6034c18184170e22043c04c951081a70c0c20b808b04c2001a04ac0610606007c03183d7082e003c0458007012a1c2c1304095802202b40f888a91b66058c03d8091010e55ec93d8185008a0c54164864f0db61b641dd4063860607c40458043042901861da801e808b00440b08d84803f) (ReplayFast.packedGroup 6 0x1cc04780910db6036414f8073068e12c400581df031a38a413f8e2283bf41ac13f9086831b07dc01586df2a0a206440485e72c41045636d80d9053e081c0398347011e142440d84b10dbe04546ff8fad009a190c7d8879b0e163eac34586d5103222f40f882010f5a3e7c12c81de822b1b6c06c829f040e01cc1a3808f01ca0ad4258800b0dbe04547018fcb03fa20643458fc90e163f3208ac27d0a12002c2e580910e4a3f04703879b07de03c44ba40918d32189c144408f80e6081c14f82b10a12002c0478091022a3df47bc827d1f061c2c4894115801604547f4827f1fe21c2c7f94115801609e413d90050e164022048cfef1f0209e4801408f8a121b6c14f8073040e039415880d90016172c32c8723068e091445491ff022a02440478457164a2d0208ac6590016091445491ff0122023c22b8bf48123196445482451bf63de422e882e811f023c21a8fea811f09e421a900080e7023c0398207053e0ac406c808b0a12206c1b98241048619fc060935e811f01cc12f829f0db614240dc818d01221d7c07182b5056206e428486db053e097c039818d0122030405881b9011e0454189418d88920632048c13f012219ec391418d8cea079a039c25d053e0ac415a80e30db608ac2f285090e46002c0dc80c10b764dbc05c85dd00e6064c67a818c8457022c12e80e500b2081c14f82b1056a036407186db0a1208ac2f287228457022c1b885090bca08bc115844f10364b7c4ae8ff71f6e38c484f9055213a03c4185422b8a1255ec0608439045508be2f285090cf218acabd822b9036022c1b8895d1f6e49e4718909f213a426c6c1853c840f03646e341a389a2133c2a793fc80bb02a402e8024833f19d4acd41959af635e42d5418d8aa254ea0aec2071c4d0526109814904223e7a0a4c217042504de36d8978820709c4329813e810f13d411b405386f215442a9885880330f048f24005800a002c66680050016006464b805302aa2dba029c0050016006464b84bb010e31d41358ccf078e040c643877b00a5040e002800b0032325c0c58a6f032a029e16a819e810f00140058019192e12ec57b83a7029233341b08ccf250e321c1f1913080a700140058019192e0e9c9038cce80330014005808b199a333c3ba83b506621a6c64388f523f6122c6584005800a029c64d80a7000a32741d3877502b900161da813701160e9c00c800519aa15b4a4386b3196d001600c8137000a54240294019874e322c64687752c1a4782002c13709760f740028c8b19aa31e43518afa800b04dc04583a7003232343ba80050205006609b808b010e04dc1ee856d011616cc46c961100310576ade8c94826f029c63e8c9b0ada029c1d395ad0465047625d8aed11824c0464784e7098d02ae08e8024814f068c0ae80ab014e0f2466a40a7814e065405585b3034605741f583a7198e158c899922110a608bc44a834f059a0b3c5398d3f17aa04dc0c69394826f0d3c57d83b12af20f840628bb9265d029e05581a302ba0fac1d387191916331c3bc8175078216cc2b1913309be521c11988951a7e20d426491f9070e0e2405381372c8246a4a8741db99aa331ca838c8a8347068c25d80ab07d6002c1d38719033226e44de8afb191633543d08b7b198e55dc1e192210bda480ca439265112a22641ae8961059a1ce43a086a50a861d6c90b88610f2a1b1c372868b03b64cec30d872109d619fc65441a38156335425d80ab074e2bec4bb920d18f102ae0d19577112e47ec11583a7034602ac64288fd191908ae34683a7047e4a1c66440ab874e08fc2b680ab032a0b541fd958f1091068e055823f045612ec12b8aeb0346065212bc22b09760e9c2b68dcf046502ae11f83eb074e02ac12b815d00fe298c1e0922114d9095e0c580ab0ada0e9c5318eb5046502ae055815502ba29d425d823f07d6002c12d40ab847e0fac00580ab02aa057425d825704b7499c5bb887484af05540ae84bb074e287c4bb80fba4b22982055c23f074e03ec12b84bb02ba565405540fb847e0e9c4bb89e3250e0574634814901f644c212bc23f074e4a1c575423f845612ec1b08afd047e2bac1e1889e847f08ac25d83eb241a0ec2115c15502b9001617c80048333158c2b78af482bb002c1d38b6f16e62a3c5ba808d8ada096a029c00b16de2dd40298b75011a002c5b783b516c61de42d983a706d205040098b6d1462158c5b9822b074623b408f923502d217542bd84f916cd02360468b6516c2002c5b78b750eba0f1c5b6856324c90236046800b16de2db42b183b516c62a3c00c408d96d2022c5b28b61011a225418e8b74811b02fc0058b6f270a28c2029cb730ada002c1d38753011a1e8402987752776227c0818895113222841e486a5242e228c4258ab5166e4d6cadb83fb0d8e196437482cd0e42076a06bcab516c6122c47188ed242e48d49a39319077a0aa4a52408d876a022c2b683a7011a2d8ca4386b316d102361da808b074e16cc3ba88e702061acc64040538ea615b42de800b074e265c4c98b6515da1e842d98775026601fc0ae87b12ada369411f81030702225444c8c6b01ae1cd439d9217110a491c79c935b011a44b42c3868b111a078440480531de5035e5bb80d7074e06640458367081611bc04a8edb04da09ec1948f0a83332d94576899118f9035e5bb83b506f2))))) (q (q (q (ReplayFast.packedGroup 6 0x311a00cc3af05aa41bc176891d141500462e5809b002200640298059049a01cc3ba825d1b6a0ebc35988eb103a022401b8a3105aa0a02044c77504ba36d4477884b01120d0c5394089954a16145d54059811201642e5809b006e004400c8b6c81130164008817d0b76002c909808880b301641e48053002205f404d808f10364dbc1fb84d50a1232a4539811f198e32fca25957d10f5023e02c83c900a60fac00880190136002c05083e1123e22bc53987730efa1e5c15280a906f2258404782db20a902a615281e101b20d3409f81c9003902860298a7300b231e457d841d26de32a202cc01100322dca029c00b0b76004405e8515262e153c0be8193017e05ec097811900a601cc1d285a50b2e42cc37e81b280a716ec008817d0016064c28a80bd02f604bc08c93170a9602fc1f585c505e6014c1f0834107620162029c3eb065e014c1b9405980160e748a286d7092a24ba017c0370ea6399c9704019a5ca0022008c0fd0136004402c85cb013600dcab98b6c8023004428a93170a9e002cab393a1013600645c58b9f175e0eac9f1888b17550066005809b00221454ab393a100320eac2dc81750ef617045258f3d1b2a3cfc24e88888033344468384291e7a0c6405f40118022026c0548c8b0142026c008802f01520eac41c830707d6006440a834f001e4d74471877b1b6a2becae580070e9d028604d8011014202a62e58037156a0d8419c80598b9600dc5b1402f813600441f583e900b2002c2e583b106e6424c8ce80371cd5004604d83eb0b96206c9b7817b0e0a1c5c284871d001200bc008805907d21d2407a8f4e802315e41b580d1001e004405680a9106500be01787490016172c07a91711e8d03d65478eb5006e054c645402f80160fac01783e906e20cba017c5790b9600bc5478037191639ac00c402f8e92002c2e285cb1e6e3d1c78f8da11ed2467401780371de20eac0ff8be4813703d49b7817b00121d242bc8caf07d617140638115023e0fdc0be95191e9e168c266814101a2059c0b4803501360cdc7774115811232d207ac0f501fb098400440f596d232bc1e48cb52aa25582070c5090db6068a050cb7300134dbc0048ca900120144077936f1946099408f873d133a159c338887f11aa23a42d49139011234249068cec81134e740d783ed289d002602880ef04ca022405080090976047c01e800f01fa045c06283bd273a32dc27780f515f90026050808904ca00f49b780fd0012206c28480e08013099401e80fd018a0284044811f26de039400440fd801e05dc89f946302c50386007803d023e03140958009801203f465a40a181e2002c05080bb015202b41af87110e3a06ca050c08900a203bc0508571077a1594132811f1d6a057c43d867110fe485c46a88e9227229cc9ce85a914fe483453d40a1811203c40288265007a4dbc00587170a121c4438e80a1003a06e409e816281432a9c132803d0b76002c0da811702c6497415d80e100120dcc75a8749076209241108e37147a29342298a1a811329b4663805101de099408f936f001602240048af51b160d8403681510fd21f443f19217075632bc27780a101ea0fbc062931f25c6344a078c05101de099408f936f02ee16ec2ef85e1286e53a42a984d522da069406283bd01e204545368caf02de03d45958a0d024621bc439886711f2455498f935281eb01b41b080f482df04549b78ca2822b03c402880ef022a05dc2dd85df0aa60694132811f26de0ef44ce939d10fe23a4346914e822b03c4132803d26de10dca3e85bb02ee177c2a981a5077a099408f939d196d03c62dd936f286e014407785bb29d2177c2a9916d018a03c400485e109aa1584132811f0016048c08a8d3d16423504249816f0fca507c256416f90ce19c4255847d0f0a3d2208ac115153e27fc552411581fa531c59340fda89621ec4368a0d165a01b452d40f194da2ccc6a48caf1422358a028c5bb0016022c3cd891900a103be64d8265023e3254077939d077a003c08b40ef9a4e4dbc132803d14ca325421b873d01de348c27784291a5a14243a490ec81df32549b784d71a4503662ff85f305da0792065c00b0cdd03266c080c91f1a09fc81640c984e609dc7de40b39c8639643c28e56816303bc78b8e6f01d637ba039c5090db601cc06540919f320dcc125408f95922f545e5803b16790116a658045011e018410282191ef5023e03094cb1c02080c6fd40738a120ac414f82071036023c03a807303e20de40e240758b7658e2039c6db01b20a7c10380730b7602441a38075011e14246f7881b01ca0ac415a80b1001606e405986750cf609040b780c90736132c16080fd06e503262dd85a7111d02ce284881b0b962b3c0598a2d006e293203ac5c500ea21f42cf85a5064902ce284881b0016172c48e8a4101663f041e4803717e10246047850910360a7c039820701ca0ac406c85cb27fe07ec3cd8347048a47fc6f78091123a2b3c01b8a56811f142440d86db053e01cc10380e505620364005808f0e464ffc34c879b068e091445491ff01220a2431880c905aa03c41d78d7e81e32fec5a08bf911e22b32064cbe909de2faa048ca3f143628b45268a4f03a627da047c08f00e6036436d800b068e04540c6827904f607cc0488e3f219a03c40268b11005620343df8077089e1164064418d822a) (ReplayFast.packedGroup 6 0x335457e8cc109ce10b42ea8895113221b4451924700d2323410682a5196e0e348b386c70a8a150c30986550ede2f5c03386590122078414282c280d300242ea88a10faa00bc0bb92f7018a0014a5f8010807312ec0048199005e05dc97b80c50dbe0014034801100724e1444a889910da485c45180731916320c4c78aeb13161d4c3b7876d141a0e348b3863d0d9e151430982cb190901ce2d884f307865594a568cbf0a86459a01cc005005e01a400884bb0012066401c8895242e3204ab28cb480d312ec0048199005e05dc97b80c505aa08c40ce80399e4a1752017c3eb001200bc01c806918f631e42b6808107922d8425d83b1010a01cc638408580d231ec04083c916c212ec57483eb07620ef401c80092296039463681a9026210aa040c06918f231ec44f800880d300bc01c82d5001201a40538cd516ea15b40704069805e00e416a83eb001212ec1d8819900d2335457e93ed1956452c660807389ce06742ea4069878e0fe44218849242e48d4a2e9214807300240188a730ada01a2017c009006202040178073027a00e40428cb701b22dd49c29575078a04e41808894810b00e40398009005e0f1c08a889f16e500e6004803100e612ec0cc85d51132228c017813d112a20ac90b92471142212c0498ad70cb20a945bb8085000a003c0868cb715fa00e442d80f317ae019c1df80c104ce092c0cf8c8d03c607240c3410d83321c6a049ccd501262bea042c4bb077a0f941a8808519164af466a408581e64af40428aea81e72f5c0e08afc80e700bc0408009006201cc53981711462452c53584d914d101ce00484f309ce32dc65a8cad26fa452c5b4402f801200c453093fb18f231ec0188a6101020a941f580090b96001400796092c061e846348897113e16cc407877502aa05f412e8867077a1b1c5b08c6f058e0e1417281370efa31c409d8493005e1c84039831481030fac00485cb00620014079810d0102298463d8c7918e21d4c2b687a124ca1dd428c802f18dd04360048031252102060188081001103ce0048031252203cc09e8a6081e700240798659021a4e1444c88a3022631ec63c87530ada58443b44113801200c49488080821b32dc65a8c6f078e0d543d940f38db60a9400485cb07d603cc26a87a10e4d03ce1528009006216cc2e98895242e020463d8c792aca055444f8c6916c20ef412e8136810304f40898081021a12ec07941138226335409284bb02aa2a3a09eca7514e605c4b0184c1146204ae25d8a1e822b4df49918bf6822731ec6558afd0b660d4c089410d9c2a22549c295b1193d03ce5b08b67078e1f7a06ccc7b16ea33041e28f2881030f1c3ae94a1160a020203ecf491ee209fc76d406994ea1c6c530401187ce05dc007837d061e03040a5400980120dd4018800900220fac3d08ccd14de333c00284bb15ee0d8419c8c8707ca01f412e82a500d204dc65d40698012333c01884bb15ee0d8419c8c8707ca00141be81830efa01a40628cb1054a05dc1c284d5001e12c428c813b0f9e1b1c39086a5013a330a03ec3eb01b1004600483750012333c3ba83eb0f42004465d8ccd006229bc00284bb15ee0d8419c8c8707ca01f465840d985aa0ebc84c80f320dd01f626e802f21b50046004807d0976004457b407d80120dd2008c009199a333c1b080110672321a008c00905f622c45b74009806200440048054806301f4018818b01b22bec5b98cd500220f24666958b2a62076447d88ed196a1e54aea86c7112a56cc0628db50675036606c85990316045206cc3eb0b9600143d080d880fb062c1f5800f02f601f41ba807f16da2da4086818516cd0436547877080fb0bcc0078cc7196a01f45ea8185274232a4214817280fb05ec0c5800f030a0dd45b985b3196a33546638ca9264a158c08f930d21ba31e2018c18b025605ec0188b7303b63332018c18b0256003c0bd807d2b2a04342cc956516de2db447d85af246a00c426a839516d2259c5b3412b8256062c03ecb7507d601f2095c18b002204340958af716de23cc666412b821a062caca812b156a062c3bd8b730c920ea405f412baa12043208acb7500222dba086c3eb03162d8c03f8c8a81fb512c434894681eb064c01e82fc819b0d9c06640e1878a04e48b094d281b33d241d780be81a316c452340a982660f241fc92851086211c2c69217248e47c43c940a183e212f204ec5b70b05026e37f94e6811f022c17340898066481202ec1b700b901ce01f829680b30a44045405385e60272017c34309ba0a9486383ef20fd00665368a250852288a008c0190022498c53980112a6a006457d8019002216ec9378ca9005e01642a385370a8632d41e48dd509de014c3f98cc710c20f5202cc02f0792004493185bb24de00646549535263a23e447d887323be32d45398dbf15f6014e01783c900220064abc80c501c232fa017c01124c603c45b980198022498c07895350b9600643a382471461006600895350b96006401b8dd311ee23ec92391df088e2bc200cc01124c603c4a9a8019156a004493180f1005e0d84086402f8022498c078919c8033002c00892632a6a03c42dd926f00320a941f5825d00a62ad41b0800f005e0ef41e383ef123e2d8482f877d01520de2017c01124c603c4a9a8ab516d20d842ba87750b9600ba029d53500164e848618b6d11fa)) (q (ReplayFast.packedGroup 6 0x34c994804500460b5c7a14057834e099401e836c806300c400f808b080e0bfc02985bb05d2007c045801305320d3c0058057068e03d417e80ad053605f40338269265201145eb8b3d178a23cc56440578116004c14c80ca80a7045c1324031806201460458013053100c61a7808b0016105414e83b88027002c3cd80131ac9006602d8d5c80271d2402788cd0f36002c2ce805100ea10bc4898d39003200c417884d5009e022c0918013016601bc0368229159e2b4439e807a8027013c352870d002601bc1148acf0e7a4efa009c08b082e0ef4027834f1c860eb403c801305a2199471340138796004a018c0190b3a1e6c0278d39085e01d4028834f119a022c00582f1082e0ef40298e43075a1fe40184053882e0ef448e82292ac201e40188bfb0fc22c8a018cb83160e340c5f18d0500d6056200cc8cd009e1d242ce8075085e1e6c69c891309aa0144536803100a61a94386805714da070c332839f14da01c45228a250032124c21f85b51139014e3cd88cd009e1d242ce805100ea10bc53680311a72002c02986650e7a02cc038821e80a7022c3cd88cd0e921674028842f009e34e4536803100a6015e1a7809d152d014e02986b31515014e00586b3144a01c405940318b96290c01b8a2c80272b4c5a180571809004634c86330511002600480110062014c009800901160014034401b803600340614069836601a413c826f092a3b0a034cef504e61254762405380120bc4002801300120604045403185e20022009c00905e20024029804f011606f4004808b002600be002819080270024029804f006200bc034800900a6013c04582d300e61c4c38580130012022c0748347041501ce004808b0d32034c3fc800880a70024178805280d32f4459e8bc317ae4df45ea4067806a00f40b240538012022c0028053000a00240d580090d32018c00480050821014e056803f007325ac17b403180620022017c00907ba002400883750012001401782f1287900be004800505e20f6c208800903320d3c027802f17ae2f543a993bb1132228c2f1402f8012013c1788013011603a400282d11e4206f40c88ec50e160d2c10581f925be07a476f400980123244004802f193643440048c97002603a4077402f805e172c3d0402f802603a4004802f192e03c42dd953519222d949378aed191e01b427780391926015c64d40398b7649bca9a85090db637bca3f81a2805f002464e80090b6600bc5b2801301d24f7c63e80391926139c0cb959117ee1b1c44b8c6b10ce01a40738c908073004c004803909e6324201cc009005e2d942d9877500724f7c63e9591112e219c64880532b0a12442d2903705c9014e0048c9527422f347ad40398012004c9ef8c7d077a0f847948c6b19262fdc99b86db09aa13e4062916b191d00be0048073002616cc08e889723f600bc35280670f0d00be00980090b66047444c88a3112a485c0bb84bb005e2bb42b780091936014c01c872080e700243ba8c9c80cf002475740538012326c32c8c9d0ea63abc3b4403980121b1c9a68c9c805f22843ea8899248e0024576856f00260b341768bc700d60484635873125ee324c06280f88027004c0178009001e0bcc01c8c97193615b403f8b651b124b9406a94890b6656bc63e84d5193a0ef4a564039805e0bcc0098009001e145464d807f01aa2d92009c02f06060014009841b009e00149598303011606f446b952d0355004eaaf80390b3a004c04583750b66019c0298afd15f62bac0d88f6f08be5812033c01301162dcc5ba80d716d1014e01c859d06ea16cc04587b1112e47ec0298c8d091632da029c59d06ea16cc3d8889723f600e404593df191632043358c848073004c66f8b770642013c029834f07ae00142ce955f06ea16cc0cc837b0116002401c807301061acc040806715fa027457a4081927224d45ba94a516d61d4c407944109423a5c36886cf0c2a0f4a033c3030116003c29d8067017a06f406793a9032101ce1ba808b196a07bc65f95d509b2124c44b8867206d00e60098b7706420d3c002955f02fa0514a13830f023e0e843b9803900e62dcc95381ee80e7022cad5808280732db49538af4805f00bc518800914ca00c61ee84bb000a0bc45bb88c8805f002453282f1011600140088a6f0b6629cc53a856d0ea600bc50f93df113e4df49dd8a63077a298444c8411019a228c1a78a3b0a761dbc0de8211042e3b12017c005005e50f4530402fa6fa29ca008c2f1000a1e6c217841b082e0f6c5bb4009801200e401885b314ea0044531881114e5004601c803114d229cc018803914ea1dd4004802f000a05544408a31112e47ec6da801080d30f8419d831103d253ca01cc039005e00240348b7319aa0cac1e494b7244a48bc65f8175191632d49c288952b660f84152825d2c4d01a60348009007205545ba8a8f113e0fb404640698072002403480730ada05545ba8a8f083d01ce5b98cd506562f541e488e080d301a400485cb07d600bc1b5887480d300242e583eb0f4200e400287fd1e920ebc1d5806910ea0de415789ef228a467416c89e3191501a64b082af276500e601783eb0012172c00284bb007201a44b087a107ce0bb4a30907480d300e401783eb0012172c00283f107e60f9c3d090b8807300bc398802f02ee4bdc06283e709760fac00481990072) (ReplayFast.packedGroup 6 0x15b438d8c6c80ff000403f8b6700021e84ae681771e7217a41b940b595de3294ab2960911ee228c3a991e3016a56da0b4c8df19410186060806082cf00040b2c7a700d1053e0bb814e815702e4055409982fa02620b1c001192d056e0008c6a824302ec07280c102c50256000836e80af525c22040018002015a045c0090f39015e04a808b00ae01f206bc0d7017902560ad8094816f1b4c05b40d781ae1b84090415b80020ba40ad4005800a05fa0afc00527c901be002806e8063001401840b3800a02ca00cc0050031056e002835882b300140c14153800a52aa0a8c00506f9052e0028384829300145464145800a2ffa0a0c0050c51049e0028126827b0014457408f800a023a09dc00505c504e600289a6826f00148534099800a026209ac0051c7104c6002902e825b00148314129800a3cf2092c0052181048e0028e4082430014869411d800a3a3a08bc005216904560029096822700147a2410f800a401a086c0051f9504260028fc28203001476540f9800a380a00ec005003903d60028ee481e7001470740f1800a3c42077c0051bd1039e0028efa81c300146ec40df800a39a206cc005218d035e00290ca81ab0014837402381aa008c71440d584ee09f470c40d3800a247a067c0051e7d03360028d3a8197043cad140c980021e7a05ec0051e8501de00288d6809b00147a0401f800a087424a801f1e223d047a1802d8dde028200fc005007e007c24a830d03e204a410e80e9009a3c5478c8f1b017a04040848e651bc61294025802d009201dc76f87c10566224c2208f1c817b3c5c37680a0809b001401f801f092a0c340f88129043a09f47ab8f65009a3d7405ac6f30141013613e80e9020204247398df3009a111405a82b31ed902de00281b280fb001403e40a7800a19ba033c149014d015602a9111221e1b948424055abc2422c37086ef2119013e92e83eb010a02842e5805500ce00dc55a8b37016e013c25340b78aea1d4c05080092ace2d1c5b3876f09da4e848bf88a31ea611fc42e406781420fac2e5925d00aa021457d8b730792019c2539567195213b466393a108523d2c7a983e10a16322c0b6822c80cf0fac0428afb0142013e16f80a1009e497400483eb0f3e172c02a85bb0142019c5b9875308c62d9c2ed8d690459019e050814d01d2172c9a88037033602a43638cbf29ba45d2027d25d029a0b7c4b08361166e013c1f08cd507920e3c0339075075e0b82033c6df0ea9013e92e814d166e0d840b58c8a8073554465a400b810a022c01c91ad0002015c005807c807300040058039011606f417483588073015c000804f0b76002ca7481270e9218ec0048038809f16eca0b93a080730004a0b808b00161714343804f00ce00e433740b59dda09f476f405980021e9a01cc5f500b202d405b83991a2e16aa011c26f1c39000600080050116008c02b8191007e02b401c803f0116013c18640a79c663884700404d809a116c016872d00ed02860048236813f1c8c0ea8236813b14740108f6281270024182409187562f12046c6230c4a43ca042c0092589020e06f87b900490206002819280f7037c4c340319ada00c413f82731c3901e60db81eb025901d61e383c5169501ce015950a80e30eac63f406f8d3e1a4c00e4069800a3d22033c4150002104200bc067002e227c53940678b12287a031c0010399018605d802480b700144a84057811601460048298808b08643f54027800a007a011c001000a022c00fc0690301004e26a802122d604d2000c2f1046e022c35580450002008c17482ef05e2103c045801f05323cd47768013004e07d40e78ed4808b000401182e905de0bc4203840f011608dc02886ab09aa29b402285b7149a293c0e985670eea20fc3c386e705290146178823701161aac17882370002008c174840f00a213ec27a868717ea004c369821a80a3000426a936c808b29b40228051013a29d2028c5bb0bba15dc2bc868710ee028404f8e32808b01142dd85dd0af246241ab8a2a808b29b42db86610ace1cf441f8a74803f245411b8bfd09ea2922000c01f042a0002009c0131e69009e79a8eed040237ca009ceed04063d92000c04500460bbc207840d011600041a3815b00c23b2476082011bb9000600082e905e2004caf58c1280270bbc045840f080e011400082e9053e069c30e95570082009c1508023059a004c2b686ab1daa3bb47398f6d1eae0cfc30b950a802730043569557068e3cd4033803d278e2b52000c02305e2101c207808b07d608dc02880130d563b547768f351e9a0c9c000836480a30bc4022802305d20bbc045805100ae4db43434057868e1cfa028c04500460ba417782f1081e103404585d704364ca407a817d117d01162068344806337f413b8e068047103400f829b01160854337401f85e2018a009c0130116002c018804500a2103c14c801f046e032417e85bb007a51c4174802280a300c4009808b0016015c20a801f286600a448980510a9e146c02d80c880af013c02284030026022c00f802900ae01c4150806e80e3004c045801f122600a428d804f2866153c022840300ae16ec005893f018600f40c985a709a60a7c037c6870016172c3448fd880c70a64045405b80c60adc15a8496808b004c045800b008900c6009808b001600c4022c2990321008e01a82990536))) (q (q (ReplayFast.packedGroup 6 0xc00f831f0c1217f400e805b017e030409f86950d2e01bc163808f039614ac0248017136602c200fc01f005e007200ac0150a5653cc2e3919a803f016c06080bb0c1217f4302801d027e1a5c037808102f202e400f80590049007e02d80c1017e000c005801f00ba2ddc00b82410366009c787401f8016016c05f80170c1217f4302801d027e001c001806f058a05240f195df012a007c048818c805300d46d780b8800f016c00e802f000d009606080bf01060272003c5fd0c1218142fa80990006447c1844003803a00c4598806f0c120a6405d80c1000e000c16282c703d2078419e8061017202ac065802480071824018801d0532030403780031b5e149ca5780b9005e4662001c031003a0a640608b310052182434a869700de4964022806100f6017402f804d1bde3c0478b8f5f1da23ba410480030ff606fa026cbc1004215dc4aa4045802a14ac0bc94f30b8e00fa018c01d00b60af2014c01d00520af43888076805300740378b31009a00c4162804501c6147428d80c90051011659895230c120a6434a8697018202e401f40318c12007414c80c101762cc4a91869700de07840228030809b182400e8299000e030405d8b31002e0c8434a869700de15542958061010654a40f48daf00ca031402680a103d20b0c1de82df00a501362d185931b6e36ac6e68dc5032a18940ee40458c121a5434b81e900ba02e4295803f805e16aa018c00701820b1416389b303d20cf400580ab004b025c012401f80ce0114109815d1c09006e02a80a080330d6c11b40058012059c0758019003e1b74002810b001200fc00d80310093002c0974031803e03ac00c86dd000a042c018803f06da030c05789b30b7606d41b180b9010100c6075801f00321b740028709006218cc1994031814a007a00cc01f009a0a9c00f804d0542006438181450c4e0cca00cc01f009a03ac0028709053203ac00f804d054202f40188019019a012408482750261013600f80df00ae0a7c0264057803e0a6c06f404d80ae024c0048299001202f411b80eb0d5a0132049c0f301c203e4075813500661894091801f00ae0014085809303e2542a02bc0df01d6007c02b809303e20894053813501f2048c07980330c4a0a7c07340a7803e015c0498225047607c406f80eb053a0a7c06780a701da0434092811d2236045408781170056012c193952103ad03b6080809303e2089414f80cf014e02f407a950518ba2022067c0cf002d039ea8580e081bf039c06f829881cf040405e827501cd037e075801f0e2a1c3c002404d825201343de80f4819f033c07680de81d7010402b82fd00a2051202bc01f05d6015a00fc0090532007a053c70d053102961508144804f028416e80ee804b003c053803d004a046400b80270da618dc0a480a50a8203ac73987851ced029678d87851e3d009e00b8111003a54a401380ff1bc639947868ef502a63b1401580a481ff03fc0758ded1bc205046ee80330c4a1ffa07fcdd71cbe082405080ef85be0632052c0a5038d029e05680a7017502de31f81f92945029e05b805a80af042c06780ff01be041c07780bf0012015c36e8101166202f40a282a10536044c07a868b0dc6351202bc0bf020e03bc07f80df0096042c06780e9000a01341648b3108ba029c08080bd054208440158057022504ae35481a081f7016486d40058912001402140538142068c0cd815f2b0605ca00bc17f1e5a28c40bf812b002e29d407d83c70eba2c140078a6f04c645da00bc0fb104e005c07d891b155a014c13283bd023e273c536401781f6005c53a41218d5604820dbc5770085005e4bb8016800300045ec41b3800220520d8c001051906be000880a83570004757403b800200ea0d4c00116fd069e0008942834b00044a040938002024a0d1c0011921068600089dc833f0004695419d800234a20cdc001192506660008d2c832f00046734193800234ba0c8c0011a6106360008bc6830f000467f4185800231f20c1c00119f50606000837882ff0004532417b800232520bac00115d905ce0008c9a82e300045c9416f80022e620b6c00116c905ae00083e882bf000464e414f80023402017c18f2a52002497391c3005e00042dd80090f4e028a017c001005e02fc14980090b76028464a8a6d05be1e8c790402f80a200042dd8009005e1e9c7b8402f85ae028200fc027005e007c6e34121875e02f205ac48900850216060832280ff03140a74043808632aa038c6a90179010e000804302fa01c42dd8081023e021405a86451946513c654407180fe02d2021c001001201c43cf85bb0bbe154c0b68177034a0ef48b6880b008617142a588a50a3606843c08d170d02466c0af82cd018a135409080f700d21f2caf1816a82bf00043cf80b502be01541a78d4f2ac2351a0b6c00100121e7c5b380b502aa05ac034412180e2002453e8001016a0eac48782370b76202c28d8a8b0d5202f414c812080e302d4038816482d702d41d58d0682cb0004004816481530b7c050406b86ba01ac0544169875a02f205ac001191d01fe654807f016a16648f78b66816b02d403f80a10002455c36f87a501ca1b7c6528ca10a3e224203fc07f016b05545b3407f80fe02d46528177014205ac5838a7d05be44ac240889519b24bdc39880c502d105ae0b59293018a536418b8ca082d7) (ReplayFast.packedGroup 6 0x16e404c893b112a485c44b91fb1132228c04580031136231c021804700ce02a412880c8808f16e40d281a702de02fc06291b88087019c02880b52bae1d9c857403382da00b60398024802b00545b980990b72003c0b9807301720066054803100c9005601c8b72801b00d400e400380f6003400180511ee1000e0068003011a3dc2001c003005a000c00c8f5b008e3b6c3a4800300320054790802500d602a40608043006606b4401880510ae224c02d805902c24bac02982271ed63ddc779863f01a5016e060802500b20584975805a80b3028c0bd40158006011c79080190e92009405480150356444a00cc631000202ac00c4015802a027c7ba91d101360afc00582450301011e3a4800d051e009424a9117010e02a40d5400d8e9201ba001c74900de3dc4034946f00060eac0d5400380b21a5434c8627003e011c007809500ea0cb418d800d03a201440468002805b3dc4790802d1ed501fe03f88ca81a710c439e866c8143002c658402b8056028200dc01b0141034629280a080ab0154050405f80be028202bc0570141005600a80a0819f04ac05040cd81fa0282065c0d10141032619f80a0818b11ec05040c388da028205fc7c7014102ee4cc80a080bb017405040b99216028205bcb9d0141016602c80a0816b16b40504047808e0282059d4cf014102c698d80a0815f552c05040aba9ea0282053d3cf014102969e980a0813f1ba4050409d89da028204cc4f10141025e27a80a0809b0284398804c80e702840398120811f028426a84fd09f613d403b8cb0802301a4790826f04fa3c2c0088f70810f423c06a87852115015636f805480bf1b7c28b40578dbe015a026c6df009900de02f803680f3056401b407581a600da039c6df053101c6184803680c7093c01b405d8dbe06ba02cc6df239d012e09e8036808f1b7c0ab4041a5c600da01fc17d006d00c61f28036805f0f8c01b402b8d5605a2013c37b233a05b200ecd8700b50026020926d0012000403b4009803a009c0048087002d009e004805900023d8a00cc7270031007e00492e6803b000400e9397011d0076318862b013d0006000801d0132007c064401d8132009ca19800080370eac038400180020a2c01580990062000400e82b90116006a00ec0250052026401f802b004a00bc00e402b8506000200ec05923a10006023802500ba00740008099006200bc0258009054e0aac0318059201600ac8728e931c8a112c7e84063808e0a4c025401d812e041437f801c80bb000404e802509aa109c02e82cd05c2002403180c5014a03dc3e687d110ce226cac88bfd168a302c46985b526a9018e21d80750132011c02e8009046e0274018802f0c2218c431a806301ae1edc3c280b31fbe3a7c8098073222901d604c805d001208dc0008031054610ec318805921c2439c37090e480bb011c025d529003900a6004804c8003059402380290002029c00e4001805200040238099006200bc00482ad054e0164015cf9b1c3e41147458fe50056012c05b4029800200a40048237013200c41498f031e0a1b847834029808e02640188003003a18c442a90271f36412c8de9044800301e41de837f006e04f409c813b02a2011c04c802702fa034c2d0877d0002007416382c31552010402e811b020500061de80d30b4a04f40a8809d004a026401482e10012013426980e501c601841878bc300ea000203cc37f006e0ef402380a7003a002402c8099005e0ab406985a502fa052c09c813b02a2011c18480bb0182046403c8ef31bf23b6c73c844b0669029e318823480f30a9c03c863100390296072804c813b002404c8031005e011c02c8f6b08a237e204cc04124d9025e262804c811f023c012406f80de01a204ac099006d005600a80b48127066495e81968123097401b401589f60052047c07701060024043c237010e13f4658408d80124d0a041c07b1ec501fe3e980f680f7002406440778b7606dc2ee406f8f0a3dda035c2dd014100862dd802080cb00e406080bb00fe4f5a01bc0a1006e0614645803900d500de0c280370dbe03246458c8d00de01a41d782df090201945c2925919b5019679086a9066900de36f80c900de01a401b82df075e05547908d1d00ca01da01bc6df0192061c0a78183006e01bc8958899248e225490b856f0dbe1aa47b88299030a01bc09982df1ba62824790807785c22f92010c1b7004101be57581850976322c035c15516c5019e35480a080cb0b6c03540218042177202fc26307ca04f202dc0e90be1015e0748ca680ab03a4290405381d2025a026c0e90a39005e11180168093142c00b40458216005a01cc18b002d008e01c81a2800b008c002401180220a1a021c619011900fe2828042806311d4021402f88ee010a014c4670085009e2398042804b02fc00b4015802a3932010c0430a22005a00fc50f0085005687f845b21dd004e28180428007097c00140078ae608f429840038c1201bc00a8029003a1a5402d8daf00c214ac34b8003000e17f4302813f017e00fc2e485c52a4606a4a57801302d603ea00ac05b017e18242fe8605003a04fc2fa801f0312063c01280210a5600542e4919a8043009c00f818f0c1217f4302801d00b602fc0c480c1017604fc34a869700de020c010851d1b31009e00e86970d2a007c2e2800b024e072a012c605000e)) (q (ReplayFast.packedGroup 5 0xc0398001000e005c166801b04aa094c03f80b0800f000c002807300ce00940548f1a8003000400885bb00b9000600c800f000a000c039800100220124054800b0852001c1d582930259001e00180110092002c0338007000a00442dd807300e1002e008800b15ea000c002800d002202a4664804f072631ca006c00d16d9003e02b802d000900360018005001a006c01b8010801b001400880390152023407883ab006d001e001811f019a004a002c15f000a05d400680150016058c001800d012e001c05d800f27d2225490b816d000e05dc8ab936b01ca024a00ac00b000e064c05d800f02e2546c0ce400f800616c424980b2801b00e4002800d0022172c0d8400d8006002c0074007800a000c00785cb006e002c0d84005800e007401b801d000e00e40a6801500260394036916d0aa603948b681470aba156c2ab81430026099401e85bb00721724006801f041e018406e80ad00a208e4002401f837606e40f680cf1c5a02f41c18e1c802b001c01c801d0b76017402b80150335007600392590006019c0458007003a058c00185b90ade0d240ad401d800600e404b806300620104014804b01b644140288084800f000c003807b001e000c2dd803b0bbe05c405b81b6800f001c00cc0110b7606dc03d85de802b000c3ba85b90042124c061886501a1001e0018007013a005402f8082802b001c00185bb00ba015c04e819f00ce0054249811f0b1e0642003c16d000e004c008c00f0005001e0038003013a022c00c801101050066001809d00aa020a003c5c70b7601740248191000601b42dd8133029a16d42148a5b000e0ddc08f8d971eb602042ec803f006a1d0c00e4013802601da001c019029a000c3a480c700463cda00ccaf10142172c0458749018e3dda00ac5bb004a0204028802b007d0046012804500a2004403e400f801e3334033808b00060054857801f001e470ca3590b0802b003c00a808f003100560078ccd001e005400cc03906e9005600a83610116000c00782f52492009c06c813707560062013c04d15810066560802f249100560b1800f801e00540bd85b9013224ec44b80672ab500560b9800f802a003c065889710ce02642dc806719aa4f34912401582aa003e001808b002a009c019800f007216e404c893b112e47ec03387870ee6226c463804300f1003e01380330b72026400a893b1136231c44b8003011600e402181ab0072003c04c8018806716e404c80151276225c8fd80670ef202bc0d58786804f16e404c80151276225c8fd8033004e029a019c5b90132005449d88991146225c8fd8895242e15b401980a516e900ce00a856d0066) (q (ReplayFast.packedGroup 1 0xb34039801700120034147801b0122019c76a8f0501124724005400d8006019c7ab4009800a000c0398067084e002425486c710ce2314058400b800a) (ReplayFast.packedGroup 0 0x180110002025c04e80208003000c0028001000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31646 : (runProg 6 (evenMask 217) (s31646,get4 s31646 0) p31646).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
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
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4437 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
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
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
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
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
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
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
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
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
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
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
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
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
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
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h62 h64 h70 h78 h80 h87 h90 h102 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s31646 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3493,Z7532,(R u1 Z3 1)⟩,⟨Z997,(R Z4636 u102 102),Z997,Z997⟩,⟨Z1655,(R (R Z5394 u102 102) u124 124),Z1655,Z1655⟩,⟨(R u113 Z2513 113),Z6783,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z175,Z3712,Z7678,Z175⟩,⟨(R Z1119 u6 6),Z4859,(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨Z1882,(R (R (R Z5600 u26 26) u90 90) u102 102),Z1882,Z1882⟩,⟨(R Z2675 u124 124),Z7079,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u70 Z383 70),Z3988,Z7837,(R u70 Z383 70)⟩,⟨Z1246,(R Z4996 u106 106),Z1246,Z1246⟩,⟨Z2074,(R Z5716 u127 127),Z2074,Z2074⟩,⟨Z2871,(R (R Z7326 u16 16) u80 80),Z2871,Z2871⟩⟩,⟨⟨(R u109 Z659 109),(R Z4368 u127 127),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1469,Z5258,Z1469,Z1469⟩,⟨(R u45 Z2300 45),(R (R Z6172 u16 16) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R (R Z3153 u126 126) u127 127),Z7406,(R (R Z3153 u126 126) u127 127),(R (R Z3153 u126 126) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3555,Z7573,(R u65 Z31 65)⟩,⟨Z1020,Z4740,Z1020,Z1020⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5436 u26 26) u90 90),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2530 49),Z6819,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z193,Z3764,Z7746,Z193⟩,⟨(R u87 Z1178 87),Z4884,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1949,(R (R Z5618 u26 26) u90 90),Z1949,Z1949⟩,⟨(R u113 Z2725 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z463,(R (R Z4070 u26 26) u90 90),Z463,Z463⟩,⟨Z1360,(R Z5026 u124 124),Z1360,Z1360⟩,⟨(R Z2101 u102 102),(R Z5758 u124 124),(R Z2101 u102 102),(R Z2101 u102 102)⟩,⟨Z2888,(R (R (R Z7342 u16 16) u64 64) u80 80),Z2888,Z2888⟩⟩,⟨⟨Z764,(R (R (R Z4440 u26 26) u90 90) u102 102),Z764,Z764⟩,⟨Z1515,(R Z5284 u127 127),Z1515,Z1515⟩,⟨(R u109 Z2323 109),(R (R Z6286 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R (R Z3313 u124 124) u126 126) u127 127),Z7425,(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3613,Z7623,(R u70 (R u65 Z68 65) 70)⟩,⟨Z1036,Z4790,Z1036,Z1036⟩,⟨Z1807,(R Z5461 u124 124),Z1807,Z1807⟩,⟨(R u49 Z2587 49),Z6853,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3825,Z7779,(R u78 (R u70 Z290 70) 78)⟩,⟨(R u87 Z1195 87),Z4932,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2022,(R (R (R Z5637 u26 26) u90 90) u127 127),Z2022,Z2022⟩,⟨(R (R Z2784 u102 102) u126 126),(R (R Z7293 u16 16) u80 80),(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩⟩,⟨⟨(R u107 Z548 107),Z4213,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1403,Z5199,Z1403,Z1403⟩,⟨(R u43 Z2221 43),(R Z5799 u124 124),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u62 Z2963 62),(R (R Z7365 u16 16) u80 80),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨(R Z905 u26 26),(R (R (R Z4465 u26 26) u90 90) u127 127),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1575,(R Z5324 u124 124),Z1575,Z1575⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6434,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3359,Z7453,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3654,Z7652,(R u65 Z128 65)⟩,⟨Z1076,(R (R Z4826 u26 26) u90 90),Z1076,Z1076⟩,⟨Z1859,(R (R Z5498 u106 106) u127 127),Z1859,Z1859⟩,⟨Z2646,(R (R Z7054 u16 16) u80 80),Z2646,Z2646⟩⟩,⟨⟨(R u87 Z343 87),Z3868,(R Z7811 u64 64),(R u87 Z343 87)⟩,⟨(R u87 Z1228 87),(R Z4958 u102 102),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2055,(R Z5660 u124 124),Z2055,Z2055⟩,⟨Z2841,(R (R Z7309 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨Z605,Z4296,Z605,Z605⟩,⟨Z1432,(R (R Z5235 u26 26) u90 90),Z1432,Z1432⟩,⟨Z2242,(R (R (R Z5836 u102 102) u124 124) u127 127),Z2242,Z2242⟩,⟨(R u107 Z3045 107),(R (R Z7386 u16 16) u80 80),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u87 Z967 87),Z4562,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u87 Z1609 87),(R Z5362 u127 127),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R Z2485 u80 80),(R (R Z6766 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3420,(R Z7488 u64 64),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3500,(R Z7538 u64 64),(R u65 Z19 65)⟩,⟨Z1001,(R Z4680 u106 106),Z1001,Z1001⟩,⟨Z1662,(R Z5402 u127 127),Z1662,Z1662⟩,⟨(R u113 Z2517 113),Z6790,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z181,Z3719,Z7683,Z181⟩,⟨(R u70 Z1129 70),(R Z4867 u127 127),(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨Z1886,(R (R Z5604 u26 26) u90 90),Z1886,Z1886⟩,⟨(R Z2680 u124 124),Z7102,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u70 Z392 70),(R (R Z4000 u26 26) u90 90),(R Z7842 u64 64),(R u70 Z392 70)⟩,⟨(R Z1275 u26 26),(R Z5004 u102 102),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2083,(R Z5724 u127 127),Z2083,Z2083⟩,⟨Z2876,(R (R Z7330 u16 16) u80 80),Z2876,Z2876⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (R Z4424 u26 26) u90 90),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1490,Z5263,Z1490,Z1490⟩,⟨(R u45 Z2309 45),(R (R Z6240 u16 16) u80 80),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R (R u62 Z3180 62) u64 64),Z7411,(R (R u62 Z3180 62) u64 64),(R (R u62 Z3180 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3561,Z7584,(R u1 Z37 1)⟩,⟨Z1024,(R Z4745 u106 106),Z1024,Z1024⟩,⟨Z1742,(R (R (R Z5440 u26 26) u90 90) u124 124),Z1742,Z1742⟩,⟨(R u113 Z2550 113),Z6825,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3773,Z7759,(R u70 (R u65 Z221 65) 70)⟩,⟨(R u87 Z1182 87),(R (R Z4893 u106 106) u127 127),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R Z1966 u6 6),(R (R (R Z5622 u26 26) u90 90) u124 124),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R u62 Z2748 62),(R (R Z7177 u16 16) u80 80),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z4088,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1383,(R (R Z5035 u102 102) u127 127),Z1383,Z1383⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5768 u106 106),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2892,(R (R Z7351 u16 16) u80 80),Z2892,Z2892⟩⟩,⟨⟨(R Z775 u80 80),(R (R (R Z4446 u26 26) u90 90) u106 106),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1521,Z5294,Z1521,Z1521⟩,⟨(R u109 Z2327 109),Z6296,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3317,Z7429,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z88,Z3618,(R Z7629 u64 64),Z88⟩,⟨Z1040,Z4794,Z1040,Z1040⟩,⟨(R u107 Z1827 107),Z5477,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2603 113),(R Z6868 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z323 u23 23),Z3830,Z7787,(R Z323 u23 23)⟩,⟨(R u87 Z1199 87),(R (R Z4939 u26 26) u90 90),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2038,(R (R (R (R Z5642 u26 26) u90 90) u106 106) u127 127),Z2038,Z2038⟩,⟨Z2789,(R (R Z7297 u16 16) u80 80),Z2789,Z2789⟩⟩,⟨⟨(R u107 Z557 107),(R Z4232 u106 106),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1410,(R Z5205 u124 124),Z1410,Z1410⟩,⟨(R u43 Z2225 43),(R (R Z5804 u106 106) u124 124),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R (R (R (R Z2995 u90 90) u106 106) u124 124) u126 126),(R (R (R Z7369 u16 16) u64 64) u80 80),(R (R (R (R Z2995 u90 90) u106 106) u124 124) u126 126),(R (R (R (R Z2995 u90 90) u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z922,Z4480,Z922,Z922⟩,⟨Z1582,(R (R Z5343 u26 26) u90 90),Z1582,Z1582⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6476,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3390,Z7457,Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z148,Z3675,Z7656,Z148⟩,⟨Z1093,(R (R (R Z4830 u26 26) u90 90) u102 102),Z1093,Z1093⟩,⟨Z1866,(R (R Z5587 u26 26) u90 90),Z1866,Z1866⟩,⟨Z2650,(R (R Z7059 u16 16) u80 80),Z2650,Z2650⟩⟩,⟨⟨Z353,Z3876,(R Z7817 u64 64),Z353⟩,⟨(R u87 Z1232 87),(R (R Z4979 u26 26) u90 90),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2059,(R Z5671 u127 127),Z2059,Z2059⟩,⟨Z2847,(R (R Z7314 u16 16) u80 80),Z2847,Z2847⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4318 u26 26) u90 90),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1445,(R (R (R Z5239 u26 26) u90 90) u102 102),Z1445,Z1445⟩,⟨(R u43 Z2246 43),(R Z5847 u124 124),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R Z3073 u64 64),(R (R Z7390 u16 16) u80 80),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u87 Z979 87),(R Z4580 u124 124),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R Z1621 u127 127),Z5373,(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u49 Z2492 49),(R (R Z6770 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3436,Z7503,Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3517,Z7558,(R u65 Z23 65)⟩,⟨Z1005,(R Z4700 u124 124),Z1005,Z1005⟩,⟨(R Z1672 u80 80),(R Z5409 u124 124),(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨Z2522,Z6801,Z2522,Z2522⟩⟩,⟨⟨Z185,Z3737,Z7723,Z185⟩,⟨Z1136,Z4871,Z1136,Z1136⟩,⟨Z1890,(R (R (R Z5609 u26 26) u90 90) u102 102),Z1890,Z1890⟩,⟨(R u49 Z2694 49),Z7150,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z406,Z4016,(R Z7847 u64 64),Z406⟩,⟨Z1293,(R Z5011 u127 127),Z1293,Z1293⟩,⟨Z2093,(R (R Z5740 u106 106) u124 124),Z2093,Z2093⟩,⟨Z2880,(R (R Z7334 u16 16) u80 80),Z2880,Z2880⟩⟩,⟨⟨(R u78 (R u70 Z717 70) 78),(R (R Z4428 u26 26) u90 90),(R u78 (R u70 Z717 70) 78),(R u78 (R u70 Z717 70) 78)⟩,⟨Z1497,(R Z5269 u102 102),Z1497,Z1497⟩,⟨(R u109 Z2313 109),(R (R Z6248 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3232 u64 64),Z7415,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3581,Z7599,(R u1 Z44 1)⟩,⟨Z1028,(R (R Z4771 u26 26) u90 90),Z1028,Z1028⟩,⟨Z1755,Z5447,Z1755,Z1755⟩,⟨(R u113 Z2554 113),Z6840,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3799,(R Z7768 u64 64),(R u65 Z232 65)⟩,⟨(R u87 Z1186 87),Z4921,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1996,(R (R (R Z5627 u26 26) u90 90) u102 102),Z1996,Z1996⟩,⟨(R u62 Z2752 62),(R (R Z7183 u16 16) u80 80),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z512,(R Z4112 u124 124),Z512,Z512⟩,⟨Z1389,(R Z5043 u106 106),Z1389,Z1389⟩,⟨Z2177,(R (R Z5776 u106 106) u124 124),Z2177,Z2177⟩,⟨(R u113 Z2928 113),(R (R Z7355 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4450 u26 26) u90 90),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1540 u14 14) u26 26),(R (R Z5302 u106 106) u127 127),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u45 Z2331 45),Z6330,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3326,(R Z7433 u64 64),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3633,Z7641,(R u1 Z100 1)⟩,⟨Z1051,(R (R Z4800 u26 26) u90 90),Z1051,Z1051⟩,⟨Z1838,(R Z5484 u102 102),Z1838,Z1838⟩,⟨(R u113 Z2614 113),Z6875,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z331,Z3854,(R Z7793 u64 64),Z331⟩,⟨Z1213,Z4945,Z1213,Z1213⟩,⟨Z2047,(R (R (R Z5647 u26 26) u90 90) u124 124),Z2047,Z2047⟩,⟨Z2804,(R (R Z7301 u16 16) u80 80),Z2804,Z2804⟩⟩,⟨⟨(R Z586 u16 16),(R Z4252 u127 127),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1418,Z5211,Z1418,Z1418⟩,⟨(R u107 Z2229 107),(R (R Z5815 u124 124) u127 127),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u43 Z3002 43),(R (R (R Z7376 u16 16) u64 64) u80 80),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R Z933 u90 90),Z4498,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1591,(R (R Z5347 u26 26) u90 90),Z1591,Z1591⟩,⟨(R (R Z2458 u16 16) u64 64),Z6552,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3395,(R Z7467 u64 64),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z161,Z3683,Z7663,Z161⟩,⟨Z1099,(R (R Z4834 u26 26) u90 90),Z1099,Z1099⟩,⟨Z1873,(R (R Z5591 u26 26) u90 90),Z1873,Z1873⟩,⟨Z2654,(R (R Z7063 u16 16) u80 80),Z2654,Z2654⟩⟩,⟨⟨Z372,Z3880,Z7823,Z372⟩,⟨(R u87 Z1236 87),(R (R (R Z4983 u26 26) u90 90) u102 102),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2063,(R Z5694 u106 106),Z2063,Z2063⟩,⟨Z2856,(R (R Z7318 u16 16) u80 80),Z2856,Z2856⟩⟩,⟨⟨(R u45 Z631 45),Z4328,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R (R Z1461 u90 90) u124 124),(R (R Z5243 u26 26) u90 90),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u43 Z2250 43),(R (R (R Z5861 u106 106) u124 124) u127 127),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z3078 u64 64),(R (R (R Z7394 u16 16) u64 64) u80 80),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z989,Z4604,Z989,Z989⟩,⟨Z1630,(R Z5379 u124 124),Z1630,Z1630⟩,⟨(R u49 Z2505 49),(R (R Z6774 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3462,Z7508,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3524,Z7568,(R u65 Z27 65)⟩,⟨Z1009,Z4734,Z1009,Z1009⟩,⟨(R Z1676 u80 80),(R (R Z5432 u26 26) u90 90),(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨(R u49 Z2526 49),Z6806,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z189,Z3760,(R Z7740 u64 64),Z189⟩,⟨Z1143,(R Z4876 u102 102),Z1143,Z1143⟩,⟨(R u109 Z1931 109),(R (R Z5613 u26 26) u90 90),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2714 113),Z7159,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4040 u124 124),(R Z7852 u64 64),(R u65 Z440 65)⟩,⟨(R Z1302 u90 90),(R Z5018 u124 124),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R Z2097 u102 102),(R Z5747 u124 124),(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨Z2884,(R (R Z7338 u16 16) u80 80),Z2884,Z2884⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4432 u26 26) u90 90),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1506,(R Z5276 u127 127),Z1506,Z1506⟩,⟨(R u109 Z2317 109),(R (R Z6270 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3237,Z7421,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3595,Z7608,(R u65 Z64 65)⟩,⟨Z1032,(R Z4783 u127 127),Z1032,Z1032⟩,⟨(R Z1780 u102 102),Z5455,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2558 113),Z6849,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),Z3817,(R Z7775 u64 64),(R u78 (R u70 Z275 70) 78)⟩,⟨(R u87 Z1190 87),Z4927,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2017,(R (R (R Z5632 u26 26) u90 90) u106 106),Z2017,Z2017⟩,⟨Z2773,(R Z7226 u64 64),Z2773,Z2773⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4203 u26 26) u90 90),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1394,(R Z5053 u127 127),Z1394,Z1394⟩,⟨(R u43 Z2214 43),(R Z5791 u102 102),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u62 Z2952 62),(R (R (R Z7361 u16 16) u64 64) u80 80),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4457 u26 26) u90 90) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u78 Z1559 78),(R Z5309 u127 127),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6356,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3339,Z7447,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3641,Z7647,(R u65 Z117 65)⟩,⟨Z1067,(R Z4805 u102 102),Z1067,Z1067⟩,⟨Z1850,Z5490,Z1850,Z1850⟩,⟨Z2628,(R Z6883 u64 64),Z2628,Z2628⟩⟩,⟨⟨(R u87 Z336 87),Z3861,Z7804,(R u87 Z336 87)⟩,⟨Z1217,(R (R Z4953 u26 26) u90 90),Z1217,Z1217⟩,⟨Z2051,Z5654,Z2051,Z2051⟩,⟨(R u87 Z2820 87),(R (R Z7305 u16 16) u80 80),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R Z590 u16 16),Z4275,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1422,(R Z5216 u106 106),Z1422,Z1422⟩,⟨(R u107 Z2238 107),(R (R (R Z5825 u102 102) u106 106) u124 124),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u43 Z3011 43),(R (R Z7381 u16 16) u80 80),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R Z958 u23 23),Z4554,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1601,Z5353,Z1601,Z1601⟩,⟨Z2478,Z6739,Z2478,Z2478⟩,⟨Z3413,(R Z7482 u64 64),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z165,Z3691,Z7673,Z165⟩,⟨Z1106,(R Z4846 u124 124),Z1106,Z1106⟩,⟨Z1877,(R (R (R Z5595 u26 26) u90 90) u124 124),Z1877,Z1877⟩,⟨Z2666,(R (R (R Z7067 u16 16) u64 64) u80 80),Z2666,Z2666⟩⟩,⟨⟨(R Z378 u16 16),Z3884,(R Z7832 u64 64),(R Z378 u16 16)⟩,⟨Z1241,(R (R Z4987 u26 26) u90 90),Z1241,Z1241⟩,⟨Z2067,(R (R Z5706 u124 124) u127 127),Z2067,Z2067⟩,⟨(R Z2866 u64 64),(R (R Z7322 u16 16) u80 80),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4348 u106 106),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R (R Z1465 u90 90) u124 124),Z5248,(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u107 Z2275 107),Z5982,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u62 (R u45 Z3115 45) 62),Z7399,(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨Z993,(R Z4624 u102 102),Z993,Z993⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5387 u124 124),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2509 113),(R (R (R Z6778 u16 16) u64 64) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3467,Z7525,Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3495,Z7534,(R u1 Z8 1)⟩,⟨Z998,(R (R Z4640 u102 102) u124 124),Z998,Z998⟩,⟨Z1656,(R (R Z5396 u102 102) u127 127),Z1656,Z1656⟩,⟨(R u113 Z2514 113),Z6784,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z176,Z3713,Z7679,Z176⟩,⟨(R u70 Z1124 70),(R Z4860 u102 102),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1883,(R (R Z5601 u26 26) u90 90),Z1883,Z1883⟩,⟨(R Z2676 u124 124),Z7089,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z386,Z3990,Z7838,Z386⟩,⟨Z1247,Z4997,Z1247,Z1247⟩,⟨Z2080,(R Z5717 u102 102),Z2080,Z2080⟩,⟨Z2873,(R (R Z7327 u16 16) u80 80),Z2873,Z2873⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4421 u26 26) u90 90),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1471,Z5259,Z1471,Z1471⟩,⟨(R u45 Z2301 45),(R (R Z6234 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u62 Z3175 62),Z7407,(R u62 Z3175 62),(R u62 Z3175 62)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3557,Z7574,(R u65 Z32 65)⟩,⟨Z1021,Z4742,Z1021,Z1021⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R (R Z5437 u26 26) u90 90) u106 106),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2531 49),Z6820,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z194,Z3765,Z7749,Z194⟩,⟨(R u87 Z1179 87),Z4885,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1955,(R (R (R Z5619 u26 26) u90 90) u106 106),Z1955,Z1955⟩,⟨(R u113 Z2726 113),(R (R Z7174 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z474,(R (R Z4072 u26 26) u90 90),Z474,Z474⟩,⟨Z1361,(R Z5028 u127 127),Z1361,Z1361⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5760 u127 127),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2889,(R (R Z7348 u16 16) u80 80),Z2889,Z2889⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4442 u26 26) u90 90),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1516,(R (R Z5289 u102 102) u124 124),Z1516,Z1516⟩,⟨(R u109 Z2324 109),(R (R Z6288 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R Z3314 u126 126) u127 127),Z7426,(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3614,Z7624,(R u65 Z69 65)⟩,⟨Z1037,(R Z4791 u102 102),Z1037,Z1037⟩,⟨(R u107 Z1815 107),(R Z5473 u102 102),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2588 49),(R Z6855 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R u70 Z296 70) u102 102),Z3826,(R Z7781 u64 64),(R (R u70 Z296 70) u102 102)⟩,⟨(R u87 Z1196 87),Z4933,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2026,(R (R (R Z5638 u26 26) u90 90) u106 106),Z2026,Z2026⟩,⟨(R (R Z2785 u102 102) u126 126),(R (R Z7294 u16 16) u80 80),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R u107 Z551 107),Z4215,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1404,(R Z5202 u106 106),Z1404,Z1404⟩,⟨(R u43 Z2222 43),(R Z5801 u127 127),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z2970 u26 26),(R (R Z7366 u16 16) u80 80),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨Z906,(R (R (R Z4466 u26 26) u90 90) u127 127),Z906,Z906⟩,⟨Z1576,(R (R Z5340 u26 26) u90 90),Z1576,Z1576⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6456,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3382,Z7454,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3656,Z7653,(R u65 Z130 65)⟩,⟨Z1077,(R (R Z4827 u26 26) u90 90),Z1077,Z1077⟩,⟨Z1862,(R Z5503 u124 124),Z1862,Z1862⟩,⟨Z2647,(R (R Z7055 u16 16) u80 80),Z2647,Z2647⟩⟩,⟨⟨(R u87 Z345 87),Z3873,Z7813,(R u87 Z345 87)⟩,⟨(R u87 Z1229 87),Z4959,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2056,(R Z5662 u127 127),Z2056,Z2056⟩,⟨Z2843,(R (R Z7310 u16 16) u80 80),Z2843,Z2843⟩⟩,⟨⟨Z611,Z4300,Z611,Z611⟩,⟨Z1433,(R (R Z5236 u26 26) u90 90),Z1433,Z1433⟩,⟨(R u43 Z2243 43),(R (R Z5840 u106 106) u124 124),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R (R Z7387 u16 16) u64 64) u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u87 Z968 87),Z4564,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1610,Z5364,Z1610,Z1610⟩,⟨(R Z2486 u80 80),(R (R Z6767 u16 16) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3432,Z7492,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3501,(R Z7545 u64 64),(R u65 Z20 65)⟩,⟨Z1002,(R (R Z4684 u106 106) u124 124),Z1002,Z1002⟩,⟨Z1664,(R Z5403 u106 106),Z1664,Z1664⟩,⟨(R u113 Z2518 113),(R Z6792 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z182,Z3722,(R Z7684 u64 64),Z182⟩,⟨(R u70 Z1131 70),(R Z4868 u102 102),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1887,(R (R (R Z5605 u26 26) u90 90) u124 124),Z1887,Z1887⟩,⟨(R u49 Z2682 49),(R Z7106 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u70 Z395 70),Z4004,Z7843,(R u70 Z395 70)⟩,⟨(R Z1278 u26 26),Z5005,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2084,(R Z5727 u102 102),Z2084,Z2084⟩,⟨Z2877,(R (R (R Z7331 u16 16) u64 64) u80 80),Z2877,Z2877⟩⟩,⟨⟨(R u78 (R u70 Z705 70) 78),(R (R Z4425 u26 26) u90 90),(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨Z1493,(R Z5265 u124 124),Z1493,Z1493⟩,⟨(R u45 Z2310 45),(R (R Z6242 u16 16) u80 80),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R (R u62 Z3181 62) u64 64),Z7412,(R (R u62 Z3181 62) u64 64),(R (R u62 Z3181 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3572,Z7588,(R u1 Z38 1)⟩,⟨Z1025,(R Z4748 u124 124),Z1025,Z1025⟩,⟨Z1748,(R (R (R Z5442 u26 26) u90 90) u127 127),Z1748,Z1748⟩,⟨(R u113 Z2551 113),(R Z6828 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3793,Z7760,(R u70 (R u65 Z225 65) 70)⟩,⟨(R u87 Z1183 87),Z4894,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R Z1967 u6 6),(R (R (R Z5624 u26 26) u90 90) u127 127),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u62 Z2749 62),(R (R Z7180 u16 16) u80 80),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R u78 Z486 78),(R Z4092 u102 102),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1385,(R Z5036 u106 106),Z1385,Z1385⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5771 u124 124),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2893,(R (R (R Z7352 u16 16) u64 64) u80 80),Z2893,Z2893⟩⟩,⟨⟨Z776,(R (R (R Z4447 u26 26) u90 90) u106 106),Z776,Z776⟩,⟨(R u62 Z1523 62),(R Z5295 u124 124),(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u109 Z2328 109),Z6302,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3319,Z7430,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3619,(R Z7631 u64 64),(R u1 Z89 1)⟩,⟨Z1041,Z4795,Z1041,Z1041⟩,⟨(R u107 Z1828 107),(R Z5478 u124 124),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2604 113),Z6869,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z325 u23 23),Z3831,(R Z7790 u64 64),(R Z325 u23 23)⟩,⟨(R u87 Z1200 87),Z4942,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2043,(R (R Z5643 u26 26) u90 90),Z2043,Z2043⟩,⟨Z2792,(R (R Z7298 u16 16) u80 80),Z2792,Z2792⟩⟩,⟨⟨(R u107 Z558 107),Z4236,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1411,(R Z5207 u127 127),Z1411,Z1411⟩,⟨(R u107 Z2226 107),(R (R Z5806 u106 106) u127 127),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R (R Z2997 u90 90) u106 106) u126 126),(R (R Z7370 u16 16) u80 80),(R (R (R Z2997 u90 90) u106 106) u126 126),(R (R (R Z2997 u90 90) u106 106) u126 126)⟩⟩,⟨⟨(R Z930 u90 90),(R Z4484 u102 102),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1584,(R (R (R Z5344 u26 26) u90 90) u102 102),Z1584,Z1584⟩,⟨Z2435,Z6478,Z2435,Z2435⟩,⟨Z3392,Z7458,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z158,Z3677,Z7657,Z158⟩,⟨Z1095,(R (R Z4831 u26 26) u90 90),Z1095,Z1095⟩,⟨Z1867,(R (R Z5588 u26 26) u90 90),Z1867,Z1867⟩,⟨Z2651,(R (R Z7060 u16 16) u80 80),Z2651,Z2651⟩⟩,⟨⟨Z359,Z3877,Z7819,Z359⟩,⟨(R u87 Z1233 87),(R (R Z4980 u26 26) u90 90),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z2060,(R Z5677 u124 124),Z2060,Z2060⟩,⟨Z2850,(R (R Z7315 u16 16) u80 80),Z2850,Z2850⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4320 u26 26) u90 90),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1447,(R (R Z5240 u26 26) u90 90),Z1447,Z1447⟩,⟨(R u43 Z2247 43),(R (R Z5851 u124 124) u127 127),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z3074 u64 64),(R (R (R Z7391 u16 16) u64 64) u80 80),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u87 Z981 87),(R Z4588 u127 127),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1625,(R Z5374 u102 102),Z1625,Z1625⟩,⟨(R u49 Z2495 49),(R (R Z6771 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3437,Z7505,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3519,(R Z7563 u64 64),(R u65 Z24 65)⟩,⟨Z1006,(R Z4708 u127 127),Z1006,Z1006⟩,⟨Z1673,(R Z5412 u124 124),Z1673,Z1673⟩,⟨(R u49 Z2523 49),Z6802,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z186,Z3756,Z7733,Z186⟩,⟨(R u70 Z1137 70),Z4872,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u45 Z1892 45),(R (R Z5610 u26 26) u90 90),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2708 113),(R Z7151 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4020 u102 102),(R Z7848 u64 64),(R u1 Z411 1)⟩,⟨Z1296,Z5012,Z1296,Z1296⟩,⟨Z2094,(R (R Z5742 u106 106) u127 127),Z2094,Z2094⟩,⟨Z2881,(R (R Z7335 u16 16) u80 80),Z2881,Z2881⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R (R Z4429 u26 26) u90 90),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1499,(R Z5271 u106 106),Z1499,Z1499⟩,⟨(R u109 Z2314 109),(R (R Z6254 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3234 u64 64),Z7417,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3585,Z7600,(R u1 Z45 1)⟩,⟨Z1029,Z4774,Z1029,Z1029⟩,⟨Z1756,(R Z5448 u106 106),Z1756,Z1756⟩,⟨(R u113 Z2555 113),Z6843,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3800,Z7772,(R u65 Z233 65)⟩,⟨(R u87 Z1187 87),Z4922,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2003,(R (R (R Z5628 u26 26) u90 90) u102 102),Z2003,Z2003⟩,⟨(R u62 Z2754 62),(R (R Z7184 u16 16) u80 80),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4120 u127 127),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1390,(R (R Z5044 u106 106) u124 124),Z1390,Z1390⟩,⟨Z2178,(R (R Z5778 u106 106) u127 127),Z2178,Z2178⟩,⟨(R u113 Z2937 113),(R (R Z7357 u16 16) u80 80),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4452 u26 26) u90 90),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1547,(R Z5304 u124 124),Z1547,Z1547⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6332,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3328,Z7440,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3635,Z7643,(R u1 Z104 1)⟩,⟨(R Z1063 u23 23),Z4801,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1841,(R (R Z5485 u102 102) u124 124),Z1841,Z1841⟩,⟨(R u113 Z2616 113),Z6876,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u87 Z332 87),Z3858,(R Z7795 u64 64),(R u87 Z332 87)⟩,⟨Z1214,(R Z4946 u106 106),Z1214,Z1214⟩,⟨Z2048,(R (R (R Z5649 u26 26) u90 90) u127 127),Z2048,Z2048⟩,⟨(R Z2809 u23 23),(R (R Z7302 u16 16) u80 80),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4262 u26 26) u90 90),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1419,Z5213,Z1419,Z1419⟩,⟨(R u107 Z2230 107),(R Z5818 u102 102),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u43 Z3005 43),(R (R Z7377 u16 16) u80 80),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R Z934 u90 90),Z4500,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R Z1593 u23 23),(R (R Z5348 u26 26) u90 90),(R Z1593 u23 23),(R Z1593 u23 23)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6586,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3397,Z7474,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z162,Z3684,Z7665,Z162⟩,⟨Z1100,(R (R (R Z4835 u26 26) u90 90) u124 124),Z1100,Z1100⟩,⟨Z1874,(R (R (R Z5592 u26 26) u90 90) u106 106),Z1874,Z1874⟩,⟨Z2660,(R (R Z7064 u16 16) u80 80),Z2660,Z2660⟩⟩,⟨⟨(R (R Z374 u6 6) u16 16),Z3881,Z7825,(R (R Z374 u6 6) u16 16)⟩,⟨(R u87 Z1237 87),(R (R Z4984 u26 26) u90 90),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨Z2064,(R Z5699 u124 124),Z2064,Z2064⟩,⟨Z2859,(R (R (R Z7319 u16 16) u64 64) u80 80),Z2859,Z2859⟩⟩,⟨⟨(R u45 Z633 45),(R Z4340 u102 102),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R (R Z1462 u90 90) u124 124),(R (R (R Z5244 u26 26) u90 90) u124 124),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u43 Z2251 43),(R (R Z5867 u124 124) u127 127),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3105,(R (R Z7395 u16 16) u80 80),Z3105,Z3105⟩⟩,⟨⟨Z990,Z4608,Z990,Z990⟩,⟨Z1636,(R Z5381 u127 127),Z1636,Z1636⟩,⟨(R u113 Z2506 113),(R (R Z6775 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3463,(R Z7511 u64 64),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3525,Z7569,(R u65 Z28 65)⟩,⟨Z1016,Z4735,Z1016,Z1016⟩,⟨(R Z1677 u80 80),(R (R Z5433 u26 26) u90 90),(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨(R u49 Z2527 49),Z6809,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z190,Z3761,Z7741,Z190⟩,⟨(R u87 Z1175 87),(R Z4878 u102 102),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R Z1939 u102 102),(R (R (R Z5614 u26 26) u90 90) u124 124),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u113 Z2718 113),Z7161,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4046 u127 127),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1304 u90 90),(R Z5020 u127 127),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R Z2098 u102 102),(R Z5749 u127 127),(R Z2098 u102 102),(R Z2098 u102 102)⟩,⟨Z2885,(R (R Z7339 u16 16) u80 80),Z2885,Z2885⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4436 u26 26) u90 90),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1507,Z5278,Z1507,Z1507⟩,⟨(R u109 Z2320 109),(R (R Z6272 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3310,(R Z7422 u64 64),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3598,(R Z7611 u64 64),(R u65 Z65 65)⟩,⟨Z1033,(R (R Z4786 u26 26) u90 90),Z1033,Z1033⟩,⟨(R (R Z1782 u102 102) u106 106),(R Z5456 u102 102),(R (R Z1782 u102 102) u106 106),(R (R Z1782 u102 102) u106 106)⟩,⟨Z2574,Z6850,Z2574,Z2574⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3818,Z7776,(R u78 (R u70 Z281 70) 78)⟩,⟨(R u87 Z1191 87),Z4928,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2018,(R (R Z5633 u26 26) u90 90),Z2018,Z2018⟩,⟨(R (R Z2781 u102 102) u126 126),(R Z7237 u64 64),(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4204 u26 26) u90 90),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1395,(R (R Z5055 u124 124) u127 127),Z1395,Z1395⟩,⟨(R u43 Z2216 43),(R Z5792 u102 102),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u62 Z2957 62),(R (R Z7362 u16 16) u80 80),(R u62 Z2957 62),(R u62 Z2957 62)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4458 u26 26) u90 90) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1567 u90 90) u126 126),(R (R Z5311 u124 124) u127 127),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6364,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3351,Z7448,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3644,Z7648,(R u65 Z118 65)⟩,⟨(R Z1068 u23 23),Z4806,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1853,(R Z5491 u124 124),Z1853,Z1853⟩,⟨Z2633,(R (R Z7037 u16 16) u80 80),Z2633,Z2633⟩⟩,⟨⟨(R u87 Z340 87),Z3862,(R Z7807 u64 64),(R u87 Z340 87)⟩,⟨Z1218,Z4954,Z1218,Z1218⟩,⟨Z2052,(R Z5655 u102 102),Z2052,Z2052⟩,⟨(R u87 Z2823 87),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R Z591 u16 16),Z4280,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1423,Z5218,Z1423,Z1423⟩,⟨(R u107 Z2239 107),(R Z5828 u102 102),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u43 Z3016 43),(R (R (R Z7382 u16 16) u64 64) u80 80),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R Z959 u23 23),Z4556,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u87 Z1603 87),Z5354,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨Z2482,(R (R Z6748 u16 16) u80 80),Z2482,Z2482⟩,⟨Z3415,Z7483,Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z172,Z3707,Z7674,Z172⟩,⟨Z1108,(R Z4848 u127 127),Z1108,Z1108⟩,⟨Z1879,(R (R (R Z5597 u26 26) u90 90) u127 127),Z1879,Z1879⟩,⟨Z2667,Z7070,Z2667,Z2667⟩⟩,⟨⟨(R (R Z379 u6 6) u16 16),Z3885,Z7833,(R (R Z379 u6 6) u16 16)⟩,⟨Z1242,(R (R (R Z4988 u26 26) u90 90) u124 124),Z1242,Z1242⟩,⟨Z2068,(R Z5709 u102 102),Z2068,Z2068⟩,⟨Z2867,(R (R Z7323 u16 16) u80 80),Z2867,Z2867⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4354,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1466,Z5253,Z1466,Z1466⟩,⟨(R u107 Z2277 107),Z5984,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u45 Z3121 45),Z7401,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z994,(R (R Z4626 u102 102) u106 106),Z994,Z994⟩,⟨(R (R Z1651 u16 16) u64 64),(R Z5389 u127 127),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u113 Z2510 113),Z6779,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3488,Z7526,Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3496,Z7535,(R u1 Z9 1)⟩,⟨Z999,(R (R Z4648 u102 102) u127 127),Z999,Z999⟩,⟨Z1658,(R Z5397 u106 106),Z1658,Z1658⟩,⟨(R u113 Z2515 113),Z6788,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z177,Z3716,(R Z7681 u64 64),Z177⟩,⟨(R u70 Z1127 70),Z4861,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1884,(R (R (R Z5602 u26 26) u90 90) u106 106),Z1884,Z1884⟩,⟨(R Z2678 u124 124),Z7090,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z389,Z3992,(R Z7839 u64 64),Z389⟩,⟨Z1253,(R Z5001 u127 127),Z1253,Z1253⟩,⟨Z2081,Z5718,Z2081,Z2081⟩,⟨Z2874,(R (R Z7328 u16 16) u80 80),Z2874,Z2874⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4422 u26 26) u90 90),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1477,(R Z5260 u102 102),Z1477,Z1477⟩,⟨(R u45 Z2306 45),(R (R Z6236 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u62 Z3176 62),Z7408,(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3559,Z7576,(R u65 Z34 65)⟩,⟨Z1022,(R Z4743 u102 102),Z1022,Z1022⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5438 u26 26) u90 90),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2532 49),Z6821,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3767,Z7754,(R u1 Z206 1)⟩,⟨(R u87 Z1180 87),(R Z4886 u124 124),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1964,(R (R Z5620 u26 26) u90 90),Z1964,Z1964⟩,⟨Z2734,(R (R Z7175 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z4076,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1362,(R Z5031 u102 102),Z1362,Z1362⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z5765 u102 102) u124 124),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2890,(R (R Z7349 u16 16) u80 80),Z2890,Z2890⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4444 u26 26) u90 90),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1517,(R (R Z5291 u102 102) u127 127),Z1517,Z1517⟩,⟨(R u109 Z2325 109),(R (R (R Z6289 u16 16) u64 64) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3315 u124 124) u127 127),Z7427,(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3615,(R Z7626 u64 64),(R u65 Z70 65)⟩,⟨Z1038,Z4792,Z1038,Z1038⟩,⟨(R u107 Z1818 107),Z5474,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2591 49),(R Z6862 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z300,Z3827,Z7782,Z300⟩,⟨(R u87 Z1197 87),(R Z4934 u124 124),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2032,(R (R (R Z5639 u26 26) u90 90) u106 106),Z2032,Z2032⟩,⟨(R (R Z2786 u102 102) u126 126),(R (R Z7295 u16 16) u80 80),(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩⟩,⟨⟨(R u107 Z554 107),Z4220,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1407,Z5203,Z1407,Z1407⟩,⟨(R u43 Z2223 43),(R Z5802 u106 106),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R Z7367 u16 16) u80 80),(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R Z907 u26 26),(R (R (R Z4468 u26 26) u90 90) u127 127),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1578,(R (R Z5341 u26 26) u90 90),Z1578,Z1578⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6466,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3384,Z7455,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z139,Z3671,Z7654,Z139⟩,⟨(R u87 Z1082 87),(R (R Z4828 u26 26) u90 90),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1863,(R Z5505 u127 127),Z1863,Z1863⟩,⟨Z2648,(R (R Z7056 u16 16) u80 80),Z2648,Z2648⟩⟩,⟨⟨(R u87 Z346 87),Z3874,(R Z7814 u64 64),(R u87 Z346 87)⟩,⟨(R u87 Z1230 87),Z4962,(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2057,Z5663,Z2057,Z2057⟩,⟨Z2844,(R (R Z7311 u16 16) u80 80),Z2844,Z2844⟩⟩,⟨⟨(R Z612 u80 80),(R Z4304 u124 124),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1435 u26 26),(R (R Z5237 u26 26) u90 90),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u43 Z2244 43),(R (R Z5842 u106 106) u127 127),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3061,(R (R Z7388 u16 16) u80 80),Z3061,Z3061⟩⟩,⟨⟨(R u87 Z969 87),(R Z4568 u106 106),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u87 Z1612 87),(R Z5370 u124 124),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u49 Z2490 49),(R (R Z6768 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3433,(R Z7500 u64 64),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3505,Z7552,(R u65 Z21 65)⟩,⟨Z1003,(R (R Z4692 u106 106) u127 127),Z1003,Z1003⟩,⟨Z1666,(R (R Z5405 u106 106) u124 124),Z1666,Z1666⟩,⟨(R u113 Z2519 113),Z6794,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z183,Z3733,(R Z7686 u64 64),Z183⟩,⟨Z1132,Z4869,Z1132,Z1132⟩,⟨Z1888,(R (R (R Z5607 u26 26) u90 90) u127 127),Z1888,Z1888⟩,⟨(R u49 Z2687 49),Z7132,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z398,Z4012,Z7844,Z398⟩,⟨(R Z1279 u26 26),(R Z5006 u106 106),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2085,(R Z5735 u124 124),Z2085,Z2085⟩,⟨Z2878,(R (R Z7332 u16 16) u80 80),Z2878,Z2878⟩⟩,⟨⟨(R u78 (R u70 Z714 70) 78),(R (R Z4426 u26 26) u90 90),(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨Z1494,(R Z5267 u127 127),Z1494,Z1494⟩,⟨(R u45 Z2311 45),(R (R Z6244 u16 16) u80 80),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R (R u62 Z3182 62) u64 64),Z7413,(R (R u62 Z3182 62) u64 64),(R (R u62 Z3182 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3575,Z7593,(R u1 Z39 1)⟩,⟨Z1026,Z4768,Z1026,Z1026⟩,⟨Z1749,Z5443,Z1749,Z1749⟩,⟨(R u113 Z2552 113),Z6835,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3794,Z7761,(R u70 (R u65 Z226 65) 70)⟩,⟨(R u87 Z1184 87),(R Z4897 u127 127),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R Z1968 u6 6),(R (R (R Z5625 u26 26) u90 90) u102 102),(R Z1968 u6 6),(R Z1968 u6 6)⟩,⟨Z2750,(R (R Z7181 u16 16) u80 80),Z2750,Z2750⟩⟩,⟨⟨(R u78 Z496 78),(R Z4100 u106 106),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1387,(R Z5039 u124 124),Z1387,Z1387⟩,⟨Z2175,(R Z5773 u127 127),Z2175,Z2175⟩,⟨(R u49 Z2902 49),(R (R Z7353 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4448 u26 26) u90 90) u106 106),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u62 Z1528 62),(R Z5299 u106 106),(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨Z2329,Z6304,Z2329,Z2329⟩,⟨Z3322,Z7431,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3620,(R Z7632 u64 64),(R u1 Z91 1)⟩,⟨Z1042,(R Z4796 u124 124),Z1042,Z1042⟩,⟨Z1833,(R Z5481 u102 102),Z1833,Z1833⟩,⟨(R u113 Z2605 113),(R Z6873 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z328,Z3847,Z7791,Z328⟩,⟨Z1201,Z4943,Z1201,Z1201⟩,⟨Z2044,(R (R (R Z5644 u26 26) u90 90) u124 124),Z2044,Z2044⟩,⟨Z2795,(R (R Z7299 u16 16) u80 80),Z2795,Z2795⟩⟩,⟨⟨Z565,Z4240,Z565,Z565⟩,⟨Z1412,(R (R Z5209 u26 26) u90 90),Z1412,Z1412⟩,⟨(R u107 Z2227 107),Z5807,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R (R (R (R Z2998 u90 90) u106 106) u124 124) u126 126),(R (R Z7373 u16 16) u80 80),(R (R (R (R Z2998 u90 90) u106 106) u124 124) u126 126),(R (R (R (R Z2998 u90 90) u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R Z931 u90 90),(R Z4492 u106 106),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1585,(R (R Z5345 u26 26) u90 90),Z1585,Z1585⟩,⟨(R Z2456 u64 64),Z6482,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3393,(R Z7460 u64 64),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z159,Z3680,Z7658,Z159⟩,⟨Z1096,(R (R (R Z4832 u26 26) u90 90) u106 106),Z1096,Z1096⟩,⟨Z1869,(R (R Z5589 u26 26) u90 90),Z1869,Z1869⟩,⟨Z2652,(R (R Z7061 u16 16) u80 80),Z2652,Z2652⟩⟩,⟨⟨Z360,Z3878,Z7821,Z360⟩,⟨(R u87 Z1234 87),(R (R Z4981 u26 26) u90 90),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨Z2061,(R Z5679 u127 127),Z2061,Z2061⟩,⟨Z2852,(R (R Z7316 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨(R Z617 u80 80),Z4324,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1456,(R (R (R Z5241 u26 26) u90 90) u106 106),Z1456,Z1456⟩,⟨(R u43 Z2248 43),(R (R Z5854 u106 106) u124 124),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R Z3075 u64 64),(R (R Z7392 u16 16) u80 80),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z982,(R Z4592 u102 102),Z982,Z982⟩,⟨Z1626,Z5375,Z1626,Z1626⟩,⟨(R u49 Z2496 49),(R (R Z6772 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3439,Z7506,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3521,(R Z7566 u64 64),(R u65 Z25 65)⟩,⟨Z1007,(R Z4712 u124 124),Z1007,Z1007⟩,⟨(R Z1674 u80 80),(R (R Z5416 u124 124) u127 127),(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R u49 Z2524 49),Z6803,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z187,Z3758,Z7737,Z187⟩,⟨(R u70 Z1138 70),(R Z4873 u124 124),(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨(R u45 Z1898 45),(R (R (R Z5611 u26 26) u90 90) u106 106),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2712 113),Z7152,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4032,(R Z7850 u64 64),(R u1 Z414 1)⟩,⟨Z1299,(R Z5013 u102 102),Z1299,Z1299⟩,⟨Z2095,(R Z5744 u124 124),Z2095,Z2095⟩,⟨Z2882,(R (R Z7336 u16 16) u80 80),Z2882,Z2882⟩⟩,⟨⟨Z724,(R (R Z4430 u26 26) u90 90),Z724,Z724⟩,⟨Z1501,Z5273,Z1501,Z1501⟩,⟨(R u109 Z2315 109),(R (R Z6257 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3235 u64 64),Z7418,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3589,Z7601,(R u70 (R u65 Z62 65) 70)⟩,⟨Z1030,Z4775,Z1030,Z1030⟩,⟨(R (R Z1778 u102 102) u106 106),Z5450,(R (R Z1778 u102 102) u106 106),(R (R Z1778 u102 102) u106 106)⟩,⟨(R u113 Z2556 113),Z6844,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3810,Z7773,(R u65 Z237 65)⟩,⟨(R u87 Z1188 87),(R (R Z4924 u26 26) u90 90),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2006,(R (R (R (R Z5629 u26 26) u90 90) u102 102) u124 124),Z2006,Z2006⟩,⟨Z2757,(R (R Z7185 u16 16) u80 80),Z2757,Z2757⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4201 u26 26) u90 90),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1391,(R (R Z5046 u106 106) u127 127),Z1391,Z1391⟩,⟨(R u43 Z2212 43),(R (R Z5787 u124 124) u127 127),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u62 Z2947 62),(R (R Z7358 u16 16) u80 80),(R u62 Z2947 62),(R u62 Z2947 62)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4454 u26 26) u90 90),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u78 Z1548 78),(R Z5306 u127 127),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u45 Z2334 45),Z6334,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3335,Z7444,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3637,Z7644,(R u65 Z115 65)⟩,⟨(R Z1064 u23 23),Z4802,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1847,(R (R Z5487 u102 102) u127 127),Z1847,Z1847⟩,⟨(R u113 Z2617 113),Z6879,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u87 Z334 87),Z3859,(R Z7796 u64 64),(R u87 Z334 87)⟩,⟨Z1215,(R Z4949 u124 124),Z1215,Z1215⟩,⟨Z2049,(R (R (R (R Z5651 u26 26) u90 90) u124 124) u127 127),Z2049,Z2049⟩,⟨(R Z2810 u23 23),(R (R Z7303 u16 16) u80 80),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4264 u26 26) u90 90),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1420,(R Z5214 u102 102),Z1420,Z1420⟩,⟨(R u107 Z2232 107),(R Z5819 u102 102),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u43 Z3007 43),(R (R Z7378 u16 16) u80 80),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨Z936,(R Z4504 u124 124),Z936,Z936⟩,⟨Z1599,(R (R (R Z5349 u26 26) u90 90) u124 124),Z1599,Z1599⟩,⟨(R (R Z2460 u16 16) u64 64),Z6674,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3399,Z7479,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z163,Z3688,(R Z7666 u64 64),Z163⟩,⟨Z1102,(R (R (R Z4837 u26 26) u90 90) u127 127),Z1102,Z1102⟩,⟨Z1875,(R (R Z5593 u26 26) u90 90),Z1875,Z1875⟩,⟨Z2661,(R (R Z7065 u16 16) u80 80),Z2661,Z2661⟩⟩,⟨⟨(R (R Z375 u6 6) u16 16),Z3882,Z7828,(R (R Z375 u6 6) u16 16)⟩,⟨Z1238,(R (R (R Z4985 u26 26) u90 90) u106 106),Z1238,Z1238⟩,⟨Z2065,(R Z5701 u127 127),Z2065,Z2065⟩,⟨(R Z2861 u64 64),(R (R Z7320 u16 16) u80 80),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u45 Z634 45),Z4342,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R Z1463 u90 90) u124 124),(R (R (R Z5246 u26 26) u90 90) u127 127),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u43 Z2252 43),(R (R Z5870 u124 124) u127 127),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u62 (R u45 Z3108 45) 62),(R (R (R Z7396 u16 16) u64 64) u80 80),(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩,⟨⟨Z991,(R Z4612 u124 124),Z991,Z991⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z5382 u102 102),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2507 113),(R (R Z6776 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3464,Z7522,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3531,Z7570,(R u65 Z29 65)⟩,⟨Z1017,Z4736,Z1017,Z1017⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5434 u26 26) u90 90),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2528 49),Z6814,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z191,Z3762,Z7742,Z191⟩,⟨(R u87 Z1176 87),(R Z4879 u102 102),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1944,(R (R (R Z5616 u26 26) u90 90) u127 127),Z1944,Z1944⟩,⟨(R u113 Z2719 113),Z7163,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z455,(R Z4048 u127 127),Z455,Z455⟩,⟨(R Z1305 u90 90),Z5022,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R Z2099 u102 102),(R (R Z5751 u124 124) u127 127),(R Z2099 u102 102),(R Z2099 u102 102)⟩,⟨Z2886,(R (R Z7340 u16 16) u80 80),Z2886,Z2886⟩⟩,⟨⟨(R Z749 u16 16),(R (R (R Z4437 u26 26) u90 90) u102 102),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1513,Z5281,Z1513,Z1513⟩,⟨(R u109 Z2321 109),(R (R Z6278 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R (R Z3311 u124 124) u126 126) u127 127),Z7423,(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R (R Z3311 u124 124) u126 126) u127 127)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3601,(R Z7617 u64 64),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1034,Z4787,Z1034,Z1034⟩,⟨Z1784,Z5457,Z1784,Z1784⟩,⟨(R u49 Z2576 49),Z6851,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),Z3821,Z7777,(R u78 (R u70 Z284 70) 78)⟩,⟨(R u87 Z1192 87),(R Z4929 u102 102),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2020,(R (R Z5634 u26 26) u90 90),Z2020,Z2020⟩,⟨(R Z2782 u126 126),Z7279,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u107 Z545 107),Z4206,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1397,(R (R Z5195 u26 26) u90 90),Z1397,Z1397⟩,⟨(R u43 Z2217 43),(R (R Z5793 u102 102) u124 124),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u62 Z2958 62),(R (R Z7363 u16 16) u80 80),(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨Z883,(R (R (R Z4459 u26 26) u90 90) u124 124),Z883,Z883⟩,⟨Z1572,(R (R Z5314 u26 26) u90 90),Z1572,Z1572⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6384,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3353,Z7449,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3649,Z7650,(R u65 Z126 65)⟩,⟨(R u87 Z1070 87),(R Z4810 u124 124),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1856,(R Z5495 u106 106),Z1856,Z1856⟩,⟨Z2636,Z7047,Z2636,Z2636⟩⟩,⟨⟨Z341,Z3863,Z7808,Z341⟩,⟨Z1220,Z4955,Z1220,Z1220⟩,⟨Z2053,(R Z5657 u106 106),Z2053,Z2053⟩,⟨(R Z2834 u127 127),(R (R Z7307 u16 16) u80 80),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨Z593,(R Z4284 u102 102),Z593,Z593⟩,⟨Z1430,(R Z5219 u124 124),Z1430,Z1430⟩,⟨(R u107 Z2240 107),(R (R Z5831 u102 102) u127 127),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u43 Z3018 43),(R (R Z7384 u16 16) u80 80),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z960,(R Z4558 u102 102),Z960,Z960⟩,⟨Z1604,Z5358,Z1604,Z1604⟩,⟨(R Z2483 u80 80),(R (R Z6764 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3417,Z7484,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z173,Z3708,Z7675,Z173⟩,⟨Z1110,Z4850,Z1110,Z1110⟩,⟨Z1880,(R (R Z5598 u26 26) u90 90),Z1880,Z1880⟩,⟨Z2670,Z7072,Z2670,Z2670⟩⟩,⟨⟨(R u70 Z380 70),Z3886,Z7834,(R u70 Z380 70)⟩,⟨Z1244,(R (R (R Z4990 u26 26) u90 90) u127 127),Z1244,Z1244⟩,⟨Z2069,(R Z5711 u106 106),Z2069,Z2069⟩,⟨Z2868,(R (R Z7324 u16 16) u80 80),Z2868,Z2868⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4356,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1467,(R Z5255 u124 124),Z1467,Z1467⟩,⟨(R (R Z2294 u106 106) u124 124),Z6154,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R u109 Z3150 109),Z7402,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z995,(R (R Z4628 u102 102) u106 106),Z995,Z995⟩,⟨Z1652,(R Z5392 u102 102),Z1652,Z1652⟩,⟨(R u113 Z2511 113),Z6780,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3489,Z7527,Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3498,Z7536,(R u1 Z18 1)⟩,⟨Z1000,(R Z4676 u106 106),Z1000,Z1000⟩,⟨Z1660,(R Z5400 u124 124),Z1660,Z1660⟩,⟨(R u113 Z2516 113),Z6789,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z178,Z3718,Z7682,Z178⟩,⟨Z1128,(R Z4865 u124 124),Z1128,Z1128⟩,⟨Z1885,(R (R Z5603 u26 26) u90 90),Z1885,Z1885⟩,⟨(R Z2679 u124 124),Z7101,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u70 Z391 70),(R (R Z3998 u26 26) u90 90),(R Z7841 u64 64),(R u70 Z391 70)⟩,⟨Z1254,Z5003,Z1254,Z1254⟩,⟨Z2082,(R Z5722 u124 124),Z2082,Z2082⟩,⟨Z2875,(R (R Z7329 u16 16) u80 80),Z2875,Z2875⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4423 u26 26) u90 90),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1489,(R Z5262 u106 106),Z1489,Z1489⟩,⟨(R u45 Z2308 45),(R (R Z6238 u16 16) u80 80),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R (R u62 Z3179 62) u64 64),(R Z7410 u64 64),(R (R u62 Z3179 62) u64 64),(R (R u62 Z3179 62) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3560,(R Z7577 u64 64),Z35⟩,⟨Z1023,Z4744,Z1023,Z1023⟩,⟨Z1731,(R (R Z5439 u26 26) u90 90),Z1731,Z1731⟩,⟨(R u113 Z2549 113),Z6824,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3769,(R Z7758 u64 64),(R u1 Z213 1)⟩,⟨(R u87 Z1181 87),(R Z4888 u127 127),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R Z1965 u6 6),(R (R Z5621 u26 26) u90 90),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u62 Z2742 62),(R (R Z7176 u16 16) u80 80),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4084,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1365,(R (R Z5033 u102 102) u124 124),Z1365,Z1365⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5767 u102 102) u127 127),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2891,(R (R Z7350 u16 16) u80 80),Z2891,Z2891⟩⟩,⟨⟨(R Z774 u80 80),(R (R (R Z4445 u26 26) u90 90) u106 106),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1519,(R Z5292 u106 106),Z1519,Z1519⟩,⟨(R u109 Z2326 109),(R (R (R Z6292 u16 16) u64 64) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3316 u124 124) u126 126),Z7428,(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3616,Z7628,(R u65 Z71 65)⟩,⟨Z1039,(R Z4793 u106 106),Z1039,Z1039⟩,⟨(R u107 Z1819 107),Z5476,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2602 113),Z6867,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z309,Z3829,(R Z7786 u64 64),Z309⟩,⟨(R u87 Z1198 87),(R Z4936 u127 127),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2035,(R (R (R (R Z5640 u26 26) u90 90) u106 106) u124 124),Z2035,Z2035⟩,⟨Z2787,(R (R Z7296 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R u107 Z556 107),(R Z4224 u102 102),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1408,Z5204,Z1408,Z1408⟩,⟨(R u43 Z2224 43),(R Z5803 u106 106),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R Z7368 u16 16) u80 80),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R Z908 u26 26),Z4476,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1579,(R (R Z5342 u26 26) u90 90),Z1579,Z1579⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6474,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3388,Z7456,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z141,Z3672,Z7655,Z141⟩,⟨(R u87 Z1083 87),(R (R Z4829 u26 26) u90 90),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1864,(R (R Z5507 u124 124) u127 127),Z1864,Z1864⟩,⟨Z2649,(R (R Z7057 u16 16) u80 80),Z2649,Z2649⟩⟩,⟨⟨Z348,Z3875,(R Z7816 u64 64),Z348⟩,⟨(R u87 Z1231 87),(R Z4963 u124 124),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2058,Z5665,Z2058,Z2058⟩,⟨Z2846,(R (R Z7313 u16 16) u80 80),Z2846,Z2846⟩⟩,⟨⟨(R Z613 u80 80),(R Z4312 u127 127),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1444,(R (R Z5238 u26 26) u90 90),Z1444,Z1444⟩,⟨(R u43 Z2245 43),Z5843,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3067,(R (R Z7389 u16 16) u80 80),Z3067,Z3067⟩⟩,⟨⟨Z971,Z4576,Z971,Z971⟩,⟨(R u87 Z1615 87),(R Z5372 u127 127),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u49 Z2491 49),(R (R Z6769 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3434,Z7502,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3506,Z7557,(R u65 Z22 65)⟩,⟨Z1004,Z4696,Z1004,Z1004⟩,⟨Z1669,(R (R Z5407 u106 106) u127 127),Z1669,Z1669⟩,⟨(R u113 Z2521 113),Z6797,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z184,Z3735,(R Z7687 u64 64),Z184⟩,⟨(R u70 Z1133 70),(R Z4870 u106 106),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1889,(R (R Z5608 u26 26) u90 90),Z1889,Z1889⟩,⟨(R u49 Z2688 49),Z7142,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z404 u80 80),Z4014,(R Z7845 u64 64),(R Z404 u80 80)⟩,⟨Z1292,(R Z5009 u124 124),Z1292,Z1292⟩,⟨Z2092,(R Z5739 u106 106),Z2092,Z2092⟩,⟨Z2879,(R (R Z7333 u16 16) u80 80),Z2879,Z2879⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R (R Z4427 u26 26) u90 90),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1496,Z5268,Z1496,Z1496⟩,⟨(R u45 Z2312 45),(R (R Z6246 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R u62 Z3184 62) u64 64),Z7414,(R (R u62 Z3184 62) u64 64),(R (R u62 Z3184 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3578,Z7598,(R u1 Z43 1)⟩,⟨Z1027,Z4769,Z1027,Z1027⟩,⟨Z1754,(R Z5446 u102 102),Z1754,Z1754⟩,⟨(R u113 Z2553 113),Z6839,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3795,(R Z7765 u64 64),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u87 Z1185 87),(R (R Z4902 u124 124) u127 127),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R Z1969 u6 6),(R (R (R (R Z5626 u26 26) u90 90) u102 102) u106 106),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R u62 Z2751 62),(R (R Z7182 u16 16) u80 80),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z4108,(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1388,(R Z5042 u106 106),Z1388,Z1388⟩,⟨Z2176,(R Z5774 u106 106),Z2176,Z2176⟩,⟨(R u113 Z2924 113),(R (R Z7354 u16 16) u80 80),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4449 u26 26) u90 90),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u62 Z1534 62),(R (R Z5300 u106 106) u124 124),(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨(R u45 Z2330 45),Z6312,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3324,Z7432,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3632,Z7639,(R u1 Z92 1)⟩,⟨Z1050,(R Z4798 u127 127),Z1050,Z1050⟩,⟨Z1837,(R Z5483 u102 102),Z1837,Z1837⟩,⟨(R u113 Z2612 113),Z6874,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u87 Z329 87),Z3849,Z7792,(R u87 Z329 87)⟩,⟨Z1212,(R Z4944 u102 102),Z1212,Z1212⟩,⟨Z2046,(R (R (R Z5646 u26 26) u90 90) u127 127),Z2046,Z2046⟩,⟨Z2801,(R (R Z7300 u16 16) u80 80),Z2801,Z2801⟩⟩,⟨⟨Z579,(R Z4244 u124 124),Z579,Z579⟩,⟨Z1413,Z5210,Z1413,Z1413⟩,⟨(R u107 Z2228 107),(R Z5811 u124 124),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2999,(R (R Z7375 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z932,Z4496,Z932,Z932⟩,⟨Z1588,(R (R (R Z5346 u26 26) u90 90) u106 106),Z1588,Z1588⟩,⟨(R Z2457 u16 16),Z6550,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3394,Z7464,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z160,Z3682,(R Z7659 u64 64),Z160⟩,⟨Z1097,(R (R Z4833 u26 26) u90 90),Z1097,Z1097⟩,⟨Z1870,(R (R (R Z5590 u26 26) u90 90) u102 102),Z1870,Z1870⟩,⟨Z2653,(R (R Z7062 u16 16) u80 80),Z2653,Z2653⟩⟩,⟨⟨Z363,Z3879,(R Z7822 u64 64),Z363⟩,⟨(R u87 Z1235 87),(R (R Z4982 u26 26) u90 90),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2062,(R (R Z5686 u102 102) u127 127),Z2062,Z2062⟩,⟨Z2853,(R (R Z7317 u16 16) u80 80),Z2853,Z2853⟩⟩,⟨⟨Z618,Z4326,Z618,Z618⟩,⟨(R Z1460 u90 90),(R (R Z5242 u26 26) u90 90),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u43 Z2249 43),(R (R Z5859 u106 106) u127 127),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z3077 u64 64),(R (R Z7393 u16 16) u80 80),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z986,Z4596,Z986,Z986⟩,⟨Z1627,(R Z5376 u106 106),Z1627,Z1627⟩,⟨(R u49 Z2499 49),(R (R Z6773 u16 16) u80 80),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3460,Z7507,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3522,Z7567,(R u65 Z26 65)⟩,⟨Z1008,(R (R Z4728 u124 124) u127 127),Z1008,Z1008⟩,⟨(R Z1675 u80 80),(R (R Z5431 u26 26) u90 90),(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨(R u49 Z2525 49),(R Z6805 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z188,Z3759,Z7738,Z188⟩,⟨(R u70 Z1140 70),(R Z4875 u127 127),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u109 Z1930 109),(R (R Z5612 u26 26) u90 90),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2713 113),Z7156,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4036,(R Z7851 u64 64),(R u65 Z434 65)⟩,⟨(R Z1301 u90 90),(R Z5015 u106 106),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R Z2096 u102 102),(R Z5746 u127 127),(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨Z2883,(R (R Z7337 u16 16) u80 80),Z2883,Z2883⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4431 u26 26) u90 90),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1503,(R Z5274 u124 124),Z1503,Z1503⟩,⟨(R u109 Z2316 109),(R (R Z6266 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3236 u64 64),Z7419,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3591,(R Z7604 u64 64),(R u65 Z63 65)⟩,⟨Z1031,(R Z4781 u124 124),Z1031,Z1031⟩,⟨(R (R Z1779 u102 102) u106 106),(R Z5451 u124 124),(R (R Z1779 u102 102) u106 106),(R (R Z1779 u102 102) u106 106)⟩,⟨(R u113 Z2557 113),Z6846,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3813,Z7774,(R u65 Z239 65)⟩,⟨(R u87 Z1189 87),Z4926,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2015,(R (R (R (R Z5631 u26 26) u90 90) u102 102) u127 127),Z2015,Z2015⟩,⟨Z2764,(R (R (R Z7187 u16 16) u64 64) u80 80),Z2764,Z2764⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4202 u26 26) u90 90),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1393,(R Z5048 u124 124),Z1393,Z1393⟩,⟨(R u43 Z2213 43),(R Z5789 u102 102),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2949,(R (R Z7360 u16 16) u80 80),Z2949,Z2949⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4456 u26 26) u90 90),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u78 Z1553 78),(R Z5307 u124 124),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6354,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3337,Z7445,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3639,Z7646,(R u65 Z116 65)⟩,⟨(R Z1065 u23 23),Z4804,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1849,Z5489,Z1849,Z1849⟩,⟨Z2626,(R Z6880 u64 64),Z2626,Z2626⟩⟩,⟨⟨Z335,Z3860,Z7799,Z335⟩,⟨Z1216,(R Z4951 u127 127),Z1216,Z1216⟩,⟨Z2050,Z5653,Z2050,Z2050⟩,⟨(R u87 Z2817 87),(R (R Z7304 u16 16) u80 80),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z589,Z4273,Z589,Z589⟩,⟨Z1421,Z5215,Z1421,Z1421⟩,⟨(R u107 Z2234 107),(R (R Z5822 u102 102) u127 127),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u43 Z3009 43),(R (R Z7379 u16 16) u80 80),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z957 u23 23),(R Z4512 u127 127),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u87 Z1600 87),(R (R (R Z5351 u26 26) u90 90) u127 127),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨Z2475,(R (R Z6732 u16 16) u80 80),Z2475,Z2475⟩,⟨Z3412,Z7480,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z164,Z3689,(R Z7672 u64 64),Z164⟩,⟨Z1104,Z4838,Z1104,Z1104⟩,⟨Z1876,(R (R Z5594 u26 26) u90 90),Z1876,Z1876⟩,⟨Z2664,(R (R Z7066 u16 16) u80 80),Z2664,Z2664⟩⟩,⟨⟨(R (R Z377 u6 6) u16 16),Z3883,Z7830,(R (R Z377 u6 6) u16 16)⟩,⟨Z1240,(R (R Z4986 u26 26) u90 90),Z1240,Z1240⟩,⟨Z2066,(R Z5704 u127 127),Z2066,Z2066⟩,⟨(R Z2864 u64 64),(R (R Z7321 u16 16) u80 80),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4344,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R Z1464 u124 124),Z5247,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u107 Z2273 107),(R (R Z5966 u16 16) u80 80),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u62 (R u45 Z3113 45) 62),(R (R (R Z7397 u16 16) u64 64) u80 80),(R u62 (R u45 Z3113 45) 62),(R u62 (R u45 Z3113 45) 62)⟩⟩,⟨⟨Z992,(R Z4620 u127 127),Z992,Z992⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z5384 u106 106),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2508 113),(R (R Z6777 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3465,Z7523,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3553,Z7572,(R u65 Z30 65)⟩,⟨Z1018,(R (R Z4738 u26 26) u90 90),Z1018,Z1018⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R (R Z5435 u26 26) u90 90) u102 102),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2529 49),(R Z6817 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z192,Z3763,Z7744,Z192⟩,⟨(R u87 Z1177 87),(R (R Z4880 u102 102) u124 124),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1946,(R (R (R Z5617 u26 26) u90 90) u102 102),Z1946,Z1946⟩,⟨(R u113 Z2720 113),(R Z7169 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z459,Z4064,Z459,Z459⟩,⟨Z1306,(R Z5023 u106 106),Z1306,Z1306⟩,⟨Z2100,(R Z5755 u106 106),Z2100,Z2100⟩,⟨Z2887,(R (R Z7341 u16 16) u80 80),Z2887,Z2887⟩⟩,⟨⟨Z750,(R (R (R Z4438 u26 26) u90 90) u102 102),Z750,Z750⟩,⟨Z1514,(R Z5282 u124 124),Z1514,Z1514⟩,⟨(R u109 Z2322 109),(R (R Z6280 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R (R Z3312 u124 124) u126 126) u127 127),Z7424,(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R (R Z3312 u124 124) u126 126) u127 127)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3608,Z7618,(R u70 (R u65 Z67 65) 70)⟩,⟨Z1035,Z4789,Z1035,Z1035⟩,⟨(R u43 Z1789 43),Z5460,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2579 49),Z6852,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u78 (R u70 Z287 70) 78),Z3823,Z7778,(R u78 (R u70 Z287 70) 78)⟩,⟨(R u87 Z1193 87),(R Z4931 u106 106),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2021,(R (R (R Z5635 u26 26) u90 90) u124 124),Z2021,Z2021⟩,⟨(R Z2783 u102 102),Z7283,(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R u107 Z547 107),Z4208,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1401,Z5198,Z1401,Z1401⟩,⟨(R u43 Z2218 43),Z5798,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2960,(R (R Z7364 u16 16) u80 80),Z2960,Z2960⟩⟩,⟨⟨(R Z904 u26 26),(R (R (R Z4460 u26 26) u90 90) u124 124),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1573,Z5317,Z1573,Z1573⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6386,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3357,Z7451,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3653,(R Z7651 u64 64),(R u65 Z127 65)⟩,⟨(R u87 Z1072 87),(R Z4812 u127 127),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1858,(R (R Z5496 u106 106) u124 124),Z1858,Z1858⟩,⟨Z2645,(R (R Z7053 u16 16) u80 80),Z2645,Z2645⟩⟩,⟨⟨(R u87 Z342 87),Z3866,Z7810,(R u87 Z342 87)⟩,⟨Z1221,Z4957,Z1221,Z1221⟩,⟨Z2054,Z5658,Z2054,Z2054⟩,⟨Z2840,(R (R Z7308 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨Z599,(R Z4292 u106 106),Z599,Z599⟩,⟨Z1431,(R Z5221 u127 127),Z1431,Z1431⟩,⟨(R u107 Z2241 107),(R (R Z5832 u102 102) u124 124),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u107 Z3041 107),(R (R Z7385 u16 16) u80 80),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z962 u23 23),(R Z4560 u102 102),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u87 Z1606 87),(R Z5360 u124 124),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R Z2484 u80 80),(R (R Z6765 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3418,(R Z7485 u64 64),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z174,Z3710,(R Z7677 u64 64),Z174⟩,⟨Z1113,(R Z4858 u127 127),Z1113,Z1113⟩,⟨Z1881,(R (R Z5599 u26 26) u90 90),Z1881,Z1881⟩,⟨Z2673,Z7077,Z2673,Z2673⟩⟩,⟨⟨(R u70 Z382 70),Z3984,(R Z7836 u64 64),(R u70 Z382 70)⟩,⟨Z1245,(R Z4994 u102 102),Z1245,Z1245⟩,⟨Z2072,(R Z5714 u124 124),Z2072,Z2072⟩,⟨Z2869,(R (R Z7325 u16 16) u80 80),Z2869,Z2869⟩⟩,⟨⟨(R u109 Z657 109),(R Z4366 u127 127),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1468,(R Z5257 u127 127),Z1468,Z1468⟩,⟨(R u45 Z2299 45),(R (R Z6170 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 Z3151 109),Z7405,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z996,(R Z4632 u102 102),Z996,Z996⟩,⟨Z1653,(R Z5393 u102 102),Z1653,Z1653⟩,⟨(R u113 Z2512 113),Z6781,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3491,Z7529,Z3491,Z3491⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31646 ok31646)
