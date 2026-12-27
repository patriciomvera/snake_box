import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1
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
private def s26779 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 1116991671687872540) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4362477613) (lf 1071984268823871592) (lf 4362477613) (lf 4362477613)) (node (lf 4280059004650550607940) (lf 11409817642) (lf 4280059004650550607940) (lf 4280059004650550607940)) (lf 1085498367650955440)) (node (node (lf 13624270987) (lf 9150539918246993887276) (lf 13624270987) (lf 13624270987)) (node (lf 1515577) (lf 6567779557548658819084) (lf 1515577) (lf 1515577)) (node (lf 2056403) (lf 8707691955289546227748) (lf 2056403) (lf 2056403)) (lf 1121530463204868280)) (node (node (lf 14564139169) (lf 8265069196502723313736) (lf 14564139169) (lf 14564139169)) (node (lf 35738222010417) (lf 90170692059172) (lf 35738222010417) (lf 35738222010417)) (node (lf 7852630117) (lf 9002839867066505691184) (lf 7852630117) (lf 7852630117)) (lf 3162411)) (node (node (lf 1044936280432214152) (lf 950362885400789012) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 15772246155) (lf 6493992585651732906004) (lf 15772246155) (lf 15772246155)) (node (lf 68727060930605) (lf 9003074060844199149628) (lf 68727060930605) (lf 68727060930605)) (lf 864790095440904244))) (node (node (node (lf 1089541) (lf 1135017065582231580) (lf 1089541) (lf 1089541)) (node (lf 33538930286643) (lf 738678308946083848) (lf 33538930286643) (lf 33538930286643)) (node (lf 974919) (lf 1098976176351641650) (lf 974919) (lf 974919)) (lf 139104933028083)) (node (node (lf 11543879812) (lf 9298023803242437673012) (lf 11543879812) (lf 11543879812)) (node (lf 12819341483) (lf 8560054939110678544396) (lf 12819341483) (lf 12819341483)) (node (lf 15101305045) (lf 96768163708966) (lf 15101305045) (lf 15101305045)) (lf 563017031416119356)) (node (node (lf 15033958561) (lf 8855446074954330406990) (lf 15033958561) (lf 15033958561)) (node (lf 869298094524989600) (lf 765703205647892518) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 7047274567) (lf 114361021104176) (lf 7047274567) (lf 7047274567)) (lf 3293509)) (node (node (lf 59927477723179) (lf 14161313828) (lf 59927477723179) (lf 59927477723179)) (node (lf 60478508884038) (lf 9002803822876323872788) (lf 60478508884038) (lf 60478508884038)) (node (lf 1957999) (lf 8707908152260916215888) (lf 1957999) (lf 1957999)) (lf 1008913531800387648))) (node (node (node (lf 13221666949) (lf 1144037459110920220) (lf 13221666949) (lf 13221666949)) (node (lf 33538661720085) (lf 87970460827660) (lf 33538661720085) (lf 33538661720085)) (node (lf 1777753) (lf 13154648132) (lf 1777753) (lf 1777753)) (lf 9298276040563618513108)) (node (node (lf 369322658980069395) (lf 9298239976024551850036) (lf 369322658980069395) (lf 369322658980069395)) (node (lf 1126004373065187482) (lf 97865930522636) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 1013431976714764448) (lf 8707664936990316838954) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 69827176611950)) (node (node (lf 15369347237) (lf 9150666047623862812768) (lf 15369347237) (lf 15369347237)) (node (lf 1630279) (lf 11812323376) (lf 1630279) (lf 1630279)) (node (lf 13282196222757368004680) (lf 12752142386) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 107213926793244)) (node (node (lf 95119232770189) (lf 1062965522482430002) (lf 95119232770189) (lf 95119232770189)) (node (lf 7583965263) (lf 12751896596) (lf 7583965263) (lf 7583965263)) (lf 1144046262788374734) (lf 1135023667417153620))) (node (node (node (lf 1188989884648439812) (lf 7379562415175108132908) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 101716973625493) (lf 81373255860236) (lf 101716973625493) (lf 101716973625493)) (node (lf 2040025) (lf 8707628904894762926116) (lf 2040025) (lf 2040025)) (lf 2039929)) (node (node (lf 954862087049461892) (lf 9371873836529263165504) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11658900736126696718380) (lf 12751831052) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 1876131) (lf 9003056036550084984874) (lf 1876131) (lf 1876131)) (lf 3293443)) (node (node (lf 15637733513) (lf 950373879980359692) (lf 15637733513) (lf 15637733513)) (node (lf 114912455614601) (lf 1062963870799069264) (lf 114912455614601) (lf 114912455614601)) (node (lf 9150666052579048063176) (lf 8560172056890246201400) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 136352529055772)) (node (node (lf 8707709976289488486564) (lf 14161510460) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 132505178595529) (lf 765703206855852070) (lf 132505178595529) (lf 132505178595529)) (lf 508967238012370992) (lf 810742494416699420)))) (node (node (node (node (lf 1335429) (lf 927847081589604380) (lf 1335429) (lf 1335429)) (node (lf 12953460909) (lf 15839518828) (lf 12953460909) (lf 12953460909)) (node (lf 134704738771093) (lf 104465417109552) (lf 134704738771093) (lf 134704738771093)) (lf 16577896691)) (node (node (lf 1155085) (lf 9298167914032467279916) (lf 1155085) (lf 1155085)) (node (lf 66524816023605) (lf 7674584201973245181964) (lf 66524816023605) (lf 66524816023605)) (node (lf 2056347) (lf 8707709969688055742500) (lf 2056347) (lf 2056347)) (lf 16980599027)) (node (node (lf 972878684649324680) (lf 8855392028460266979400) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 4362534960) (lf 103364831592508) (lf 4362534960) (lf 4362534960)) (node (lf 6778560549) (lf 8707709976285125509168) (lf 6778560549) (lf 6778560549)) (lf 3227955)) (node (node (lf 15772000427) (lf 1071972719723921428) (lf 15772000427) (lf 15772000427)) (node (lf 7315529741) (lf 7674584206371291693076) (lf 7315529741) (lf 7315529741)) (node (lf 132507057873069) (lf 936856487383924804) (lf 132507057873069) (lf 132507057873069)) (lf 1008913530995081268))) (node (node (node (lf 1409392645) (lf 1080977167783411740) (lf 1409392645) (lf 1409392645)) (node (lf 33538661834789) (lf 1044923083607834632) (lf 33538661834789) (lf 33538661834789)) (node (lf 1777863) (lf 936849888300892216) (lf 1777863) (lf 1777863)) (lf 139104664576181)) (node (node (lf 13825597578) (lf 9298059832039456702516) (lf 13825597578) (lf 13825597578)) (node (lf 12685041819) (lf 6567833600744187363340) (lf 12685041819) (lf 12685041819)) (node (lf 1843423) (lf 103365233573926) (lf 1843423) (lf 1843423)) (lf 139105067245805)) (node (node (lf 1351843) (lf 9150666037728258162766) (lf 1351843) (lf 1351843)) (node (lf 1663171) (lf 846770197963964458) (lf 1663171) (lf 1663171)) (node (lf 15638257863) (lf 8781713125362212110384) (lf 15638257863) (lf 15638257863)) (lf 3195235)) (node (node (lf 59926672416805) (lf 1062965521677123622) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912858267791) (lf 7674647256766074994708) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584211023) (lf 9003074071839315427408) (lf 7584211023) (lf 7584211023)) (lf 1116999922857476160))) (node (node (node (lf 2617319431) (lf 1135043453861691420) (lf 2617319431) (lf 2617319431)) (node (lf 103916265447603) (lf 104463135244300) (lf 103916265447603) (lf 103916265447603)) (node (lf 6510288969) (lf 15570567272) (lf 6510288969) (lf 6510288969)) (lf 9298262528114529304756)) (node (node (lf 12013723795) (lf 7600959383852160712768) (lf 12013723795) (lf 12013723795)) (node (lf 1548349) (lf 8707691942095406694412) (lf 1548349) (lf 1548349)) (node (lf 876645) (lf 101166478721066) (lf 876645) (lf 876645)) (lf 69827176611950)) (node (node (lf 1368103) (lf 9372063005305799114848) (lf 1368103) (lf 1368103)) (node (lf 15503794375) (lf 1071957875914293304) (lf 15503794375) (lf 15503794375)) (node (lf 16175145191) (lf 114361155321906) (lf 16175145191) (lf 16175145191)) (lf 107215269134364)) (node (node (lf 130303739125901) (lf 950362887816708152) (lf 130303739125901) (lf 130303739125901)) (node (lf 6510223439) (lf 130851816718356) (lf 6510223439) (lf 6510223439)) (lf 62129856946281) (lf 1117015865977405536))) (node (node (node (lf 1122437) (lf 8855301941074556616748) (lf 1122437) (lf 1122437)) (node (lf 134702859460757) (lf 792721504743063564) (lf 134702859460757) (lf 134702859460757)) (node (lf 1007691) (lf 6936768495413189017636) (lf 1007691) (lf 1007691)) (lf 545000433883217976)) (node (node (lf 10134659209) (lf 9298113881832055013440) (lf 10134659209) (lf 10134659209)) (node (lf 16980123837) (lf 8560226075896518934540) (lf 16980123837) (lf 16980123837)) (node (lf 1892515) (lf 130853293113386) (lf 1892515) (lf 1892515)) (lf 3211529)) (node (node (lf 12416491657) (lf 14966423564) (lf 12416491657) (lf 12416491657)) (node (lf 128106595131529) (lf 15973073006) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449960491) (lf 114361557975096) (lf 7449960491) (lf 7449960491)) (lf 810742501865848876)) (node (node (lf 8707709976289488437388) (lf 130856045232238) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 123159329751240) (lf 1044926383753330726) (lf 123159329751240) (lf 123159329751240)) (lf 132507192107185) (lf 954857684640038940)))) (node (node (node (node (lf 1335431) (lf 1116998268757737500) (lf 1335431) (lf 1335431)) (node (lf 131954281685164) (lf 720652915320127496) (lf 131954281685164) (lf 131954281685164)) (node (lf 134704470204565) (lf 1062946279820984368) (lf 134704470204565) (lf 134704470204565)) (lf 9224480056519836713138)) (node (node (lf 237581) (lf 9298276000423524368428) (lf 237581) (lf 237581)) (node (lf 1515701) (lf 8560036924712169029644) (lf 1515701) (lf 1515701)) (node (lf 8389402717) (lf 107763145932836) (lf 8389402717) (lf 8389402717)) (lf 17114816747)) (node (node (lf 237595) (lf 9371954905720602493000) (lf 237595) (lf 237595)) (node (lf 106115691323553) (lf 129753110659180) (lf 106115691323553) (lf 106115691323553)) (node (lf 15638241445) (lf 1098982774495150128) (lf 15638241445) (lf 15638241445)) (lf 3178809)) (node (node (lf 26941055131685) (lf 130856044986478) (lf 26941055131685) (lf 26941055131685)) (node (lf 486432745187737612) (lf 91269397528596) (lf 486432745187737612) (lf 486432745187737612)) (node (lf 139104396091565) (lf 15973466222) (lf 139104396091565) (lf 139104396091565)) (lf 1144013272338382900))) (node (node (node (lf 9463472261) (lf 1008922871206674460) (lf 9463472261) (lf 9463472261)) (node (lf 64324987412517) (lf 855780695350837256) (lf 64324987412517) (lf 64324987412517)) (node (lf 2023635) (lf 104466222415932) (lf 2023635) (lf 2023635)) (lf 139104933028021)) (node (node (lf 5435924489) (lf 8855392017465150701620) (lf 5435924489) (lf 5435924489)) (node (lf 12819259563) (lf 7231916387398939181068) (lf 12819259563) (lf 12819259563)) (node (lf 53332488683600) (lf 9003056034351061729318) (lf 53332488683600) (lf 53332488683600)) (lf 139104664395965)) (node (node (lf 1351717) (lf 9150593983432754987092) (lf 1351717) (lf 1351717)) (node (lf 125908377215173) (lf 1071950179332898858) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040911015) (lf 134152230699056) (lf 16040911015) (lf 16040911015)) (lf 3342697)) (node (node (lf 33538124849165) (lf 14161362986) (lf 33538124849165) (lf 33538124849165)) (node (lf 8781650092566125297862) (lf 6936804515414115024916) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203907735783) (lf 8781713156148537688168) (lf 140203907735783) (lf 140203907735783)) (lf 954873085252239432))) (node (node (node (lf 13355786375) (lf 7379508371979579588652) (lf 13355786375) (lf 13355786375)) (node (lf 103915996995749) (lf 9530605580) (lf 103915996995749) (lf 103915996995749)) (node (lf 14564368585) (lf 15973220462) (lf 14564368585) (lf 14564368585)) (lf 991351)) (node (node (lf 46731190509573) (lf 9150485886046581620800) (lf 46731190509573) (lf 46731190509573)) (node (lf 35738221912093) (lf 7231970430594467725324) (lf 35738221912093) (lf 35738221912093)) (node (lf 942187) (lf 12752076842) (lf 942187) (lf 942187)) (lf 1148555360443547838)) (node (node (lf 12416508069) (lf 9372081028500401651824) (lf 12416508069) (lf 12416508069)) (node (lf 15503777927) (lf 12617629756) (lf 15503777927) (lf 15503777927)) (node (lf 136905372803301) (lf 129754318340146) (lf 136905372803301) (lf 136905372803301)) (lf 113262784528412)) (node (node (lf 103915728511117) (lf 1062965522885083192) (lf 103915728511117) (lf 103915728511117)) (node (lf 663625) (lf 801730904363253796) (lf 663625) (lf 663625)) (lf 62129856913457) (lf 1135030264486920288))) (node (node (node (lf 2885787659) (lf 8265042159511796252716) (lf 2885787659) (lf 2885787659)) (node (lf 9002857885867424759956) (lf 104464343203852) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1827037) (lf 6789203550022498926628) (lf 1827037) (lf 1827037)) (lf 136905641238745)) (node (node (lf 10805747849) (lf 9298167925027583557696) (lf 10805747849) (lf 10805747849)) (node (lf 106115557138605) (lf 127552744914956) (lf 106115557138605) (lf 106115557138605)) (node (lf 1990851) (lf 8560090987698906873904) (lf 1990851) (lf 1990851)) (lf 3277077)) (node (node (lf 15637881009) (lf 116011094360124) (lf 15637881009) (lf 15637881009)) (node (lf 8560226109437932765320) (lf 792721505279934484) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906726059) (lf 130854232637496) (lf 15906726059) (lf 15906726059)) (lf 864785690951942188)) (node (node (lf 7449436199) (lf 1062965523690389572) (lf 7449436199) (lf 7449436199)) (node (lf 696403) (lf 792727003643379754) (lf 696403) (lf 696403)) (lf 132507057856721) (lf 1135001672419213340)))) (node (node (node (node (lf 1597579) (lf 954873077803057180) (lf 1597579) (lf 1597579)) (node (lf 16308936883) (lf 792711608869978120) (lf 16308936883) (lf 16308936883)) (node (lf 9002984002601856041108) (lf 828760198708920370) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 66528305913909)) (node (node (lf 9463480452) (lf 7822284277342989189172) (lf 9463480452) (lf 9463480452)) (node (lf 16711688377) (lf 6789167508031340363788) (lf 16711688377) (lf 16711688377)) (node (lf 6241820701) (lf 9003074047650059616292) (lf 6241820701) (lf 6241820701)) (lf 2072701)) (node (node (lf 414347110381682700) (lf 9372062992111659581512) (lf 414347110381682700) (lf 414347110381682700)) (node (lf 7121298999747529801888) (lf 747687707626749988) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 16443547845) (lf 107763951239216) (lf 16443547845) (lf 16443547845)) (lf 3350935)) (node (node (lf 33538124898341) (lf 950373881590972452) (lf 33538124898341) (lf 33538124898341)) (node (lf 1695823) (lf 6567833605142233874452) (lf 1695823) (lf 1695823)) (node (lf 1080994218402152620) (lf 127556503011396) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 927847087293972544))) (node (node (node (lf 10000375941) (lf 1144030862041055260) (lf 10000375941) (lf 10000375941)) (node (lf 64325524332597) (lf 8707800026287440527368) (lf 64325524332597) (lf 64325524332597)) (node (lf 2023623) (lf 12617777212) (lf 2023623) (lf 2023623)) (lf 139104664461525)) (node (node (lf 5368807432) (lf 9150593965840568942644) (lf 5368807432) (lf 5368807432)) (node (lf 12013887643) (lf 6789203536828359393292) (lf 12013887643) (lf 12013887643)) (node (lf 123709890896033) (lf 6936768498711723900970) (lf 123709890896033) (lf 123709890896033)) (lf 1139548160517701820)) (node (node (lf 10773348927598900822020) (lf 9298239993616737894484) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 954873085387358340) (lf 846773496498847792) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1908841) (lf 9002839868166017318962) (lf 1908841) (lf 1908841)) (lf 3252619)) (node (node (lf 103915728511147) (lf 14161412144) (lf 103915728511147) (lf 103915728511147)) (node (lf 8781650092016033906830) (lf 101165002326036) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203773452495) (lf 130857722298476) (lf 140203773452495) (lf 140203773452495)) (lf 1008922877850550356))) (node (node (node (lf 11208417415) (lf 8855247897879028072492) (lf 11208417415) (lf 11208417415)) (node (lf 134702322573477) (lf 6789068428839538032652) (lf 134702322573477) (lf 134702322573477)) (node (lf 16711950553) (lf 6567806592340562624548) (lf 16711950553) (lf 16711950553)) (lf 16712130791)) (node (node (lf 14295408787) (lf 8265069192104676802624) (lf 14295408787) (lf 14295408787)) (node (lf 68723570810925) (lf 103363488743436) (lf 68723570810925) (lf 68723570810925)) (node (lf 1892581) (lf 8707800044979138199594) (lf 1892581) (lf 1892581)) (lf 3162371)) (node (node (lf 11879637129) (lf 950362884863918092) (lf 11879637129) (lf 11879637129)) (node (lf 57729796874309) (lf 1556622) (lf 57729796874309) (lf 57729796874309)) (node (lf 136905372803273) (lf 8707709980683172020280) (lf 136905372803273) (lf 136905372803273)) (lf 123158389325852)) (node (node (lf 130304812884133) (lf 14966784056) (lf 130304812884133) (lf 130304812884133)) (node (lf 6510223433) (lf 936838893184614436) (lf 6510223433) (lf 6510223433)) (lf 62129722499121) (lf 1144046259834699888))) (node (node (node (lf 11476770955) (lf 9150512896649229615148) (lf 11476770955) (lf 11476770955)) (node (lf 3825623079) (lf 1062937482385784844) (lf 3825623079) (lf 3825623079)) (node (lf 1810587) (lf 9002812838871671652388) (lf 1810587) (lf 1810587)) (lf 1121531563521933496)) (node (node (lf 14563844233) (lf 9372026958916594040896) (lf 14563844233) (lf 14563844233)) (node (lf 1135012671898681516) (lf 134149814779916) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 7315726437) (lf 6936804530807277813808) (lf 7315726437) (lf 7315726437)) (lf 3227941)) (node (node (lf 1044936280432230564) (lf 1826958) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1663051) (lf 1062937482922655764) (lf 1663051) (lf 1663051)) (node (lf 15772246187) (lf 107764756545596) (lf 15772246187) (lf 15772246187)) (lf 1008913530458210348)) (node (node (lf 7583703085) (lf 14966882372) (lf 7583703085) (lf 7583703085)) (node (lf 1990867) (lf 882798996190953514) (lf 1990867) (lf 1990867)) (lf 1085498367919587536) (lf 927840484519739420))))) (node (node (node (node (node (lf 1106053) (lf 1135006070465789980) (lf 1106053) (lf 1106053)) (node (lf 62126769446957) (lf 15570985064) (lf 62126769446957) (lf 62126769446957)) (node (lf 3394597273064513765396) (lf 801737501433020464) (lf 3394597273064513765396) (lf 3394597273064513765396)) (lf 1085497268139327664)) (node (node (lf 11476885643) (lf 9298113870836938735660) (lf 11476885643) (lf 11476885643)) (node (lf 4362543157) (lf 6789140486433576091660) (lf 4362543157) (lf 4362543157)) (node (lf 1728667) (lf 9002839860469435924516) (lf 1728667) (lf 1728667)) (lf 2056315)) (node (node (lf 828750302433935496) (lf 8855365006862502707272) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 35738154893360) (lf 91270203686950) (lf 35738154893360) (lf 35738154893360)) (node (lf 7315693637) (lf 101166881374256) (lf 7315693637) (lf 7315693637)) (lf 3244331)) (node (node (lf 1400875) (lf 950367283447365652) (lf 1400875) (lf 1400875)) (node (lf 1053955576127045770) (lf 6567779561946705330196) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7584194605) (lf 129754989428796) (lf 7584194605) (lf 7584194605)) (lf 878307492533633076))) (node (node (node (lf 1409359877) (lf 1144024264971190300) (lf 1409359877) (lf 1409359877)) (node (lf 31339638579237) (lf 765699906710355976) (lf 31339638579237) (lf 31339638579237)) (node (lf 64877092290630) (lf 11946688562) (lf 64877092290630) (lf 64877092290630)) (lf 136905641320661)) (node (node (lf 9597698182) (lf 9371810779537410097204) (lf 9597698182) (lf 9597698182)) (node (lf 12819341467) (lf 8707628891700623392780) (lf 12819341467) (lf 12819341467)) (node (lf 16980386013) (lf 8560090982201348735014) (lf 16980386013) (lf 16980386013)) (lf 563017031415988284)) (node (node (lf 303139) (lf 9150593980134220103758) (lf 303139) (lf 303139)) (node (lf 565315) (lf 846767998940708902) (lf 565315) (lf 565315)) (node (lf 7047274535) (lf 8707908134668730171440) (lf 7047274535) (lf 7047274535)) (lf 3342661)) (node (node (lf 59926403964941) (lf 14966620196) (lf 59926403964941) (lf 59926403964941)) (node (lf 131405666967755) (lf 96766955749396) (lf 131405666967755) (lf 131405666967755)) (node (lf 7584211051) (lf 8781695128555888640080) (lf 7584211051) (lf 7584211051)) (lf 1080969474624847936))) (node (node (node (lf 13221798021) (lf 1117024657037197340) (lf 13221798021) (lf 13221798021)) (node (lf 64325524299813) (lf 765690011374141452) (lf 64325524299813) (lf 64325524299813)) (node (lf 6510288981) (lf 13959954512) (lf 6510288981) (lf 6510288981)) (lf 9298276040563618513076)) (node (node (lf 10134659219) (lf 9372026952319524274228) (lf 10134659219) (lf 10134659219)) (node (lf 1126004373065121946) (lf 6936804511016068513804) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 1013431976714698912) (lf 97867943788586) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 8523825270)) (node (node (lf 12148056197) (lf 9298240000213807661152) (lf 12148056197) (lf 12148056197)) (node (lf 5302198343) (lf 846774596010475570) (lf 5302198343) (lf 5302198343)) (node (lf 13282196226605860044872) (lf 8560172053591711318066) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 98966985670684)) (node (node (lf 130303739125925) (lf 1062972119552196658) (lf 130303739125925) (lf 130303739125925)) (node (lf 663631) (lf 114359142055956) (lf 663631) (lf 663631)) (lf 1144046262788341966) (lf 1144030866671910996))) (node (node (node (lf 1122439) (lf 7600923344060025405484) (lf 1122439) (lf 1122439)) (node (lf 134702591025317) (lf 738678309214519308) (lf 134702591025317) (lf 134702591025317)) (node (lf 761931) (lf 93469494558756) (lf 761931) (lf 761931)) (lf 66528306077753)) (node (node (lf 1237139) (lf 8265096213702441074752) (lf 1237139) (lf 1237139)) (node (lf 11658900734476825231388) (lf 7674728317161321299980) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 1925351) (lf 127554758180906) (lf 1925351) (lf 1925351)) (lf 3318163)) (node (node (lf 12416589989) (lf 1004417075508805644) (lf 12416589989) (lf 12416589989)) (node (lf 119311039013061) (lf 1098992667818098768) (lf 119311039013061) (lf 119311039013061)) (node (lf 1925227) (lf 107764488110136) (lf 1925227) (lf 1925227)) (lf 138549404860444)) (node (node (lf 8707655931444491223180) (lf 14966816828) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 132506252353743) (lf 792724804620124198) (lf 132506252353743) (lf 132506252353743)) (lf 508966138500743216) (lf 864785690750451740)))) (node (node (node (node (lf 1597573) (lf 954868679756480540) (lf 1597573) (lf 1597573)) (node (lf 16174686381) (lf 1099009165123027054) (lf 16174686381) (lf 16174686381)) (node (lf 134705007206597) (lf 882802294725836848) (lf 134705007206597) (lf 134705007206597)) (lf 16846332147)) (node (node (lf 106507) (lf 9371954890327439704108) (lf 106507) (lf 106507)) (node (lf 1405189058732695604) (lf 8707601870102859120652) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 9224371956932425629850) (lf 9002857874867945439268) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 16980599019)) (node (node (lf 972878685320429704) (lf 8855446071655795523656) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 106115691421857) (lf 12751995022) (lf 106115691421857) (lf 106115691421857)) (node (lf 15906709733) (lf 9002857881465015205936) (lf 15906709733) (lf 15906709733)) (lf 3277107)) (node (node (lf 15771984011) (lf 1098994317488193556) (lf 15771984011) (lf 15771984011)) (node (lf 7315431437) (lf 8707601874500905631764) (lf 7315431437) (lf 7315431437)) (node (lf 139104127639725) (lf 13960200272) (lf 139104127639725) (lf 139104127639725)) (lf 1116999922052169780))) (node (node (node (lf 2483134469) (lf 1117005965339246620) (lf 2483134469) (lf 2483134469)) (node (lf 33538661834773) (lf 1062937482117349384) (lf 33538661834773) (lf 33538661834773)) (node (lf 2023641) (lf 1044936279357980728) (lf 2023641) (lf 2023641)) (lf 134706483601589)) (node (node (lf 13825597574) (lf 9371846808334429126708) (lf 13825597574) (lf 13825597574)) (node (lf 16845873331) (lf 6789194529629104635916) (lf 16845873331) (lf 16845873331)) (node (lf 1827023) (lf 12752044070) (lf 1827023) (lf 1827023)) (lf 139105067245757)) (node (node (lf 1368227) (lf 9298239990318203011150) (lf 1368227) (lf 1368227)) (node (lf 1613893) (lf 104465014308906) (lf 1613893) (lf 1613893)) (node (lf 15638257831) (lf 9003074054247129382960) (lf 15638257831) (lf 15638257831)) (lf 3342691)) (node (node (lf 33538393350157) (lf 1071972720931880998) (lf 33538393350157) (lf 33538393350157)) (node (lf 131405666967695) (lf 8707664924895688933396) (lf 131405666967695) (lf 131405666967695)) (node (lf 8523735119) (lf 129756331606096) (lf 8523735119) (lf 8523735119)) (lf 1135012670153392192))) (node (node (node (lf 4764803079) (lf 1144050653250650140) (lf 4764803079) (lf 4764803079)) (node (lf 101716973740197) (lf 936826797214531596) (lf 101716973740197) (lf 101716973740197)) (node (lf 8120967257) (lf 1071986464424575084) (lf 8120967257) (lf 8120967257)) (lf 9298276040562678857908)) (node (node (lf 7748434236364146507923) (lf 7822320312737077985344) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35738221977645) (lf 9002839847275296391180) (lf 35738221977645) (lf 35738221977645)) (node (lf 942181) (lf 7674692304856976687146) (lf 942181) (lf 942181)) (lf 140204578889919)) (node (node (lf 15503515783) (lf 9372081019704308629600) (lf 15503515783) (lf 15503515783)) (node (lf 13490512007) (lf 1098979473678565432) (lf 13490512007) (lf 13490512007)) (node (lf 136904835915977) (lf 8781695112063214223410) (lf 136904835915977) (lf 136904835915977)) (lf 109962102112284)) (node (node (lf 103915728511141) (lf 116011228921912) (lf 103915728511141) (lf 103915728511141)) (node (lf 7583965263) (lf 134150351650836) (lf 7583965263) (lf 7583965263)) (lf 62129856946257) (lf 1135030259721961507))) (node (node (node (lf 13490004101) (lf 9150449846254446313516) (lf 13490004101) (lf 13490004101)) (node (lf 134702322458773) (lf 801728703997820940) (lf 134702322458773) (lf 134702322458773)) (node (lf 614427) (lf 8707655926492527198244) (lf 614427) (lf 614427)) (lf 545000433077911608)) (node (node (lf 12416376981) (lf 9371900858127027437632) (lf 12416376981) (lf 12416376981)) (node (lf 12685058221) (lf 8707800028486463782924) (lf 12685058221) (lf 12685058221)) (node (lf 1990891) (lf 134151828045866) (lf 1990891) (lf 1990891)) (lf 3293449)) (node (node (lf 15637880997) (lf 116008410005524) (lf 15637880997) (lf 15637880997)) (node (lf 128107132035209) (lf 738678309751390228) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040960235) (lf 8781695115361749106744) (lf 16040960235) (lf 16040960235)) (lf 878300894926897196)) (node (node (lf 3288686631) (lf 1728702) (lf 3288686631) (lf 3288686631)) (node (lf 131955422773448) (lf 1062940782262845478) (lf 131955422773448) (lf 131955422773448)) (lf 132507192074449) (lf 1008900880973791260)))) (node (node (node (node (lf 1597575) (lf 1135012667535654940) (lf 1597575) (lf 1597575)) (node (lf 1466419) (lf 7674476113383164837896) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834406084) (lf 1071953479075741744) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 2007157)) (node (node (lf 368653) (lf 9372062976718496792620) (lf 368653) (lf 368653)) (node (lf 16711622837) (lf 91268860657676) (lf 16711622837) (lf 16711622837)) (node (lf 6510321693) (lf 8707800041680603316260) (lf 6510321693) (lf 6510321693)) (lf 2089211)) (node (node (lf 1269907) (lf 9150666034429723279432) (lf 1269907) (lf 1269907)) (node (lf 106115557171377) (lf 130852622286958) (lf 106115557171377) (lf 106115557171377)) (node (lf 16443613413) (lf 12752126000) (lf 16443613413) (lf 16443613413)) (lf 3195197)) (node (node (lf 33538393350187) (lf 1826976) (lf 33538393350187) (lf 33538393350187)) (node (lf 486439342660206604) (lf 6494019607249497178132) (lf 486439342660206604) (lf 486439342660206604)) (node (lf 139104127590573) (lf 16376119412) (lf 139104127590573) (lf 139104127590573)) (lf 1144021519816441908))) (node (node (node (lf 10000343173) (lf 1080980466318344220) (lf 10000343173) (lf 10000343173)) (node (lf 64324987412501) (lf 7674638242969750470664) (lf 64324987412501) (lf 64324987412501)) (node (lf 1728663) (lf 936852087324147772) (lf 1728663) (lf 1728663)) (lf 136905641205973)) (node (node (lf 5436219405) (lf 9298113875234985246772) (lf 5436219405) (lf 5436219405)) (node (lf 12819259547) (lf 8707655913298387664908) (lf 12819259547) (lf 12819259547)) (node (lf 6510313560) (lf 127554489745446) (lf 6510313560) (lf 6510313560)) (lf 1139548161054703836)) (node (node (lf 10773132750418740527108) (lf 9298167936022699835476) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 117111478853765) (lf 11409670186) (lf 117111478853765) (lf 117111478853765)) (node (lf 16577781927) (lf 6936804531906789441586) (lf 16577781927) (lf 16577781927)) (lf 3285391)) (node (node (lf 59927477723173) (lf 950362887279837232) (lf 59927477723173) (lf 59927477723173)) (node (lf 8191291231262545068174) (lf 7674674278363839266836) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507192058063) (lf 129757942218856) (lf 132507192058063) (lf 132507192058063)) (lf 1135017070347386952))) (node (node (node (lf 10134610055) (lf 7600869300864496861228) (lf 10134610055) (lf 10134610055)) (node (lf 103915996995733) (lf 6272559594774731063308) (lf 103915996995733) (lf 103915996995733)) (node (lf 16711885013) (lf 16375873652) (lf 16711885013) (lf 16711885013)) (lf 1040503)) (node (node (lf 46732801187861) (lf 9298059838636526469184) (lf 46732801187861) (lf 46732801187861)) (node (lf 68723839311917) (lf 7674692288364302270476) (lf 68723839311917) (lf 68723839311917)) (node (lf 876611) (lf 8560172049193664806954) (lf 876611) (lf 876611)) (lf 1148555359906676926)) (node (node (lf 11208532105) (lf 9372081032898448162936) (lf 11208532105) (lf 11208532105)) (node (lf 8486430125394151096454) (lf 107764891369540) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175145189) (lf 130853829984306) (lf 16175145189) (lf 16175145189)) (lf 116559171977244)) (node (node (lf 130304812916909) (lf 1071972722139840568) (lf 130304812916909) (lf 130304812916909)) (node (lf 7584096337) (lf 828752502127525924) (lf 7584096337) (lf 7584096337)) (lf 62129856716849) (lf 1144037463741677664))) (node (node (node (lf 333289463914528779) (lf 9150485875051465343020) (lf 333289463914528779) (lf 333289463914528779)) (node (lf 9002839869819446395028) (lf 882793497290637324) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1810643) (lf 6936777502612443775012) (lf 1810643) (lf 1810643)) (lf 136905641238713)) (node (node (lf 12416458901) (lf 9371954901322555981888) (lf 12416458901) (lf 12416458901)) (node (lf 139101174472885) (lf 9003074034455920082956) (lf 139101174472885) (lf 139101174472885)) (node (lf 1990819) (lf 8707664940288851722288) (lf 1990819) (lf 1990819)) (lf 3293461)) (node (node (lf 15637815433) (lf 114358739427408) (lf 15637815433) (lf 15637815433)) (node (lf 8560262138234951729288) (lf 801728704534691860) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16846282987) (lf 134152767569976) (lf 16846282987) (lf 16846282987)) (lf 878307491996762156)) (node (node (lf 1450033) (lf 1071972722945146948) (lf 1450033) (lf 1450033)) (node (lf 679955) (lf 801734202898137130) (lf 679955) (lf 679955)) (lf 132507057856689) (lf 1144008871808172060)))) (node (node (node (node (lf 1335443) (lf 1008916274136809500) (lf 1335443) (lf 1335443)) (node (lf 16308920467) (lf 104463135211528) (lf 16308920467) (lf 16308920467)) (node (lf 9003002017000365523092) (lf 936846589766008882) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 68727329169461)) (node (node (lf 94567463469188) (lf 8265006135112823734324) (lf 94567463469188) (lf 94567463469188)) (node (lf 16711688377) (lf 6936741460621285212172) (lf 16711688377) (lf 16711688377)) (node (lf 1024093) (lf 129753378816036) (lf 1024093) (lf 1024093)) (lf 68727732019261)) (node (node (lf 414364153013288980) (lf 9372081006510169096264) (lf 414364153013288980) (lf 414364153013288980)) (node (lf 869299194305118384) (lf 846766899429081124) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16443547813) (lf 8560226095687728234544) (lf 16443547813) (lf 16443547813)) (lf 3178821)) (node (node (lf 24741897609229) (lf 1004417077119418404) (lf 24741897609229) (lf 24741897609229)) (node (lf 495439944778072134) (lf 6789194534027151147028) (lf 495439944778072134) (lf 495439944778072134)) (node (lf 1135039063399415980) (lf 129755526299716) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 954868685058244672))) (node (node (node (lf 11074117765) (lf 1080987063388209180) (lf 11074117765) (lf 11074117765)) (node (lf 31339638464533) (lf 114358336749576) (lf 31339638464533) (lf 31339638464533)) (node (lf 1630359) (lf 1556640) (lf 1630359) (lf 1630359)) (lf 139104664461493)) (node (node (lf 5369102348) (lf 9298167918430513791028) (lf 5369102348) (lf 5369102348)) (node (lf 16845791403) (lf 8560090967907697573900) (lf 16845791403) (lf 16845791403)) (node (lf 123709622460577) (lf 8707655929791062081578) (lf 123709622460577) (lf 123709622460577)) (lf 9335178535360133824700)) (node (node (lf 88255274414894044026257412) (lf 9372026969911710318676) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1026930679425286276) (lf 104465416962096) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66528037642313) (lf 101167015591986) (lf 66528037642313) (lf 66528037642313)) (lf 3187075)) (node (node (lf 97318390292621) (lf 14966718512) (lf 97318390292621) (lf 97318390292621)) (node (lf 1712209) (lf 8707709960891962720276) (lf 1712209) (lf 1712209)) (node (lf 9372026984762366017742) (lf 134156257230956) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 1080980471888609364))) (node (node (node (lf 13356032135) (lf 9150395803058917769260) (lf 13356032135) (lf 13356032135)) (node (lf 134702322573461) (lf 6936642381429482881036) (lf 134702322573461) (lf 134702322573461)) (node (lf 1843417) (lf 6789167521225479897124) (lf 1843417) (lf 1843417)) (lf 17114783987)) (node (node (lf 12147925125) (lf 8855365002464456196160) (lf 12147925125) (lf 12147925125)) (node (lf 68723570810909) (lf 882809989965053964) (lf 68723570810909) (lf 68723570810909)) (node (lf 1925349) (lf 114360618450986) (lf 1925349) (lf 1925349)) (lf 3195139)) (node (node (lf 15637815463) (lf 116011228561420) (lf 15637815463) (lf 15637815463)) (node (lf 57729259970569) (lf 936856484162699332) (lf 57729259970569) (lf 57729259970569)) (node (lf 16712081641) (lf 9002857885863061717048) (lf 16712081641) (lf 16712081641)) (lf 131952334995484)) (node (node (lf 130303739076749) (lf 950367286131720252) (lf 130303739076749) (lf 130303739076749)) (node (lf 7583965257) (lf 1062939682751217700) (lf 7583965257) (lf 7583965257)) (lf 62129454063665) (lf 1135043458626453624))) (node (node (node (lf 13624254603) (lf 9298086849239174463532) (lf 13624254603) (lf 13624254603)) (node (lf 7919304754) (lf 10738565132) (lf 7919304754) (lf 7919304754)) (node (lf 2056415) (lf 97867541135396) (lf 2056415) (lf 2056415)) (lf 1121531563521802424)) (node (node (lf 14564139157) (lf 9298276011418640646208) (lf 14564139157) (lf 14564139157)) (node (lf 17114341567) (lf 846758103336058900) (lf 17114341567) (lf 17114341567)) (node (lf 7852597349) (lf 855785096081768496) (lf 7852597349) (lf 7852597349)) (lf 3260709)) (node (node (lf 1044931881714614408) (lf 950349691261059092) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 647243) (lf 1098966279941685268) (lf 647243) (lf 647243)) (node (lf 9224444023324234301610) (lf 8560226102284798001212) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 1080971124496269356)) (node (node (lf 532529) (lf 1062965524495695952) (lf 532529) (lf 532529)) (node (lf 1728659) (lf 1044928582776586282) (lf 1728659) (lf 1728659)) (lf 1085498367919587504) (lf 954862082686615580))))) (node (node (node (node (node (lf 1138821) (lf 1144013269854748700) (lf 1138821) (lf 1138821)) (node (lf 7583703085) (lf 1071986467847127148) (lf 7583703085) (lf 7583703085)) (node (lf 4280059004650550607892) (lf 828759099197292592) (lf 4280059004650550607892) (lf 4280059004650550607892)) (lf 1990771)) (node (node (lf 13624500363) (lf 8855446056262632734764) (lf 13624500363) (lf 13624500363)) (node (lf 8120639541) (lf 6936714439023520940044) (lf 8120639541) (lf 8120639541)) (node (lf 2056395) (lf 101166076067876) (lf 2056395) (lf 2056395)) (lf 8523849851)) (node (node (lf 972865490509791368) (lf 9298086864632337252424) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 4362567736) (lf 93469226942506) (lf 4362567736) (lf 4362567736)) (node (lf 7315693605) (lf 7231970450385677025328) (lf 7315693605) (lf 7315693605)) (lf 3260715)) (node (node (lf 10994736873683535806474) (lf 1062965520469164052) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 7315529797) (lf 6789140490831622602772) (lf 7315529797) (lf 7315529797)) (node (lf 8389500973) (lf 130854501072956) (lf 8389500973) (lf 8389500973)) (lf 954870335466537012))) (node (node (node (lf 2483101701) (lf 954876376337989660) (lf 2483101701) (lf 2483101701)) (node (lf 31339638579221) (lf 792721504474628104) (lf 31339638579221) (lf 31339638579221)) (node (lf 1777875) (lf 846777895753318456) (lf 1777875) (lf 1777875)) (lf 136905641320629)) (node (node (lf 113259295359110) (lf 8855337974269622157364) (lf 113259295359110) (lf 113259295359110)) (node (lf 16845889725) (lf 9002776796880513089548) (lf 16845889725) (lf 16845889725)) (node (lf 16980353237) (lf 97867675353126) (lf 16980353237) (lf 16980353237)) (lf 563017030879117372)) (node (node (lf 352291) (lf 9298167932724164952142) (lf 352291) (lf 352291)) (node (lf 1614019) (lf 1071947980309643302) (lf 1614019) (lf 1614019)) (node (lf 16040927463) (lf 8781695110963702595632) (lf 16040927463) (lf 16040927463)) (lf 3318163)) (node (node (lf 33538393350181) (lf 950360687585460262) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912858300559) (lf 6789203541226405904404) (lf 114912858300559) (lf 114912858300559)) (node (lf 69826572574799) (lf 127557308317776) (lf 69826572574799) (lf 69826572574799)) (lf 1080971125838446656))) (node (node (node (lf 7231862348606289805445) (lf 1135039055815114780) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 64325524299797) (lf 792711609138413580) (lf 64325524299797) (lf 64325524299797)) (node (lf 5973385289) (lf 1062977066146562152) (lf 5973385289) (lf 5973385289)) (lf 9298276040563618382004)) (node (node (lf 10403094675) (lf 9298276004821570879540) (lf 10403094675) (lf 10403094675)) (node (lf 1126003272882405530) (lf 7231952416195958210572) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 1013431976446263456) (lf 8560118005998136262698) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 8523825262)) (node (node (lf 15369412773) (lf 9372026976508780085344) (lf 15369412773) (lf 15369412773)) (node (lf 4899528711) (lf 1071954577379409970) (lf 4899528711) (lf 4899528711)) (node (lf 13282196226605860028488) (lf 107764085456946) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 107214463729692)) (node (node (lf 103915460059277) (lf 14161428530) (lf 103915460059277) (lf 103915460059277)) (node (lf 62127843434569) (lf 9003074038853966594068) (lf 62127843434569) (lf 62127843434569)) (lf 1144045712696983758) (lf 1080987068958376032))) (node (node (node (lf 13490004103) (lf 7822284272944942678060) (lf 13490004103) (lf 13490004103)) (node (lf 103915996881045) (lf 747685508469276684) (lf 103915996881045) (lf 103915996881045)) (node (lf 1007709) (lf 6567833613938326896676) (lf 1007709) (lf 1007709)) (lf 545000433883349080)) (node (node (lf 1237127) (lf 8855392024062220468288) (lf 1237127) (lf 1237127)) (node (lf 12953559221) (lf 8707745985290935238668) (lf 12953559221) (lf 12953559221)) (node (lf 1990887) (lf 9003074050948594499626) (lf 1990887) (lf 1990887)) (lf 3350935)) (node (node (lf 11879620745) (lf 1062965519932293132) (lf 11879620745) (lf 11879620745)) (node (lf 128107132035269) (lf 13959807056) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449976939) (lf 8560226100085774745656) (lf 7449976939) (lf 7449976939)) (lf 138551552344092)) (node (node (lf 8707709976289488486540) (lf 116011631624260) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 132506252353737) (lf 801732003874881574) (lf 132506252353737) (lf 132506252353737)) (lf 132507192107241) (lf 900814488306286620)))) (node (node (node (node (lf 1138823) (lf 1008911876090232860) (lf 1138823) (lf 1138823)) (node (lf 132504104607917) (lf 15973638254) (lf 132504104607917) (lf 132504104607917)) (node (lf 121510330671253) (lf 936845490254381104) (lf 121510330671253) (lf 121510330671253)) (lf 16443662515)) (node (node (lf 1946263557) (lf 9150666019036560490540) (lf 1946263557) (lf 1946263557)) (node (lf 12953526453) (lf 9002749775282748817420) (lf 12953526453) (lf 12953526453)) (node (lf 6510321749) (lf 103365099356196) (lf 6510321749) (lf 6510321749)) (lf 2072827)) (node (node (lf 972878685320413320) (lf 9150593976835685220424) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 106115691389105) (lf 107762878103620) (lf 106115691389105) (lf 106115691389105)) (node (lf 16443580645) (lf 103365904662576) (lf 16443580645) (lf 16443580645)) (lf 3309875)) (node (node (lf 1053936882281627786) (lf 14161182740) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 486439342660206660) (lf 9002749779680795328532) (lf 486439342660206660) (lf 486439342660206660)) (node (lf 139104396091621) (lf 15570813032) (lf 139104396091621) (lf 139104396091621)) (lf 1135006073083625524))) (node (node (node (lf 4630683653) (lf 1135020364117164060) (lf 4630683653) (lf 4630683653)) (node (lf 64325524299827) (lf 10738532360) (lf 64325524299827) (lf 64325524299827)) (node (lf 1777815) (lf 1098979474886524984) (lf 1777815) (lf 1777815)) (lf 139104933028069)) (node (node (lf 113259295359110) (lf 9298086853637220974644) (lf 113259295359110) (lf 113259295359110)) (node (lf 12684976283) (lf 6936768482219049484300) (lf 12684976283) (lf 12684976283)) (node (lf 2089183) (lf 8560172046994641551398) (lf 2089183) (lf 2089183)) (lf 139104664527069)) (node (node (lf 1400995) (lf 9298276019115222040654) (lf 1400995) (lf 1400995)) (node (lf 5704851525) (lf 936842190511538218) (lf 5704851525) (lf 5704851525)) (node (lf 16577847527) (lf 129754184122416) (lf 16577847527) (lf 16577847527)) (lf 3211625)) (node (node (lf 59927477755949) (lf 1098994318696153126) (lf 59927477755949) (lf 59927477755949)) (node (lf 131405532717199) (lf 9002812830075578630164) (lf 131405532717199) (lf 131405532717199)) (node (lf 140203907735787) (lf 130855843250256) (lf 140203907735787) (lf 140203907735787)) (lf 1135014321366990912))) (node (node (node (lf 9597689991) (lf 1144052852273938460) (lf 9597689991) (lf 9597689991)) (node (lf 101716973740181) (lf 1062927586781134860) (lf 101716973740181) (lf 101716973740181)) (node (lf 8120901705) (lf 1099008062188847212) (lf 8120901705) (lf 8120901705)) (lf 2023543)) (node (node (lf 1220629) (lf 8265042170506912530496) (lf 1220629) (lf 1220629)) (node (lf 35738221977629) (lf 101164465455116) (lf 35738221977629) (lf 35738221977629)) (node (lf 876647) (lf 8707709972986590625834) (lf 876647) (lf 876647)) (lf 140204310388927)) (node (node (lf 126455045701766) (lf 9298276037806919712880) (lf 126455045701766) (lf 126455045701766)) (node (lf 15503843527) (lf 12349194296) (lf 15503843527) (lf 15503843527)) (node (lf 16712016103) (lf 127555295051826) (lf 16712016103) (lf 16712016103)) (lf 109964249595932)) (node (node (lf 97318390243469) (lf 950367285863284792) (lf 97318390243469) (lf 97318390243469)) (node (lf 6510223433) (lf 765702107344224292) (lf 6510223433) (lf 6510223433)) (lf 62129856946225) (lf 1135030262339436640))) (node (node (node (lf 1646729) (lf 9298023798844391161900) (lf 1646729) (lf 1646729)) (node (lf 6936804533563976614036) (lf 828750301762093068) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1007643) (lf 9002803831672416895012) (lf 1007643) (lf 1007643)) (lf 544999333566283832)) (node (node (lf 10805764233) (lf 8855446067257749012544) (lf 10805764233) (lf 10805764233)) (node (lf 16980091061) (lf 114358605185036) (lf 16980091061) (lf 16980091061)) (node (lf 1925315) (lf 6789203556619568693296) (lf 1925315) (lf 1925315)) (lf 3326217)) (node (node (lf 15637717129) (lf 14966587534) (lf 15637717129) (lf 15637717129)) (node (lf 8560262142083443769540) (lf 747685509006147604) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16846266603) (lf 9003074058645175894072) (lf 16846266603) (lf 16846266603)) (lf 864785690750451747)) (node (node (lf 7449485355) (lf 950373883738456132) (lf 7449485355) (lf 7449485355)) (node (lf 131956429430990) (lf 1098969579281874982) (lf 131956429430990) (lf 131956429430990)) (lf 132507192074417) (lf 1080958476085461020)))) (node (node (node (node (lf 1204363) (lf 1144019866924613660) (lf 1204363) (lf 1204363)) (node (lf 11289920812058490978322) (lf 76974940848136) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 8117540287063797563540) (lf 1098975076840013872) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 68727597867093)) (node (node (lf 3020136461) (lf 7379562419573154644020) (lf 3020136461) (lf 3020136461)) (node (lf 16711622837) (lf 6494019602851450667020) (lf 16711622837) (lf 16711622837)) (node (lf 761941) (lf 114360215797796) (lf 761941) (lf 761941)) (lf 2056435)) (node (node (lf 1269899) (lf 9298239987019668127816) (lf 1269899) (lf 1269899)) (node (lf 106115557171361) (lf 134151157170292) (lf 106115557171361) (lf 106115557171361)) (node (lf 15906676933) (lf 7674728336952530599984) (lf 15906676933) (lf 15906676933)) (lf 3244349)) (node (node (lf 26941055131661) (lf 950350791846445092) (lf 26941055131661) (lf 26941055131661)) (node (lf 486439342257504268) (lf 8707628896098669903892) (lf 486439342257504268) (lf 486439342257504268)) (node (lf 1135039063399416036) (lf 8707800059272789360708) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 900825489529700416))) (node (node (node (lf 11074084997) (lf 1117009263874179100) (lf 11074084997) (lf 11074084997)) (node (lf 33538930286629) (lf 103363220307976) (lf 33538930286629) (lf 33538930286629)) (node (lf 2023647) (lf 1062952876890751036) (lf 2023647) (lf 2023647)) (lf 136905641205941)) (node (node (lf 5436219401) (lf 9371900851529957670964) (lf 5436219401) (lf 5436219401)) (node (lf 12819194011) (lf 9002803818478277361676) (lf 12819194011) (lf 12819194011)) (node (lf 6510313552) (lf 6567833617236861780010) (lf 6510313552) (lf 6510313552)) (lf 1139548161054703804)) (node (node (lf 10773348927599370608674) (lf 9371954912317672259668) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 125908377182341) (lf 801737500225060912) (lf 125908377182341) (lf 125908377182341)) (node (lf 15503777959) (lf 7674674294856513683506) (lf 15503777959) (lf 15503777959)) (lf 3195253)) (node (node (lf 59926403915789) (lf 950373882396278832) (lf 59926403915789) (lf 59926403915789)) (node (lf 8781650092566125297806) (lf 8707691946493453205524) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140203907735759) (lf 130857453863016) (lf 140203907735759) (lf 140203907735759)) (lf 1144024269602144328))) (node (node (node (lf 11208351879) (lf 7822230229749414133804) (lf 11208351879) (lf 11208351879)) (node (lf 134702859460787) (lf 6493920523659648335884) (lf 134702859460787) (lf 134702859460787)) (node (lf 1777877) (lf 91270471270436) (lf 1777877) (lf 1777877)) (lf 16712130803)) (node (node (lf 10182981059645083369476) (lf 9371846814931498893376) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 68723839311901) (lf 8707709956493916209164) (lf 68723839311901) (lf 68723839311901)) (node (lf 942147) (lf 107763548586026) (lf 942147) (lf 942147)) (lf 1148553160883421374)) (node (node (lf 15637733541) (lf 116008007335948) (lf 15637733541) (lf 15637733541)) (node (lf 1646665) (lf 114361961136208) (lf 1646665) (lf 1646665)) (node (lf 16712016101) (lf 134152364916786) (lf 16712016101) (lf 16712016101)) (lf 116561319460892)) (node (node (lf 130304007577741) (lf 1098994319904112696) (lf 130304007577741) (lf 130304007577741)) (node (lf 794705) (lf 846766900637040676) (lf 794705) (lf 794705)) (lf 62129722695761) (lf 1117024662070427760))) (node (node (node (lf 9597722763) (lf 9298059827641410191404) (lf 9597722763) (lf 9597722763)) (node (lf 9002857884217955877012) (lf 936836692819181580) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1810635) (lf 7674647265562168016932) (lf 1810635) (lf 1810635)) (lf 136905641107641)) (node (node (lf 14563942549) (lf 9150666030031676768320) (lf 14563942549) (lf 14563942549)) (node (lf 139101174472877) (lf 129751768203276) (lf 139101174472877) (lf 139101174472877)) (node (lf 1597603) (lf 9002812845468741419056) (lf 1597603) (lf 1597603)) (lf 3178789)) (node (node (lf 15637880969) (lf 129756533211244) (lf 15637880969) (lf 15637880969)) (node (lf 8560262142083443769480) (lf 828750302298963988) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040943819) (lf 12752224316) (lf 16040943819) (lf 16040943819)) (lf 1008900880973791267)) (node (node (lf 4362477613) (lf 1098994320709419076) (lf 4362477613) (lf 4362477613)) (node (lf 1745107) (lf 828755800662409258) (lf 1745107) (lf 1745107)) (lf 132507057660081) (lf 864790088797028380)))) (node (node (node (node (lf 1597587) (lf 1080973869248479260) (lf 1597587) (lf 1597587)) (node (lf 1089970077883973778) (lf 936826796946096136) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 729159) (lf 1044932980823097394) (lf 729159) (lf 729159)) (lf 112434676557187077582389300)) (node (node (lf 11543879818) (lf 8855301945472603127860) (lf 11543879818) (lf 11543879818)) (node (lf 2039993) (lf 855777397084340236) (lf 2039993) (lf 2039993)) (node (lf 761885) (lf 130852890460196) (lf 761885) (lf 761885)) (lf 68727329366077)) (node (node (lf 414364153013288972) (lf 8265096221399022469198) (lf 414364153013288972) (lf 414364153013288972)) (node (lf 869299194305118368) (lf 1062939681543258148) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15369543845) (lf 8707800048277673082928) (lf 15369543845) (lf 15369543845)) (lf 3195205)) (node (node (lf 59926403964965) (lf 1062965521542905892) (lf 59926403964965) (lf 59926403964965)) (node (lf 43985767317574) (lf 6936768486617095995412) (lf 43985767317574) (lf 43985767317574)) (node (lf 1135037413930598572) (lf 130855037943876) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 954870336271843392))) (node (node (node (lf 13221601413) (lf 1117015860944044060) (lf 13221601413) (lf 13221601413)) (node (lf 64325255864357) (lf 129751499767816) (lf 64325255864357) (lf 64325255864357)) (node (lf 2023575) (lf 936856485370658884) (lf 2023575) (lf 2023575)) (lf 139104664330421)) (node (node (lf 5369102344) (lf 9371954894725486215220) (lf 5369102344) (lf 5369102344)) (node (lf 855787295240175770) (lf 8707664920497642422284) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1013431976714764496) (lf 96768432144426) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 1139544861982818492)) (node (node (lf 12148121765) (lf 9298276022413756923988) (lf 12148121765) (lf 12148121765)) (node (lf 8412670170696942895236) (lf 936845489046421552) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13282196226605860044900) (lf 9002857882564526833714) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3219847)) (node (node (lf 130304007577771) (lf 950367285460631602) (lf 130304007577771) (lf 130304007577771)) (node (lf 5436465225) (lf 9002857866071852417044) (lf 5436465225) (lf 5436465225)) (node (lf 1144046262788374758) (lf 134156391448686) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 1117009268907638868))) (node (node (node (lf 7305658333200028598407) (lf 9297969755648862617644) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 103916265447589) (lf 8707529812508821061644) (lf 103916265447589) (lf 103916265447589)) (node (lf 16711885001) (lf 6936741473815424745508) (lf 16711885001) (lf 16711885001)) (lf 17114783975)) (node (node (lf 14295408773) (lf 9150512907644345892928) (lf 14295408773) (lf 14295408773)) (node (lf 68723570745373) (lf 936853185493598220) (lf 68723570745373) (lf 68723570745373)) (node (lf 1990885) (lf 8707908131370195288106) (lf 1990885) (lf 1990885)) (lf 3227907)) (node (node (lf 12416508041) (lf 122608298328076) (lf 12416508041) (lf 12416508041)) (node (lf 3837319128084159971396) (lf 13154500676) (lf 3837319128084159971396) (lf 3837319128084159971396)) (node (lf 16175145161) (lf 103366441533496) (lf 16175145161) (lf 16175145161)) (lf 131954482479132)) (node (node (lf 130304812884109) (lf 1062965523153518652) (lf 130304812884109) (lf 130304812884109)) (node (lf 7584096337) (lf 1098968479770247204) (lf 7584096337) (lf 7584096337)) (lf 4169459615997977296944) (lf 1144050657881211000))) (node (node (node (lf 10403045515) (lf 8265096202707324796972) (lf 10403045515) (lf 10403045515)) (node (lf 7919304742) (lf 6272631652368769122316) (lf 7919304742) (lf 7919304742)) (node (lf 1826971) (lf 6936804524210208047140) (lf 1826971) (lf 1826971)) (lf 9187586568371679461560)) (node (node (lf 12416458889) (lf 9372062987713613070400) (lf 12416458889) (lf 12416458889)) (node (lf 17047224511) (lf 104463537913876) (lf 17047224511) (lf 17047224511)) (node (lf 7047258181) (lf 8560118009296671146032) (lf 7047258181) (lf 7047258181)) (lf 3309861)) (node (node (lf 1044936279761125512) (lf 950350790772703252) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 15772278987) (lf 10738630676) (lf 15772278987) (lf 15772278987)) (node (lf 1941613) (lf 114361826410556) (lf 1941613) (lf 1941613)) (lf 1116987273641484332)) (node (node (lf 7583834161) (lf 14161674320) (lf 7583834161) (lf 7583834161)) (node (lf 1744981) (lf 1062942981286101034) (lf 1744981) (lf 1744981)) (lf 8892402629997261095088) (lf 1008905279020367900))))) (node (node (node (node (node (lf 1204357) (lf 900825483422728220) (lf 1204357) (lf 1204357)) (node (lf 7583834161) (lf 15839420524) (lf 7583834161) (lf 7583834161)) (node (lf 134704738771141) (lf 846773497706807344) (lf 134704738771141) (lf 134704738771141)) (lf 7852679219)) (node (node (lf 7453250302387237781643) (lf 9150593961442522431532) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8120705081) (lf 855774098549407756) (lf 8120705081) (lf 8120705081)) (node (lf 1663131) (lf 7674692301558441803812) (lf 1663131) (lf 1663131)) (lf 17114833147)) (node (node (lf 972878685320429716) (lf 8265096218100487585864) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 4362567728) (lf 96767761825840) (lf 4362567728) (lf 4362567728)) (node (lf 7852564517) (lf 7674692308155511570480) (lf 7852564517) (lf 7852564517)) (lf 3162419)) (node (node (lf 11611234443) (lf 1062972117538930708) (lf 11611234443) (lf 11611234443)) (node (lf 5436383245) (lf 6936714443421567451156) (lf 5436383245) (lf 5436383245)) (node (lf 139104396091627) (lf 134153036005436) (lf 139104396091627) (lf 139104396091627)) (lf 1008905283517022260))) (node (node (node (lf 4630585349) (lf 1008919572671741980) (lf 4630585349) (lf 4630585349)) (node (lf 64325255864371) (lf 104464343171080) (lf 64325255864371) (lf 64325255864371)) (node (lf 1827033) (lf 104465953980472) (lf 1827033) (lf 1827033)) (lf 139104664576213)) (node (node (lf 113259295359110) (lf 9150485879449511854132) (lf 113259295359110) (lf 113259295359110)) (node (lf 12685041835) (lf 93467883945996) (lf 12685041835) (lf 12685041835)) (node (lf 138553499295956) (lf 101166210285606) (lf 138553499295956) (lf 138553499295956)) (lf 563013732344234044)) (node (node (lf 417827) (lf 9371954909019137376334) (lf 417827) (lf 417827)) (node (lf 1630403) (lf 792727002435420202) (lf 1630403) (lf 1630403)) (node (lf 16577798375) (lf 127555160834096) (lf 16577798375) (lf 16577798375)) (lf 3162467)) (node (node (lf 26941055082509) (lf 950362886608748582) (lf 26941055082509) (lf 26941055082509)) (node (lf 131405666967751) (lf 6936777493816350752788) (lf 131405666967751) (lf 131405666967751)) (node (lf 8523751535) (lf 8781713142954398154832) (lf 8523751535) (lf 8523751535)) (lf 1116998271643877440))) (node (node (node (lf 1105927) (lf 1144046255204073500) (lf 1105927) (lf 1105927)) (node (lf 64324987297813) (lf 846754804666957836) (lf 64324987297813) (lf 64324987297813)) (node (lf 8120901717) (lf 1071984265401319528) (lf 8120901717) (lf 8120901717)) (lf 9150688575524852891828)) (node (node (lf 12013707411) (lf 9372080995515052818484) (lf 12013707411) (lf 12013707411)) (node (lf 1126004372394033306) (lf 8560117989505461846028) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 843877) (lf 8707691958588081111082) (lf 843877) (lf 843877)) (lf 8523792494)) (node (node (lf 8412526040113556504708) (lf 9298276029010826690656) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13893181639) (lf 11946541106) (lf 13893181639) (lf 13893181639)) (node (lf 136905372803303) (lf 8560226096787239862322) (lf 136905372803303) (lf 136905372803303)) (lf 105564055535644)) (node (node (lf 130304812884139) (lf 14966734898) (lf 130304812884139) (lf 130304812884139)) (node (lf 5436465225) (lf 129752305074196) (lf 5436465225) (lf 5436465225)) (lf 1974385) (lf 1117015863829921888))) (node (node (node (lf 13490004103) (lf 8265006130714777223212) (lf 13490004103) (lf 13490004103)) (node (lf 134702859460773) (lf 765699906978791436) (lf 134702859460773) (lf 134702859460773)) (node (lf 680011) (lf 6789194542823244169252) (lf 680011) (lf 680011)) (lf 545000433883349048)) (node (node (lf 10805764245) (lf 9150539929242110165056) (lf 10805764245) (lf 10805764245)) (node (lf 12953559213) (lf 107761535320076) (lf 12953559213) (lf 12953559213)) (node (lf 1892547) (lf 129753781469226) (lf 1892547) (lf 1892547)) (lf 3178761)) (node (node (lf 15637815461) (lf 14161117196) (lf 15637815461) (lf 15637815461)) (node (lf 114912455598217) (lf 15838855276) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315742763) (lf 9002947957855609290808) (lf 7315742763) (lf 7315742763)) (lf 139651063988252)) (node (node (lf 8707709974640019669132) (lf 116012436930640) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1080987069898670280) (lf 828753601639153702) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 132507192107217) (lf 927836086473162780)))) (node (node (node (node (lf 1204359) (lf 1080969471201902620) (lf 1204359) (lf 1204359)) (node (lf 16174817457) (lf 639588122027458568) (lf 16174817457) (lf 16174817457)) (node (lf 134705007206549) (lf 1044931881311469616) (lf 134705007206549) (lf 134705007206549)) (lf 16577880243)) (node (node (lf 3020136461) (lf 9298239971626505338924) (lf 3020136461) (lf 3020136461)) (node (lf 12953526453) (lf 90169349013516) (lf 12953526453) (lf 12953526453)) (node (lf 794717) (lf 12752027684) (lf 794717) (lf 794717)) (lf 17114816755)) (node (node (lf 1269787) (lf 9298167929425630068808) (lf 1269787) (lf 1269787)) (node (lf 106115691389089) (lf 114359947870288) (lf 106115691389089) (lf 106115691389089)) (node (lf 15638241477) (lf 936853187909517360) (lf 15638241477) (lf 15638241477)) (lf 3326259)) (node (node (lf 1417261) (lf 14966489108) (lf 1417261) (lf 1417261)) (node (lf 414375151149809676) (lf 90169885884436) (lf 414375151149809676) (lf 414375151149809676)) (node (lf 132507057823917) (lf 15839248492) (lf 132507057823917) (lf 132507057823917)) (lf 1135014320561684532))) (node (node (node (lf 4630814725) (lf 1144027563506122780) (lf 4630814725) (lf 4630814725)) (node (lf 29140480991253) (lf 93467615510536) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728711) (lf 12349341752) (lf 1728711) (lf 1728711)) (lf 139104933028053)) (node (node (lf 3288440841) (lf 8265096207105371308084) (lf 3288440841) (lf 3288440841)) (node (lf 16845873323) (lf 855780695619272716) (lf 16845873323) (lf 16845873323)) (node (lf 1843297) (lf 114360350015526) (lf 1843297) (lf 1843297)) (lf 139104664527037)) (node (node (lf 1466531) (lf 8855446078252865290324) (lf 1466531) (lf 1466531)) (node (lf 97926681115941660810297348) (lf 1062942980078141482) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911047) (lf 130853695766576) (lf 16040911047) (lf 16040911047)) (lf 3309929)) (node (node (lf 59926672416781) (lf 14161330214) (lf 59926672416781) (lf 59926672416781)) (node (lf 131405532684431) (lf 97866467393556) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507192090831) (lf 134154378182736) (lf 132507192090831) (lf 132507192090831)) (lf 1144021520621748288))) (node (node (node (lf 11208302727) (lf 7084360466799689891884) (lf 11208302727) (lf 11208302727)) (node (lf 134702591025331) (lf 1071934786035892236) (lf 134702591025331) (lf 134702591025331)) (node (lf 15101272277) (lf 15839002732) (lf 15101272277) (lf 15101272277)) (lf 8523817079)) (node (node (lf 46731190509587) (lf 8855337980866691924032) (lf 46731190509587) (lf 46731190509587)) (node (lf 68723839311925) (lf 855787292689137676) (lf 68723839311925) (lf 68723839311925)) (node (lf 942183) (lf 103365502009386) (lf 942183) (lf 942183)) (lf 1148555360443678942)) (node (node (lf 11879637157) (lf 9372063014101892137072) (lf 11879637157) (lf 11879637157)) (node (lf 13893165191) (lf 1062952875682791484) (lf 13893165191) (lf 13893165191)) (node (lf 15638257865) (lf 9003074055346641010738) (lf 15638257865) (lf 15638257865)) (lf 113260637044764)) (node (node (lf 130304007577765) (lf 950373882933149752) (lf 130304007577765) (lf 130304007577765)) (node (lf 7583965257) (lf 792723705108496420) (lf 7583965257) (lf 7583965257)) (lf 62129856913489) (lf 1135030259721961539))) (node (node (node (lf 1138699) (lf 9371810775139363586092) (lf 1138699) (lf 1138699)) (node (lf 9002857885867424759972) (lf 846764700271607820) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 549489737577611290) (lf 96768029491236) (lf 549489737577611290) (lf 549489737577611290)) (lf 136905775554793)) (node (node (lf 12416458903) (lf 9150593972437638709312) (lf 12416458903) (lf 12416458903)) (node (lf 16980091053) (lf 8707908114877520871436) (lf 16980091053) (lf 16980091053)) (node (lf 1925283) (lf 6936777509209513541680) (lf 1925283) (lf 1925283)) (lf 3178773)) (node (node (lf 12416589961) (lf 116009483747364) (lf 12416589961) (lf 12416589961)) (node (lf 7969930299079227113608) (lf 765699907515662356) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906726091) (lf 129754720993336) (lf 15906726091) (lf 15906726091)) (lf 864785697394393132)) (node (node (lf 7449485351) (lf 1044951125180874820) (lf 7449485351) (lf 7449485351)) (node (lf 131956429430984) (lf 11141382182) (lf 131956429430984) (lf 131956429430984)) (lf 132507191877809) (lf 1116987273641295900)))) (node (node (node (node (lf 1335435) (lf 927851479636181020) (lf 1335435) (lf 1335435)) (node (lf 12148170899) (lf 87970460794888) (lf 12148170899) (lf 12148170899)) (node (lf 9003002018649834406036) (lf 11812470832) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 68727597867061)) (node (node (lf 94567463469188) (lf 7600923348458071916596) (lf 94567463469188) (lf 94567463469188)) (node (lf 1581241) (lf 6567806579146423091212) (lf 1581241) (lf 1581241)) (node (lf 8389369941) (lf 127554355527716) (lf 8389369941) (lf 8389369941)) (lf 2056427)) (node (node (lf 33537050976269) (lf 9298276015816687157320) (lf 33537050976269) (lf 33537050976269)) (node (lf 106115557105825) (lf 1310862) (lf 106115557105825) (lf 106115557105825)) (node (lf 15906676901) (lf 8707746005082144538672) (lf 15906676901) (lf 15906676901)) (lf 3277117)) (node (node (lf 59926672416811) (lf 950360687451242532) (lf 59926672416811) (lf 59926672416811)) (node (lf 486439342660157452) (lf 93468420816916) (lf 486439342660157452) (lf 486439342660157452)) (node (lf 9298240007368016167084) (lf 114362363281476) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 900827140743299136))) (node (node (node (lf 13221568645) (lf 1135023662652096540) (lf 13221568645) (lf 13221568645)) (node (lf 33538930286613) (lf 107761266884616) (lf 33538930286613) (lf 33538930286613)) (node (lf 1826967) (lf 1098981673909780540) (lf 1826967) (lf 1826967)) (lf 136905641074869)) (node (node (lf 3221323784) (lf 8855446060660679245876) (lf 3221323784) (lf 3221323784)) (node (lf 16845889707) (lf 96766418878476) (lf 16845889707) (lf 16845889707)) (node (lf 6510280784) (lf 6789194546121779052586) (lf 6510280784) (lf 6510280784)) (lf 1139548161054572732)) (node (node (lf 10773348923200854310916) (lf 9150666041026793046100) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1026937276696404162) (lf 828759097989333040) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 9076870068535266164902) (lf 8707691962986127622194) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3309941)) (node (node (lf 59927477723149) (lf 1062965522348212272) (lf 59927477723149) (lf 59927477723149)) (node (lf 8781650092566125265038) (lf 9002839851673342902292) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203773485263) (lf 134155988795496) (lf 140203773485263) (lf 140203773485263)) (lf 1008922875703066708))) (node (node (node (lf 13355835527) (lf 8264952087519248678956) (lf 13355835527) (lf 13355835527)) (node (lf 99517816152213) (lf 6567707499954620760076) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101272265) (lf 6494019616045590200356) (lf 15101272265) (lf 15101272265)) (lf 17114800375)) (node (node (lf 12147925139) (lf 7822347334334842257472) (lf 12147925139) (lf 12147925139)) (node (lf 33538661785629) (lf 9002857861673805905932) (lf 33538661785629) (lf 33538661785629)) (node (lf 106994141370981130044981282) (lf 8560226092389193351210) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 9408965512754617893054)) (node (node (lf 12416589991) (lf 950356287794053132) (lf 12416589991) (lf 12416589991)) (node (lf 57729259987013) (lf 130854635552878) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241481) (lf 7231970454783723536440) (lf 15638241481) (lf 15638241481)) (lf 123156241842204)) (node (node (lf 103915460010125) (lf 14161477688) (lf 103915460010125) (lf 103915460010125)) (node (lf 925777) (lf 882795697656070180) (lf 925777) (lf 925777)) (lf 62129722695729) (lf 1135039060579942512))) (node (node (node (lf 10403029131) (lf 8265069181109560524844) (lf 10403029131) (lf 10403029131)) (node (lf 9002857885867424645268) (lf 1044923083876270092) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 2056413) (lf 8707664933691781955620) (lf 2056413) (lf 2056413)) (lf 1121531563521933528)) (node (node (lf 12416360585) (lf 9298239982621621616704) (lf 12416360585) (lf 12416360585)) (node (lf 139100905971885) (lf 130851279847436) (lf 139100905971885) (lf 139100905971885)) (node (lf 8929278100447367282850) (lf 97868346441776) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3195173)) (node (node (lf 828759099600830600) (lf 1728654) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8560262142083443753096) (lf 846764700808478740) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040943787) (lf 8707746011679214305340) (lf 16040943787) (lf 16040943787)) (lf 1008900880973979692)) (node (node (lf 401453) (lf 14161576004) (lf 401453) (lf 401453)) (node (lf 1728707) (lf 846770199171924010) (lf 1728707) (lf 1728707)) (lf 132506789224625) (lf 900818886352863260)))) (node (node (node (node (lf 7158066364012550996100) (lf 1117002666804314140) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1482805) (lf 9530572808) (lf 1482805) (lf 1482805)) (node (lf 974937) (lf 1062947379332612146) (lf 974937) (lf 974937)) (lf 112434676543674628493180980)) (node (node (lf 94567463469188) (lf 9150449850652492824628) (lf 94567463469188) (lf 94567463469188)) (node (lf 12819341491) (lf 7674611223571009454092) (lf 12819341491) (lf 12819341491)) (node (lf 8389369885) (lf 134151425392676) (lf 8389369885) (lf 8389369885)) (lf 563017031416119388)) (node (node (lf 15101075617) (lf 8855392031758801862734) (lf 15101075617) (lf 15101075617)) (node (lf 869299194036617376) (lf 11007016996) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 7449944167) (lf 8781587024572645507120) (lf 7449944167) (lf 7449944167)) (lf 3260741)) (node (node (lf 33538124898317) (lf 1071972720797663268) (lf 33538124898317) (lf 33538124898317)) (node (lf 60478508884042) (lf 8707655917696434176020) (lf 60478508884042) (lf 60478508884042)) (node (lf 1135039063399366828) (lf 134153572876356) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 1008911880586788928))) (node (node (node (lf 11074183301) (lf 1135030259721961500) (lf 11074183301) (lf 11074183301)) (node (lf 64325255864341) (lf 130851011411976) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076798002143725928598) (lf 1062957274937262148) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 134705544077493)) (node (node (lf 3422724115) (lf 9150666023434607001652) (lf 3422724115) (lf 3422724115)) (node (lf 1126004373065187498) (lf 9002812825677532119052) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 8302034753247350751392) (lf 8560090984400371990570) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 2089087)) (node (node (lf 11611185285) (lf 9372081013107238862932) (lf 11611185285) (lf 11611185285)) (node (lf 1026937276495052932) (lf 1071953477867782192) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13282160193960349040712) (lf 103366038880306) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 94568939094044)) (node (node (lf 103915460059301) (lf 950373882530496562) (lf 103915460059301) (lf 103915460059301)) (node (lf 6510223439) (lf 103364025614356) (lf 6510223439) (lf 6510223439)) (lf 1080995317913796814) (lf 1135023665269669972))) (node (node (node (lf 1122313) (lf 9371756731943835041836) (lf 1122313) (lf 1122313)) (node (lf 134702859493557) (lf 9002677717688710758412) (lf 134702859493557) (lf 134702859493557)) (node (lf 1777865) (lf 7674611236765148987428) (lf 1777865) (lf 1777865)) (lf 1144050661371822310)) (node (node (lf 14295670933) (lf 9298086860234290741312) (lf 14295670933) (lf 14295670933)) (node (lf 11658630518499183001628) (lf 1062953975060201484) (lf 11658630518499183001628) (lf 11658630518499183001628)) (node (lf 1876163) (lf 8781695107665167712298) (lf 1876163) (lf 1876163)) (lf 3285391)) (node (node (lf 15637880999) (lf 950367282910494732) (lf 15637880999) (lf 15637880999)) (node (lf 114912455614661) (lf 1044949472289554512) (lf 114912455614661) (lf 114912455614661)) (node (lf 16712016073) (lf 12752191544) (lf 16712016073) (lf 16712016073)) (lf 136350381572124)) (node (node (lf 6936768500368374268044) (lf 1071972722408276028) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 123709085573321) (lf 11007164452) (lf 123709085573321) (lf 123709085573321)) (lf 508967238280806448) (lf 1144052856904466556))) (node (node (node (lf 11476787339) (lf 8855392013067104190508) (lf 11476787339) (lf 11476787339)) (node (lf 7919255590) (lf 6493992581253686394892) (lf 7919255590) (lf 7919255590)) (node (lf 1728715) (lf 7674674287159932289060) (lf 1728715) (lf 1728715)) (lf 1121531562716496056)) (node (node (lf 14563942537) (lf 9372081002112122585152) (lf 14563942537) (lf 14563942537)) (node (lf 1581121) (lf 9933275156) (lf 1581121) (lf 1581121)) (node (lf 7047258149) (lf 8707691961886615994416) (lf 7047258149) (lf 7047258149)) (lf 3326245)) (node (node (lf 1044936280432230536) (lf 950360686377500692) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 13893197963) (lf 6272631656766815633428) (lf 13893197963) (lf 13893197963)) (node (lf 8389533805) (lf 127555966140476) (lf 8389533805) (lf 8389533805)) (lf 1135014320024813612)) (node (node (lf 925745) (lf 1062977069569114216) (lf 925745) (lf 925745)) (node (lf 64327135043605) (lf 1098971778305130538) (lf 64327135043605) (lf 64327135043605)) (lf 1085498367919390896) (lf 1080962874132037660))))))
set_option maxRecDepth 524288 in
private def p26779 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x146c6fc4e0784b2381a2e1c4ad0b85302e2558c0a828f04a40a34337864a0cda19ec325067918461fc861081970fec065414d82560532261c4a90985130625484c0897f12a425f44bd895212f220dc3f5083510561fa841488330fd420c438386520e0a19cc32506710cee192833a876712ac1d944c5895213121a9c32706a50636096818c876b12ac1da43b189560ec21dbc4ab076d0ee625583b88daf12b436b46cf895a1b3a369c4ad0da50876097821c9b8704bc6e146d1895a1b4236ac4ad0da93c2e3438e469d03196c7404f0981c60412783c00501493a5633d86791d8e195474a4f058afe313a781c45d0ab219da729c65d1ca53c0631c86271cd93bfe2c38eae8d7b163431d86bc90df08fc1238c7c8d0319ec32b8e6510dd0cfe436845d07ca156424f87730222024408e811905b6033442782950d0219fc31a843d087215141b6806b067d3bde30d8ef69dfb11142594efb8cae0a5477cc67b0cfe18947284ef7893e3b7277ac6510cd13bce345868909ed3bc62c6858709ed3bbe2518eac9ddb12a472647098e721c22775c4b3083e1b0a774c6311dcf0a5433c4e9988aa3a62201c3f10805104e048811c8663104c19885989dcb15ac7574ee3865a3662770c49d1d853a3e2298e8e9dbf12647384edd81a639c276cced90ced3b6e32b867a9db3179414f86b49daf034c08d46e180021c943704e998c7a3a626fdc12d1bf5105e1fa84a5082d10161f880cd08093b5622584b29d070d1c7414ed38d1a0bb431886b69c0704b47014ed18b4e1782767c6771d023942747c3f51d1d3b361f8844701a6186424c84049d9702441e180ba9d9310b47254ec78cb2151c33b4e8f8c5e3a3a74cc3f5094a3a62762c3f51d313b0e04881189d83189c27b4ebf859a0c1275ec6850d853a9e2568ea69d7711dc23c82c09d730fc430a84049d6b12a475a4eb7875602a275ac45b09813ace30c86689d630fc419684009d5f196c32e84f6882f115420b4ead89520f9422b84bc9d5708a45e94ea983f60c22753c6870da13a9631e84a50d6d3a8e04e8ea1812229ea74fc09114f13a762258e9b892612ca74cc0df082d3a5e6e3801e9d2b154474984f69d0b0ba47424e938b0e1a2c3594e9188920f642584e8f894a105a714c3f51c513a361218c7a9d1715fc6dd4e898cb2195427b4e8789463a1634686b69d0716d41d8468f8d221a3c27b4e8187f21a3c3084e7f87ea105a613c491060e12d42ec86a48603309c1808c089cfb0fd42094e7b8932391273cc4a30d6d39de0fd83069ca315447284e758c4a18d427b4e7383fa0c22737c657095a188431686871cdd39c61f884049cdf1b3c736c5ad0b6213da735c461020d39a624f86a29cc312a47304e6788ba156433f4e658d0a398e32986c29cc3114c25084c09cbf169c3624e558952395272ec1fd060d396e1a383749cb31a4c32b8e57895a0bec3684e5588b23932729c5250d9d394632b84ad0a8e13dc34885ad0d9d393e310862d09ed393625184c09c9710f433d4e4980be02f2723c4ad0cae1b42351c6850d453916088811a9c870e04245459f8952167a720c4530cf504de01781369c7f0dfc6e94e3d80f237ea29ac5350a6610fa71dc5770b7938e601c809e9c6f1464208864a9c2b14ac70a4e358d5e144c2ce4e338a4a05f2050c5130d6d027604e8005014137f629885771bfa0532718c43d021138be23086570cf938b60518053087d12ee214842b09751c5e39987169c5714942de4e298942105a713c07f0319389600180a2849f04bc127860d04391c8639287209c471abc17c4e218a46150270fc32307fe0cba70ec5c70b29386e228843e9c33010420880e09bcb01046f246798cf210ac3404e17822a044c00f4e1580aa053236cc6d90001384e02a818d09c60532708c11305811b6e36d80009c1f145c2cb4e0d8a3e174429e47378e6a1cf4396472b825200fc13281468e0f1cec38346e38dc61cda35ac6b508ee1af238fc325067d1b7e05f871f0dbe1bc406a46e589ae1b943954e0b8b2a38262b6856f0915381e094851b0c1a051c003821c9c0b18343214e038ae20632385c6df0e15380619280430a3a0cea379c3250086147419e46e38dc61bca380c73b0e0137fe2b885989bfb00340c646f98e721be26fdc5770319167e250844f097d166e2cd84db0b3d02ae28a86b2815302a400680aa9bf3183412c86469bef0f441eb83c3120536f66db8dbb0b9236f26fac17f02ee14442b04df38ac2059c28581e69be302142454def8c1a14343204ded8102122a25dc4a909761b3c24283b09bd712a41fa844f087d37a62548459098137562558dd49bcf01e40dd80968d2b15dc2df43778d2e1a5427b437186ee10a41b84de5864a104428c833e8ae715d42b9848a8a8b117c084454388be042a263c545098e150a6f1c499080537861bd838e98170dfc1dc4bd797ae058c6054ddf94c6058c5344ddd825204ac0be4ddb895a10fc365848a9bb30a4406f81089baf12a41ef8dd5868e0eda6e9c34709520f7c1d945c38d261b4a2e0c68d0d750afe2e184e30b8104362bc848a820704342168102857b0afc24482bc9ba314342b04dcf8b16164c27b4dcd887210ac03683729b970a440844dc9888612342594dc780ee01ec2454dc589de136c01f81469b87031c10e4dc1824604da6dfc0390131) (q (ReplayFast.packedGroup 6 0x3eca7e9c199034a32f2746cfd31fbe3a3469f4fdf845a08c46464fd3993e3f4c6c34fdd8a2e076c0a34e71892a39c2688c1ff1a213f6e3078dc29fb30f8c2614fd78392380a7eac4650d853f4e1148d549fa308240f44fcf831213da7e6ca41142e02bc5834fcb868e0f841ba4fc99f560db27e3c63b0d693f160488fc3865a2b9a7e0c2fb0b8616d47dfc0a916b13ef630a86689f7711742ac836c9f7314ac0a64fb78ca63b727dac07f003d1cc603f87309f67142c35a4fb18a3e135a707c5711c1d3ebe23a84bc9f5b01e40c64fab806e1c7a7d4c6131d613e9e24684b09f4b16d41d84f9f83fe02f27bdc5250d1d3de6292850d09ed3d9e2bc808503193c1e01d81469d87168429b486b8a9e155c27b48698a26191a433c51310cb15ac27b48618abe19fa391c7230dfd1f8e2dc85b709ed1dc673f8e7d0d6603746fe473b865a034c39d476d812215fc56a435386a610fa025c04b1d461f8a19fc2910215012e433804b1e2e0eec3b68861067e0f8c7b3433f8fc6024424e811110d21dc43b6886110ce012c78b83bb067e128c22d8e8f082a39fc435832b10c7184c427c44d0a760d723b6c8670fc6024424e804b1e2e0eec19f84a30222116c1ef886306f61db43b8c0cd02311db624e8f590829012e433833f09461f8c22d886500963bbc43084bd013a0f8c048832d15ce0ce452880031e0d012e3f188650932044402580cd1d851b6e76585cd0725012e434886507e21f8c04e809114c2034c06880cf109e0a447bc886b088e012c430832d0a762b9c3748af08097219c19f84a308b612f43b8876d06aa01b42a283df142a03947bd8a5100960294030806f0db53de643387e3067e2194069884f0703128c769433f8702219c19f84a11e2e3ab41dd83e310c23d9e4318f4f86f63cba75cc50d1ba221b62728642867f21b47b3833f0702219c3f1809d01223ae479ec06d07ca157422d868106e237947b94eb990ca2184725c32d15ce1dbe28c83368d0315741f28374870321a44368f4f0fc50cfe432886d10ce1f8c1c084b9013a3cf4048876f15da18541e8886b067e21821c0c86507020334340886b0fc621b424f8773888e3ae2340c86d1ece219c22d868087032194436838110d618543b7c7e3013a024457c438190da3d9c43387e310ca116c254876f0ee63e3c7258f6f00da01a443084451dee213c33c854d0aaa05b4139827706ee0aa410b8219003e13dc1c0848b086219ea725c86708b6392a7b3c7e310ca0a74148886b109e3a562238ef690cf219c3b9876f1ece3e7c7bc8e9510d6112c74d87e29ef3219c43684911ef23a444304f7990da04847cf8f6708aa219c2ae806d0fc63de4081854301be10ec21e884f05f20dcc16d8411184a19f4142886a9ef30a74148886b109e112c30b8f789f47182c3214e95894a18bc74a4fa1868e0ec27cfc7e310ce124c4348f9d87a612d27cdc06301ca04127ccc44b1f2f0f4c24784b09f2b0a1477a4f9389223b527c8c46907253e3e03180e51edd3bfe2c68efe9f1b10ac21e81049f1700f419c4f8988c20a747c28f87887a041a774c55b1dd13a56230829d1d290e6e1a1839a9f0b11842ad8f83853a19fa7c0c55b053a19e27bfc05502993df634682ed0d753dee32884229ef30a0477a4ef98cae3be27bbc6871eeb195c3674f73885210ec0844f718aaa13da7b7c461053a04227b6c51d0e3d37be1368def04ed3dae21e810a9ed30cac1b94f6790ce37244324f65888612ca7b1c143003d3d862b585989cd3113c7344f5f88ae0f942624f5d80be02da7adc55b0cf13d66195838e9eaf14942df4f55865a12542014f3387c23cca7a9c39308d21a7a7a8c68d0d653d3e2cd809d1e9715fc7a54f4d8d261b427a5c09115e93d2636785a1073d101630984049e8f128c25e46c188d21b027a2c4f71e870df42d783b09e831a1432786c09e7f0aec2454f3d90d20f5c3f1886910da02742cd80910afe2baa79dc07f1bf53ce632786c29e6f16ac3634f358ae60eb41c14f33868e0eca798cec71de61ada797c34307391b7629e86dd0e593cb601b83389e5701d404f4f2988b212f2793c14d02f53c963278ebc9e4715fc2ef4f1188ba157c78883728c97146419d46458c9613743224f2188b2131278fc53102993c7620d8e0104ed3c6e287833a9e3315741b8435d86ba199278bc4a1089e12f278ac0430a3a051a1aec42106b93c4e34386ce9e033c04367439b86f60e6a788c4390cf93bee020833a9dbb169c3634e5f8d0a397a374c50f066d1b6e36d86e89d070d1c1b64dd988a63762734c4a10981384e01b8dfd8a2a0cea6f1c033006e1052028c051087d376625084bc86630fd4198486f88c23bea39ec4991db91b7e11386de8e770fc46f1473985aa39a239ac24510dd1cce1f08e82826f142409b4731825a384a394c12d1bf91c9e22a8dd8842b049c10a4185824a0612197c323065d04d609181348277048c09d440187e2100209cc123027104ce091813280031ce400046dd8e7a1b7236dc73d0db51c9639e87348e3b1cf438e47138e7a1c4a37bc73d0ded1c6638c87308e471c6439146eb8e4a1baa378c7330de1135e39d84d68db31cec36c44d78e4e135a36ec72909ad000636e80009e1f1834786c0c90439394e2568e529c9b12b47264e1582563852713c12d1c4d38f60968e3c9bf3) (ReplayFast.packedGroup 6 0x2b0c1c58d56a1e318c435a4c99993243c411c8243190143c66ac8d81047a32223bfc77b0efe160c3eb4c999ada326411a8d808f0b43c43c286150f1d43c630c86170f811dee2bf85850ef543be22784a11cf943b61788320a1d70c9427884df08aa105473e80df0c8543a6074843e9b47368468d85cd1b45439e8258bb704462e32872c5bd0771122624486b8a1c716a42d587d8a1c30c94193845f06e5332e8098542990f321c66550df841e156c0bf50dd841e0c8286dc1311dca06cc83a42b5856a122a86cd0d7198e06a465b50d78322067467f4ac98d1a1ae254ccaab1592065c54c4fa586520c9c7d24fbb864a0c9c7dd50d588a61052869c2cd1cf543460de8598a19f04f410481809cf7034c73d50cd96e608c45b550cb8c62118414a8edaa1930cb43ce50c78f6a0cb43e150c585d604f4137456da11a16542b686ce9e470f5c7914e8387c23a0a861c4a108293dc6208833c8d4f15347b846a18d42119435350c188b6393285fc5150e3d42f60a6817ca1770c4417e50b9825e04b41624fd780f23f5a85bc607042942d60da8a08a16342c409d50b389c61662858c6f50e0e0852857c849107e3f5442650ad88f611c480050ab8c0e187280bc4a902413bae3428eea826b13fc2e8851f202e04d2854c5d1214f147c29f50a588223f7a4bcc4ab015225e2851c5c7211942862e382bea13f00ac099509d80fe426e02a80aca133118433f5097846e08ec6454dc1804a370284ac571037a389a849c51f09fe405c848c02b1b812e968488ba5048231c2848c22b04522e1263ac5ab0d892ece306821c97132e245d98c7f045e34d25d4c031207d2e265c48ba9047631d25c4c223044a2e22847d08f0476089463b508f990208bc69b4903877e0f34481508d8ad61652845cb7d17be08ec6174bc39786325411d8d68a113114c252862f1cf9421e2d9834d076142161e180b89fe311147f8507b8a16144c33b502d889240b2832c449096d418602a86d69d4f2ab463481b51a11312e2aa867c86d300dc28783690675311e2b8851703861662609cc4b1826175c623409f838200ec04f48698eba14ec3a646d39d4e196c78582e920c21ad483d86d309be1a1c35c84a50c8e13b400c906710d1418683d86d309da137c17490650b3208248305083837a4082840c4a50e3d41fe1aa8560a0fb002400b8096a0f704b4174812f057941e628a85190d691b4e17486d320c141de83b8d0d18de06c455b5077a0ee32340d38ad8a0ef06940d58a8ea05f01e4712ce250131400e00380989f670fa430146d384121b4a434c18d20411b4e7d986d305d2400c8108868a0071a1c17490769f67400c36986871d4e0ba47d984db0cb640bc0c68015052e087418e863b028a09dc838c0f102f9321e8388c8703362b4a838c19f03322a22665cccb153e06c462f46d385d23a9c34386d320e23aba772d0791dca2a6c0ce8a849dcb068c772507995aa32240cd8ccca0eb41d40cf81b118c141d655181991515400e17486870da6400c838c56b0aee408435c500385d23a9c32e865b0d0e3abc8388dcf0d721ad423c863b200541c63438ea7085602ac36982e920e21ca436b829702b2000c007907520ef18ec81086b6a0eb3a9c21e842b20e70384084507185d24182837c07d014541b600c800b013d41ae75d86b8a0d30a3c18d5067851a082418d506585d2418e1079061852e0c6a7d3c4431f4d417e08f8eeca0bb299c0cc8a629dcb06d462e486985d23a9c21586870da63c2c43486b901563b9282dccf71a06089c11282231a622e8c7f18c6e8157129431c80ab1cf92a365468c99035e31b282cc2311795415e6378a8f035e326a82ac22317bd414e034905180c6007a62ccc5920a233cc0c88c76a0a3065c0ce8c64a09f00540704c59998232d40d48c58a09b371c80d8096a097412c8268c79047e2e0a826c23d04762eb2825cd39174a091c6385049807203827bfc5311efd411e252858d0c721aca822c46309613f2e2ae8fcaa08701bc00f5041807a40fe03a8098a07b01e404c503b8c060eac2fd5039807e010c20a503789ce13b42df503589b616fa36bc14d0cba14c436b4fd58ca2112c7ea84b29e031ae478086b6a06715fc2c1885ca06311447e5502f857a0b0408a818ca05b1244258502b825e04b415e44678686108c233839ca053127408c50278c1a40962898642a047373c35c502188ee11e4161501f9de63e8a80ec5350299406e01c803d08293c063438eff1e013f7601d8fdc9f2301d4053469f8d3e024c7c850199a4202bc5764e578d26395a80bc53f202b1c6437f5013885a10ec1b950118a320dca807c61918a540362758646a017194c13d472f845a09ea375c6eb0e5d40261d583eca00f00c404c500586f60e7a801c14d001e087416050018b221ae2340c4570d013ffe2d286c69ffb07fc05d4ffb82260872434cea70d0e196c35b88690d713fe62d58b129fef18546294ff58b221ad27f9c32d18813fc624a8eb09fdf36bc6a4823119293fb62c286a49fd7185c30a88ae9fcb3f947f68feb197206c454a4fed8322069c0d28a9a9fd706640cd8aac9fcb3f946348a7f033e315a7f2cfe514fa06ac62e4fe9832206a40d28ccc9fcf06640ce8d089fcb06540c98a849fc700fc7f0c51b028d3b4629d8ed09fbf010438f45298a52149c21f4fb38a1a))) (q (q (ReplayFast.packedGroup 6 0x41141ce5225892612c27bec63b1ef9481e14892069d2f10cc0728e96a44701041b752219d0239b27b5c42b1ed5487e2d28808a43b045c1c8521b9cfe106c2288e00a43306745fb5217818e46a601f80e09ba3394c8d48dd10d653dc60208f70a21f06d46084415882a192c73f40d781ae443a618c45f01ba47ba180c3011861485683c871e9e3b129478e521385a248128fdc5150a2639f27cac6171f290f161e291faa4230b749024f5986f63d62907c4e30b2d48362be8a99034606bc65b4fbd888e3ef2905c61523b5482641b832d1041443e089910ea40f01a406d8102a40b12748fc520385fa30ea7fbcff7050e0a446175201842a132c09d51ff85aa39da8fec0a9162d47ee2d485e0a3f3023c08e51f580aa028a8f9d01b013147be1998de3203640e40224fd99fb216d41f1847508ee0ec421c86cea3db127c209439b877a0e6a3b9c4970ee512ce24884b2a24f112c33443a7874e10fa7fbd12723da3fdc3fe8f9323dd3fde7348ff6a3db47b48f7438d89361a94234838c9ed30d047b45127a3de0a2489351efa3e23fdc8f78e69117547be7fb8e6923de20fa7fbcff723e3112c8f5c48f09653fde7fb86610c8a47ac8f691f50ff547ae8f88ff78cc219147fb91eb0cc219148078ecd117647cc46091f7850e39ca8f9cecd1152116c22384c507760f8c456865108cd403e8078802a3d747cc8f591f723da1fea8fbd1f30cc219148fac61718a547ce8f591f1916620dc8f7c2cd21e947b616a90f4a3d7111c1f8845f0ca20a1c18481f3084619ac13e83410a720524036817b1eda0dca8edc495065a476a8f4c2851139479e1ef88cea30b0a448c251e5827a07a21a5c0e50695478e0368fcaa3c324d474c88bca38b0dec8e251df8bd21b3a808c45f00da0a4409e8f731ab209dc6f79010a3bb145419b51db889a10026a0cd41178208bc64751d98c2619a28ebc3e31e2d47562238400a3a7115c8e8c3df097946fe70091bf0675473e2bc8382a39b0f0c6f051cb83f602ea8e4c1fb238f0a1c18451c587860e728e1c3d11e9d38a62278e28a383115c1a383df06dd46fe28a81e0a37b15f435051bb889e406c8bf51b9842234b28dbc09315e94676779919c9f930f7c1a384571f9244828dac05f224146ce29d8894a3630f5c049858307253f662da83e31fb212ec25e51af9cda1b3a8d6c32b0c2643ba8d5c191191946a62858560a34f09dc2898d58a34b0b4c18251a385fa0b0a8d0c6390b261aea8cfc6872001467635c86b70c4e373a436c4d910d9466e6ad824119052e965d28c7d1a6608bc5d85199829a0d3429883b8a2d313648b4511b89ce13c432f911aa32f14a42b0519582ee38540c050e589ce0c9c276832921c9464e27084e9025604a42b08178a32306f42cd518f809a028a4c7c9a3131e08bc4e3518d852e08241904f6d80863db2771c53b1dc5462e2f386cea31300fc8a85187819a461609e8276a30701d40515181869e10fa8bfc44f1c52192c861517d86ce378c19d517b8b06081470dc09315650d2e1a58e1aa2f304a409681de872f0604435913087230e442318396a2ef08ac69d4f1d8c7a3c728baccf9045633b2898c18102ee14ac6e844c185f644c42604fd1827a3f428b9d1710a2a122c34b85949e370d9478d424d818e093410e51718a2a15bc2ca516f805e142419787210dfa04dc16c8138a2db15c42ca516b8a1615848b4c4e30b29459e1068320a2cb1a746d940678696019c1b9516389b613ac3215161a2aa4092626c57f1899457e26d84eb0c8145760e7859aa25705e48958180a2b7146401e871ea2b3109c24551578c1a44ba8aac4dd09d616528a9c3bf096d454628b8146a29f061c161514d87863d228a5c5130c8145266678cbd034a318a187c30f1871451e34386b8a28b12ac1a38e1aa2870bec2e15141841a0c6a89fc58909ed44f617d831ca277339466e513983ee02ea89bc58501260e4a89ac2fb063544ce1df88daa26310ac7a64fdf8a2a3f7a897c51b0c8544b61da83b9068e0fba78ece7f08a23c72895c04f02991a7e24d85850d3d403626d900ca25304a4136433188a20cc2893c2cf060944961eb85a92009448e00180050145448622b83df1cb5447e2bf86a0a23b0f5c0498583072d2d3e6358fe719752cbe59786170c2a2262597c8a10c3223a24ffc9b713fe17445024b1d969e2c740cc8b2e99cb331c3318ce4a2370c9c1fb843ea233160c2ef5117895a0fd425286871b8d3c2622a80d91e1144561de83cd104d19b6223866ca227349c2f88d2ca223358c6b7838b1599443e10b80ca9f0f2ad41ff8a548197038c0654d0b88563e1a682cd051a160ffc5ce510d86960172885c37506de4426287871e9d67111c75951078ea61d5400f46678cce107c336510581ca0194082510380da0a44081510188ae0f7c25f50ff893a104a7aac4451ea9437e14c90dea1a315c486850cf851a433a833c2f120cd240e1e98902a12f08fc84b4fe783223f9a1f9c4931c8903061f980c09aaf12b46ab42f385e643c27b8c5191ee1027e03c809ea1fb116476d4733895a1cca09bc123026d430e22790c2a0bf116c82f4fe384d63f8a87dc4a31e5143e61768ea4a1ef086474050f5850e0c12879c11f1cd1386e1fa8e1a9e6b122c0408f349ab309dc136860d0c81355e1fb832708c2195c21f4ac39ab2) (ReplayFast.packedGroup 6 0x64c5335307a6064c1653d8c17032a3002942c4eb0b39101e395826725fe1924942840720714c0e0c7809ca603063c97d809d25f14bfe1338fe0a5fb054c08152fba5f606bc0d18bf0a5f72ff40ca8c10a5f329a453c819714cd4bde04792408e47037c71443a18b4a0e82284c509065e1c8c09b52f587b63e7a979c6571db61a1c7bb86210cfe1ae42b586a6a26f0dec89b4ecf8cae3b3a978c5cd0bae28027f6c49f05ba3fb279fc6571e990ae615c8f3ea10b024484251d18942113c8e852ef801a02621c8c69d07214bb624e809123994bae252848a9fcf127c16681111fce1ce411f811a9e37116c25184bd0c5e422474780dd25923c6c33c52e988c20a5408452e782220b5408e4c3d86aa0cb41e88a751f1630f2972c1031a160dac84c52c5a58a4a1a971c6590caa373a970c06902114b7e31b8ec4a5bb0af416181131765404617590108827044420952db823e0a3c172913ca45304f4914457588861cf21c1c57507054b662878676a5af136429286490ced4b560718e6aa5a711741ba4b5f8afe177250eca1d16bd4b4632786c696b710e421482950cfd287650e835b16b54b3e2858594a59b361466792cb83e232a2964ce6901e638a22a1c06d0a854b1e7f281df00954b1668580cd1ea93a1e1768e8680ef01dc04c52c38446353a083c10502de041a960c17302051e2e3c182850f511e163c2878aa57f43243cb405181ca0142907c1a318ad466e26c920e965f2cbc47d88e70c36227a3c5c7bd0f16186c3ed4e9781c63a5a759c64f1d65011606d80449fcf0b541824c898122294235ec2ed0d79317662e8fe91fce32e262ecc691912065c62e5165a2ca36da5d8cd870cc635fa39acbb10e6a466a95ec24318e134ce1168d3898fb31f4113823d18e531f663e82311a651b4e17d86d2a45308248678179009e1b5a8a7c01f1c2e453a7e3c58d1f8d3b5e24c8ed690c3118414e886089f7008c27d835b07fe0cbc914854082030404077843ea57714140da90909cdf128c73746bd8d0e128c94186b90d7a18a477f91ae90ff16142bf887ea573192433e52b785ba161456a514185ea450295aceff0bd23c4a75fc2831d7d43c62c890f0a567048458b52b1a0f61662737ce6f21f53b460fe8ed09cdf1a1c32b918b1cde1aca957c65724e54ab614a8e6a8a4f1adc33c867b0a4e3bca955c0e500ca150a954cd83191a067466752a789464a962c892a38d1a0bbc35c5201822248126e5c433084a372a6f1cde3082942c62508de322fd30de2858678985b195c36a4c25899213448584b77985a2ddc61b823f184930b66168b7504722dea616c237048a30b283ac365066d34f622d84c49917063c2cc4bdd845e08cc5ee47098e061be4384920098f301c42b3c56703092eb663c8d3d20ea090c1148bac98f34a8c63c8c8b046631ca63cc22b048a31e2951cb83170e08b45c650759a7a2e9c1188bbc9a7b091c120822f1a793b967729075036e068453e40d5817e0352950c4ff02714a7e8208ba906dd1b8e08f8eb48c3f02fc1ff860701aa1b8c30f529da53a08ec1178d3aa53b2ee41118baea5372df41178c22a5334a6494d8b8f045631ea94dc24104522eba94ccc8d177e08bc69f5297946a0d6c6bc425b84b6370a94ac50d0cde190a949c37d077136e62e885d71b714a463289290a08f0a5c8235291889619aa947c617224d411e17383209d830fec1fa80e09d4f12948238ec10d652a167538a849d8b115476251ef88a247ba69cd28f18f234f411a8d38a51f4a3c64582231ab54a3e110822919054a3616a8306a48f196432a84f71c9e491a945c5b51eed4a261d883b5069e028a943c4610cf54a1632490d50c852e165c2823319053a9e9428ea7034a069c56a4ea7a50a2acc0d88ea6a50b06cc0da81a915592a169428a8514fe06dc7534a85835a2a12942cc6b151606ac64452838d0e39e2940c65304f943c617b90f0a4ff123c93ec3d509690e7e1bd83c3073d49ee25286870d6549e65e58d730476327a93bc3f507f2192293ac55f0d8301b4890442187aa12c21d0c3a1073e108436043c98792118a36dc37b0786127404886db073d49ce34986cea4e3070c8a8526f80a6015c07d843ea4770a6486e4bb7a47623341ed88ec97632ec45db8243170949b606982d714b549ae14d9098a4d312943178e84a4cf195c7c24e278ae2389a74fc09d1d3d4996141830288c712d4231839ea4c7124425a510588be4412826c3f520991dc62528770a0b7087c82d4467878e119a1aec44d06b91cee222873aa4c3152c33b434388920f641a1525f84b249763068648896f02a45b2439d8792496c25b8463083a0e728fac07f23e941161038b4086870d0c822506587b2419292dc3c9096949661418304a4af146c3244a85835e2a1292ac6590cfd494e3538180a4a300fc0a3524f8a261922352c6850d49493652580af1679492e1fd83f9043931d63428c748d8b1a1436252498026006419380a30765491e2a88678a02701b4809522f852248ba922c52d0cbd404e22f90130211490e0cf8cbca483080405d523f81e205fa91ec3c9119148ee1ec83dd119d48e66318c9b03462a3a91bc4910d4548d61fc8646a25304bc894523380ca1512918c5811b0548be0368544a45b083489a522b9afa1a746d552298e3a1cb288cc2052231489e30a8664a08b)) (q (ReplayFast.packedGroup 6 0x21d61968d1890bb0f6c768461d8c3a49fc44447f181be106230ec88f10ba187444888750fe20274048804b05220a1c566488f8fe2024443a804b013a087c16682f915b121d608f8b788ddb0f2c1d0461d8dda21d43f8861d0096220e1e8887b8122472a376c7f1013a1bb493a887a8ddb02441e186db15da0f94447461d823e2c0c1aa86610c3a012c5b68e61065a0a6c5398c408c3b116458183551cd2220c1968c410dda3cb45398105052a18725e6c6371c512de604e8ea10fe12c0e22d8eed160602747af8a7b0b36313c04887ed0afe1fc25b8c6130e452dbe22386151de92db64488e6111052c0e75187e496030f8c2624a7782223b82512c4591d5a0f942ac8e67094219e421c8a2494e71bb4796810294cf40e47f04a658ca2119a515c12b025205e2514c111023928961b692d30a323eaa511c4390caa3d12086c10d058d096e306825a8a8f19642a3867e942f196432a8a16944310f46e6806d1bca151250bc60310ce1802508c16704dd229e0ff809101751cde2d6857a8e4b114c33f471d8cae30b47bd86d08ddb010419c46eba11218bc25290791e611b9e07d80eb087d1b7e1f08fa08c3f1274209461d88b603bc7348eed1106217486987f08a8312943438f0089f70f9478b439f8b560e7a128c50b0bca165a030c56b0bd21662016d2890151008e5158bdf005a310403084fb0046065c60b8043031e14740a382510346053c04e8a6d14d609e453244fb805a008c0d18197034228ac2be818f09f64c940b18c0689f72f7c6ef825d1e0e14745eb402d8046068c0cb8a2b031e018401684fb17be09740b18a69183e303a27dca2b17be13ec01680610046065c0c78541181e30ac98d872b04ca13740a78be91b8609e460e454189f6018401181a3032e15f42a0816725f115060c785110e56009c281803b1e0e4bfc0b3821f04a22dc460a8c030b0a187a27dc02d0046068c0cb86eb09f628940b38a2889f705b49818a76899f115473e402d945600b45ef40499a164262016c02d06b6008c0d1857d031e4c040b2809d142100b601181a31456063c0168021004e01245318f2b1601012602481a302ca1b7a024c1a3032e1b9c512402d80c2008c0d181971456063c02484cf0a4615045e78a6917c600ec0a892ff180a3054016821f047e089c7838b7109f6300a2a0c0490a46133c03080230346063c3758163029e2f9c532803b25fe2fb4016821f047e089c7838b6d17ca13ee26e8dc28093018428180230346065c515818f009218745e78a690dce2f8c01d86df02a24bfc6028c150cc613ec2a08b710e5a099438e461d8092008c0d1818f0dd6053c532861d16051bae5158bde8dcf063c5e78a69160e00d479540498046068c0cb8a2b00921b7c60b816517bd1b7e0c78a211422285c30ec03b1e55012602486eb0a064c9a030c023034230e2016c6630a0616142c1861d0e6e131a011c02317ea28ac5e6816314e5008e5158bcd0afa00b45fb81ad17e2053c5f08023216e1b9a011ca2b179a00b45fb81ad17e2059c5fd814f17c2148c0118bf902ca288c45382810afa2ffc78882390e4a1a7433186b5118900b60118bf90a06229c1aa8a2b179a15f40c7802d00c21b9c0b38165029e2ffc5fd8a2317c2198c29193190a8213ec533872d16de00ec38e40618afa4c02016c6df04ca00b45b7402394562f340c7851d0086051c0308bf50046288c0b2815317e22f840d68b7917ed008e0308bf514562f34021818f0a3a051c0118bff25fe09645fb8bf3035a2fc40a7931c80c328ac5e68043031e14740a3816304ba2fc40d68bf6804728ac5e68043031e15f40118be1029e2faa011c50114562f34021818f0a3a051c4538355009230fc5b7802300c21bb438c827917e609445fb81ad17e2059c5fd86631c4130fe5158bcd031e010c28e8e1f028d229e5158bcd114e30fa70fc25721552de612890aa914f29cc5158bcd02ce2fec0a78be10a462de451184f902c62fd42be8e1f17ee229c3928bff216f0964855c27917e51c9610f835b09f2198c34e84fb0a822dbc39682570e4a42ac5f948a78afa28ac5e68b7914e6058c0b38bfb09f2053c5f085231c3e2fdc511835b17ea1b9c5ff82390cc619e44534e1f94460d6c0138bf5031e1b7c3738bff0206198c01f80930a82299c396871d8e3a42da36fc26504ce2dbc5ff8e1f04ce2ffc1ff825104ba2fcc36f8bf4a16f009c1ad832f07fa038400a8e38987f38045fc4a73831e28ac5e6857d25f64be401d8a72983f14447834b7994562f342be818f006a2de45f5d2fb14e64be25bcca2b02ca2f32582c0bf216d29ce7958b049457067460046e7831e3f8c28d8fe11e0e0084021803514e64bec5158167029e4c5c5fe8b79187e4c4c5f5812500e20c8c02480610dce1b6405f8e07183d29ce97c8a7914e628440b3814f0a0629dc532835b2653148c02480610dda1c64993c5830a7d4c469888a6f14ce068453c5325979a2f6c0d08bd4a6470ffc6205219a64606cc90c532397fa066461a531783464c5a515ca2b0346288a990d321179a06c45fb5321833e066c5ea531f89d61922375c6eb00c14c7613c8be0a637017c081531997fa4c5e1c58bf8a62b1abc8b1859ca62731141ad8c3ea6234c445fe819f18694c460db81a317ed4c3e0b3930d98a631243318c2ea61706545fb530994de) (ReplayFast.packedGroup 6 0x123c77e4e0f8386383a5bcc65716f12c161198b0484a315ac1284ee58c124a52622c3291889388634c8ff69c3f43940564def810a473a641cfa501590e5e92983968ee311543b84c4d87ae4462622d2490159307e2519000983b12848dd4c1582f203f40bd4c138cb214ac84c472589b2139432c854d0e4a1922607c0311e5530160d481af14c52fae1eb88be96bb08bc1198c9e96a715c471a4a5f89b64c7a52cd059171d295e52c8a5f044e295a598c5051b812c4e1e19136961b304c58685cd0ba23112586cc110b92303a585caed1b5606d464a4afd845e3072527c49309691f7e16883068fb30e2c6bc408d8932023406881188f2704f41488176815b2fac056477999061f423a8c13d1bdd1b6e29d8db6815b1b6c3bc80ad1c3e1d643b28661001613b4278801d0032137c009811f17f21d44320910723b61d343c9875d0b2a31323a8c3250c26185c30a87450fe21d5236dc7490ef202b436d87590ca20a1c3b286611f7a2fe43aa46db815a1de42ddcf930ec902b63a880ad0b761b6c2dd80ad0ef21d443ef87790ea21f64005801901321b4c00980a50b761d4427684e70fa602442e285ab149d1f7e3d087d98896454a36dc7490da61d6471087668b7716ec05680190026029436d905f0e911b6e953906d0d321bb404a8a50815b16ec34c8751015a1b6c3e2c7c307764a9c97b86ec8f87116c7a346db9dde1f7a056c019002602b417f92b28b771de42dd91f717d61d722ddc5bb0ea21d2436d87a48b7716ec36987c30ea116ee27684e70da616ec3e287d920be1f4a3e2d05f0f891f663a885a50032004c0528b688f87438c1e447b58bea13123c9c11f1ebd1de658587790ea21e4c57e87b50f5e195c93987c30b4230541cd87968f6b2bf43bc8b0b0ea239643ec8c15161a3d3c3da47d99616396457e87670ea21b6c3ec4afd95fa2c4c08f87789627006400980a50d7e1d442d58b1309da139c2e24b0d8776047c7904afd95fa1e4c0098019014a1de45858325161a30543cb90c916b92bf63c98b0b0ef22bf43a44b0d8d7e1d4427684e70f4a16ec2d28b6895fb0c9487786370f06430c06690890f5a044424f82db02351f0e58584ed09ce195c2df92728f271d4417f8b0b0ef213b427387930f86195c93985bf182a1f7e8e1874c8f87004c2738019015a1d4427685c505fa2c343b347938032004c05682ff0ef22c2c19281110f26127c16a8e650236033486187c305fa2d4c60f90c68f872c2c27684e70fbd1e4e58584ed09ce1e4c3e187df8cae49cc7c285be8f87006400980ad0ea213b427385c505fa2c343ef47938026139c00c80ad0ef22c2c3a88325001613b400e908909463b4c0708b310b8a0bf45868afd0f86034c3c94b319616195c7c28b308ef3387c58587790fa639643d08ee50d3230143ac90d321961e22772ce590f421f443ac82d51cba499c3e24e678ca61b223bcce651c3e1de43d08b0b0ea230143e887591cce1e24768c0d314ed399e14d84610c623b247338ea1819a29da733c10900be42123bcce1f0eb2387c58587511cca1f4434c8c050222194c869878924261de48788e669d0f002c00c80989ccf3ffc3e24e21877e118a70fc39d0ea129360498a4c9bbf0e2c5764dd188ba0dca231c5ab08c52c362d58b5696171d4458587c90ec2124c92d4b0b8ea2004c00c80a51616047c3d4876103f63b2a585c75109da139c58587dd0b8a3fe2585c45b064a13c426f8e4d0ec21f6c5fc8111093e1ef43208b0d162a2c2c1ff82fb02360b543d44d6b88be0c94193806d06dd322630a811f18a5320e30a87b88f771eec30a87d6987f326c57a819b19cd2fd66678d0d032e360a5c2c6150f392d268618fe321dd2d165fa904b044e08c45c24b31a06e3dda592cb5716622d14592830d03d62cfa5a2cb45169209e45924c2da1b63b92615cd3918564af463e4c2b9a7208e463e4c1f80da157c8704c1d847630623d9cc1d0eb2127c24c8c048f630c943d890890f6530762488493091a300a60ac3e51f751f0e19287c321121f7a602c3250fa242243dc4c03864a002c00e80190026441c844876497ff02449734bfb8c6e1fc25fcc4a121d52fde1788fd08fe311543f84bf5a096439c112822f19052fce90c93248ea32fac3a84bed824229ea5f5c01300320294005809919112fa6240847b087d11c623884730a51122623c848897cf1a348354be58b5223825f1c4a51cf92f8617482e70b352f5e2c7913e96f3116433b48798a36497a42cc4450a76489a375c6eb064a422220fc4b3083e3af2429c55b0bf51bae22986ea90a3423c5da476b83da35aa3b4c1771f720602376c61d20be1874251804b08b6216410384bd07762de475f91c706120c1c14082c90dda216c74c868d1d0e220435c86130afa177c3b485a910f11da61ef8ff110e51bb622d84a3097a3b4c3768f1b10aa12641ef8bd710a11bb63b5876910a64bcc376885e97af11143468fa90d6d2de622d84a3097a081c8fb87ef1e361fa45bc87e707be1f9424a832d088a1cfc3a0830706123d5420082c905020a0c06686130fc209dc35a85170a4d2de610386ed0fe6432c18482830fc1216622d84a3097a012c0fd885907c60c1c16480a916822d642fa914705f9216602587ed1d7e471c42c8ed311192db61eb88a6912318bc35b488f84222ada444c6871ba1)))) (q (q (ReplayFast.packedGroup 6 0xeac15889e7070e2792125c047136225dc09e8f3a83070fe41fb8f78808f10cc21284c9008e0a0426684d3021104ee175804a82630fd47b64047808e04c44eb824b134104c609d847f13ae04c40c181f301120a5c0fe92c688ff141c023413b808e141c09d813109a213240c181f30112077c37081950fda13240f58563022e11fa370c5e7140d04ee015819500e2087c282813b1ff21bd22b1c9a71efe25c2283c2490a0d00a6015802912f5141e14f89ca85670e1c15944d582f20604269c04f1e3d134605989fc899b07ac4d74047808e2712264c1ed1419011e0c184830902084c02382c9058911fe4be81ed13222622092c3f907ee219a023c4c9008e049423f89a504ba07ac4d3447f83d62652092c4c9032a01c410f8131005611fc05f812512fd011e264819500e2087c02384cd12fe265c01480bf08fd1336023819500e2087c0928029017e11fc4b78f7f03da267a23fcc250e120612092c19500e2087c4c0897b04be00ac4c5850702761bd43878ffe808f1324023897f04ba2602023c4c9032a01c40c18125011200a405f84cd0e1a1c2c38281ed030a134c370804708fe05444e944cd960a054409e814313924bfc4ea447f8256120c23f83f707f63dfc0438f628993084c0ca8071024a087c14084c90e1e1bd484f84cd005202fc2b18b05042a13542688279030a1c0c00080471e3e26b22b1c70b0e0a159c0c2856303d626bc1fc83f7025614c427b814504e6144c4ce44cd899209e426649919efe25aa387c7010e0e061426881eb042a02fc266c96b1efe25f2264c1ed032a01c410f898913be02fc264899f213e1bd43808707030a134410a44c9832a01c41fc83f70252099c5058b050e1e1c2c38c87050ace06144c88a050ac6132426681eb0a2e076427b89ab13d214ac1858a010096198c0fe853c935b269c4d68267132940062198425021126960f589a49fff07b44c44ff98e02159a7fbc3f507f610cc21290729fa30fd41fd91a89f7713fc291853e9bb717ac80448658a4a2192440c61b0c2e220242ac85b0c2a2152432c3f907ee142c4324d098bd233fe2b585be998f00e476044bb8d5e12ea65cc42522b12b560c98ad494a7063c0d6819715361cac5294aad998e32e454a81a1155932e60db81a31971331e5598cbb033e342254cd20d153206546634a8ba41a33fa53eca7d034e06bc0ca8c6094fb28dc5458191154528de0cb81a914f927c60d381af133927b611e92c28d970e2c4f644bb8a2649da1d4c4d909b616f2159c38913e1020605484ab062228dc75b83a505fa1a4c9398431010241bc24584b9024102061888121009a0154008831105fa28dc75b92730cb6197421886930752198405483a50db6020489184ab07c612e41ef84bb04220ad4159807705463f440f3817d1b9e03cc148917f0c8a2eb48e486ca8db7004c00c80a28d97198469c8b2f0db622721d4ca3701020c44090845b18fa3eec17e8311015212ac1d48121097210c422d83a5087a0ad41f1821107be3adc04091231bb6197432d86cb20de0acc03b82a30022004c02a80631fa205f40f380f30522373c20a8beb0c8a2eb27e8c1cf028215ec7574fbb946e3adc188927305f93dce39a829f16893ac62228eb09bbf46d405b4d39919e34ce5b688069713117c0368e5a946f42ec0409123015212ac18881211fee3f6478b845b042212f4360847508ee0ce469986cf075e10fc7bf80ed020205f40e681cf171228da699c4390d9a0ec263ec29d056e19fa615c53b07b636925decdeb065a0b543fb4b8d97122b9c6cb83891b3528de6cb8ae7016228da5c4cb891b560e1c57a4b89870a377a562c07f0145020618880a9010204847ec82fc8e6b1cd45c69097170e08f45de48a791a60cb44744851985631f469c42a58f860482040c5391be6448c18880a903e608440b9817102ce02040e981d1053e0a9417782eb0546048422d8d3308ea12e425080e11ee60ec488585a10672229c5c483d71f560a0c4288389070a2b127d5c3d1119d229e7d588a70ffe21ec44e48a796be229c4014fab87ae0f444524beb90022fac45388be9be7003c00a80a29a670c4417e83110242116c05484ab1fee3f4424584bb06fe028a615cd33185512ee02980570976376a6f5c8b3065a22a25c6c735212e08d411c8b8c9bb7376c1d284bc81030c440b3817102e60844054812108b637ac084843300a641bc051807500fe02040f3850b1f563eea6f5c3110242116c0b38211015237ac03a807f00fa02040f3850b1f563eec2408ff7234537ae18880e70242116c0548deb01be37cc7fb82fc9be7028c02b83110242116c0b98211224602a4255843f0a520adc7fc8475097202641d8910b0d9a38ec6f94ff9856e08448918ff89bd7028c02b800f0422448c25580e11d8237ac2508529056e3fe625e84ab074a0f7c15a80991be53fde240843108e60c44090845b0d9e3f4675b84bc9f7704842558fb908ee12e425183b1087215b48d14fb989161a347054fab8a163adc7d284bc9f530d546fe4fa58946423215bc65705f90ad615b82b49f0f3e1c5584f7b866e1dbc96c40bd83f602f27a7c7e31eed28e61ad8a389e8b07ec0ff87a4865f0d6c1974f3180ea0eac84d4f118bde4022589c49b16251cde03f918e8a131a4439b402f805e1422780c44f21613bf60d390909deb) (q (ReplayFast.packedGroup 6 0x24cc49888af1fd615fc16d82851ada2f846ad49bda5b626f273ec11f1c572db44974e27889248921dfc3bf078224ba708c8370fd2024c43f4de180064bba1c9c091093a0dec1c94dcb87be13122b6c65720f615b243fc59b013a21fc57a4d3ba25a0fb2236d21108da3fb2680c475090a1ada5fbc591041e04f45fb81e100f2026400180310ed1336614b90dc99a319e432a86489277399449d4ccd8a4a19fa4dec933125e26f472f89349977399449a4cb79a1a0c446ba4cb589263e72655c201060d324e148814300d205da48fc91f0abe2e22640cebf116122ce16682d5116531de83b8c719fae2ff2636c3b9015931ae2498eea885b10f421682930ab619f23efc2030fbd319e769893698cb272461a4c6185f6419a4bbc55b12ed31768e28f691bc1316e0f481df23f645b262bcdef0569312e250844f1d72134c4b84881889e45848fd897090ab220442a4c2995b2360c0d18cce9737393c35a4a8d973634041198cec950327ec82446cd8d9a197e304865e93db2a3454081a913d92a361118227151926264c48d3b18f608f46aa4a81950231940d78c76984b314c1238b7c9313262464282311ae516362c690891d1201047818dfc9837191c2a384f698331a341624aa3954634349218ab695472a8c66781ab154d301665581eb19a12ff68a48bfd235634325fecfd3032631ba1d8c32706520ec40564b4f98ba2d3c5fe8193035a31825fecc6b0342315a5a7cc5d1fd206cc5a74217842e38425f1c3b1175b3cec7b383b2971717ec394817897032b3c55781a5150d2dfe25286890c4e1ada56ac2e915912ab656a8aad17352b568ba8aad955a08dc1128cee955b2e741108b98954706540c98ad895372ab454d8aa3032a2b52551ca9b199a06ac5514a9b835a06bc0cb8a9a93ff27fc5c04a0187ea4baa4e9ca0113a52c1623085471c9e491c9434ab381f23b048744a99801e000c0704a9599da31c40d48d3693a7274c6334a6788aa299a545ce890cf529f653e8c0517b6069c53c4a7d979e443c534499194fa264253fc03502da3f8433c4a67894a3c545338be28837129420d4a55835e32d250bca17032a068c5cf4a1794aa065c52e4a0d95322a2a505ca671cf928160c881a7154d27d64fa8c6e940715ac2f28e2a9323264450181b5241d280e53f819d1529280686c8c5b032e32024ffc9d1032e2e2a2b1d29d0ac62e3a4fec06d0abe06024fdc015000e025a4faccbd03362ada4f9cd2d13e306d455b49ef800a413a4f5ca8f18de065463149e98476323a4f3c1af1901279693c89e5047a08fc5c749e59772091c64249df8a221caa4edc51b1e0d275e80c8a3a93ab06745cf49d3a1ae32da4e8cb95172606a45bf49cd83e602d492649cb83e6415c0d481a715e9272662783171a5926f617d8c3a935f2ecc4d6c015200526ae73480e093533aac60c49a797b230a41118c1a934b186c629499f81ca48ca364c3b10b421b22235c3d70afe11aa4cec29720a6040a4cbc2f7230d265634982c6932329f46358cbb03362aca4c5c3db0bc126261118227193d260e0c68f67022a122a4c0d2fb25f125fe4bf898119ea088c6364981847a089c632497f9a02319c1188cec92fb0a44970497b886215cc74449779eb6083c50b867e92eb0a64353867892e343bc77d8e2892df0f8c7904867809a0eac432c07f014d214626c90b28efb242c196892e8e631884308470f804629e45fe819b17b51c3666c8aeb0336324a385c51703b21caa235c46b07251c265d48a348e0b18fc73f46e183da3002365c35b005d158e642822518f513e627c88508a1f0c9c05686db0b6a0ee2283c349020113e60798bac89a7143c2868e7c89a30c946ab80e721a913262498e9088ff382c28b81de85bf195c22c90fd0a1a19fa159c6451b0d09ce02a901c84bb3dfc654424b8a2e144c39a413585661b2c4fd40478526312a014c0470496087c12e802908fe132424084310d9e04cc37d871713c2263408b82df05fe0bf44f5404784ba011c4d88135038e0a9c5a9829104e504d6125825d08fe132450384d103e6087c1fa8a03141a04d41c5835513ee0cdc19c8f2d09b2000c79344d187ea281c1c589f70712143c83a89fc899309744d0447f834e097402389b113e2063c713896e84bb011c4d8825d027a11fc0d584d309a111fe09e825d008e26c4264847f09a7389c4b844c98992092c02389b1085e10c426982750a6e054c6e544d38992092c0f984d325e227fa269c13d0992092c26981f30bf61fb2269c117130a0e2c1fa8f6d130513460d584cd835e277212ec4cd04ba011c4d882a7037e13444e089d104f226a4398897489a3051402389b1037e15c4176859c899b0fd47b681af084a1324133843104ba19f402389b1054e06fc125838b099a27cc4f789bd13ea27342b2851f09f2049c30386630efa1b72266c38b0b9a27ca264c16d1b9511fe4ee81310716276a13ac12d07f20fdc2b8851709ed092e4c68047136225dc1258f3b05d62782125c977022e092c02389b11e76063c10f82750d320b8c38a86f9213e268213ac275049600a402389b11e76063c0f9808905d607a409688651efe26bc10f89a108e6109409986ff0e3245a42e385e70b66280c25e89fd222a3eea13ac047136204b40f98f3b0496022417581e90aee0fe41fb84f717ae049428a869504ea) (ReplayFast.packedGroup 6 0x21fe249927c8f733ba445643bf8da202dc1df8ea11d1d1ede31784531ed10efe1df87b709263e7464047b7877e22bc7fa892e877f3a643db8493196a12d41dd83bf123e21fa3dbce991c551b4636887b724fe2474463926712663f9c48347b78da21edc2498e77059a0b547ce88c08f6f3c0c368c2ff024202dc45587c50f6e1afc93f86d08f6f49fc49a87b90f6d22ae17f8121016e1f148ff88aa8f8b0a54230863701be2fec0818d0b0f8924ce92c88bc8c67114c31985510ced246e2da92ae92270af47fd82c2920f399445e48c79d7e22ea454c637052a3b2445448ad9d7e22ba3dbc7b710dd22ae4998cb5127122a631b80df17f60a5497483690cf120962da8f748f8b0da433e446b812211ac8f645e187ea47ec70540cb81b2032a284c3b3015910b62bf882485a310fc02d8176816f3afc05b8fed05a212645ff88c51ffe4a9c5f540b7885a3fb42f087c51ffe4a9c17582d103f60ff44cb83090b420a042d385ab027a24a40488a77239602dc06683d100be09dc48991c10c76375c891871e885b0bfc28482fd1fda17843e28fff05d60b440fd83fd132e0c242d38281129a04f41058f6306022cec2168d588f8b39942f046c9865a35e22f0c2d10a123fb473b82d50912254c9538b6d129d10b60789194880b1014137441388be478a168c5e1085a22ac16890d30826119e34c87c488271264329841305aa231c1f888a9088a0f4423384231bd622b41a0846906f20f8c36448c7853a2892168c42d0a1217844558dc921a61e243c388c7022211841fe82ff0ca6241c16482d110ae1644952887b0c5a188417e8be72042084c0c4827b0502306a483c49905fe046c06681211f11231e8698fc6915710b42f08e6511070a5423085471dd224ec30e8111242510b62f08509053a10b434c849911064a9c3768489012a28a2441c42d1dd2400c2218f851eb6414c309873d120e22aa216c42d052a220a216c42d110747fc86988c6885b10b451291ff1106246a216cfe905aa044424c82ff1c8a033408e808920d610b430986a1251a15f40d781f317ee4062835c1212559416632c865517ad3fe61758ff8a0a7156c510504f836a29ba825c613237924ee105893a9257156474147df85a20b5430e45e192561f7c2f090faa073169c69747df9b9224ac3ef90391d7e22da81cc111052a18c490990388fbf14243ef8fb71b92400a3efcdc9125614247db87de932f194c36347df852a18c43ef8997111540e64428997932e29da81bc55f10c20a745105019926e222a801d0d3117924ae7f6850923fe2db44a886531e6e24ac93a8883122937ae24c83fd012237ac1c74fff891232ac3764ff9827a4314202c40504d93fd61668e5c9fdb142417f812124053fa66e4894a9fa704ac09481769f97194c2114fc79f8e372473288ba9f8f372445e4f2785d6187243dc2ef1fe91426793850908b63d1c2f0c3bb10f514262848f270bc239dc16a81fb16da25347ec820b01522d02284cf271cee122616882d50dd90bde7e982f70d0e143c8cf85911f8e11d42448e6d0a1249ca793c4991eca3f2c2f08f2704162db44a04f2783f63c9a7e9c62921ed3f2e2f08fcb05a224dc4434fcb89323d947e0d201110d3d8e26c8553225525f606d897c9d633c4c2c58eae8bc3499c2f0439387860e4a452c09903cd122624490b88faf03f461c4353801e038c1a9450f8652143a2f0cf630bc21f5c32b849921a60a7443090fd114a184c75847d782220a5487e86250cae118433f82df21961a4c9398e531f8216dc53b90ff019a0b2416a91290fae13da7e0ce7705aa07ec765892a966b09e459a45e18cae11847e0867f0a72195c2f04fc1850239ca2dfc4e50b7d178693985a1040e0f5c2f04f798d1e3dd27b4c29d1db53d8e49b8b6d1ec6434c45b4f63a19647fc4a14f2785fe048460b4f03923a39da76ac05f0ed116fe27585be97ef0bac8f2493788863a6a48ec2cd05aa22ea41bc631052643f2412c3d30bbd142675781890a111d5634c92a70dd91d4e2608b6d126e472447244c189821d4c3aa883720be20c45fb83d50da620e448e829b160a161c56a846308ea20942d786df23d6112440c4e1186fa15ea5fbc4c1106e417c418848f1f3a20ca48ec4c1106e417c418848f1daa20d241bc4c1106e24747328838923b3f042608833106e2fdc24d891d1f3a20c25fbc4c105ce384248ec11f09824634708431d823e0c72484c0150131241e1e6922490ff0f4c1e68908898349fc43f905f0da624d408884c1115e43fc43ec65314ee08ac11b827a8983130443f809120be0ba4147890717ee21f2483d13903ee0f0c1e880b7123a241c02f845f1f9521fe260887f023e34f41f180910152290404e8e7d85ce46324dec5ef052e0c7a43fc4c11266044443f8e7d115d21fe49982e510fd24ee2ad813d225521fe732893505f6418a260c4c120be38aa260ccbb1276130472c89bd10fe22c4775c1111cfb0b6c87f487f8afe0a6c048887f05ce3bac190493b99760b942608e59137a0a6c190893b0afe39f40488eeb989e075453d4ed3845629da260c4c119762db449d4eab80da1da2748d03d03c139f62cd8e9e9ab703940854cbb96da24e24dec11f0da332ec49944c1852e39f44de869305f6356c260913d08f20b9c36891430cb6342c4f78dc31bf626526adc645125e))) (q (q (ReplayFast.packedGroup 6 0x61c61c91bf097203c408f8d791b8e30743468e73040e2074196883288ff00ac68687091afa3a4c5a883a5079e013461c84b9011227844f1906f09161a348c7818708fe0792712c0af15b10f3e1e78e2515b11b2661c84b90d9138965a880751c491f660fd81ff101d1bde3848d7c879f28d401582b3815e3432037c0891b061f640f4402b80de39b4780809d15b23c641e78ead09423bbc1aa85c70aba05bc0b281591afe35745128c8d195200ac7dd872d0dee4a8410f823d05653c66736809d15b23c040378a35079e0f940588d7c879f39b404e8ad91e0201bc78c8d830bea0f3a78cce6d013a2b64780806f071235f475ac3e31e3139b6105806f80de3c0410486e3824230e2037c06f1d2e128c37182108fb338043ec4567871635e41b38071871235f2037c18f00de06f40ea81cf199e2b6464680710ace1b2425184a122d201b473690bf0a2a000c7d28d8503e205346544e6d9af2470409b8d090dea361438085690309159e66789e113c63a4c2b38d791bfa47740018e6909422d44040906f05861a348b9456780e204dc37a8701030a15a45a883871b0a0eac6be43cf9e2e39b46be406f9b060f3c75a86c9094201bc0e68f6d1fa501be7f68a35199e360c0c78c8d03ce2cc437a87010ace01bc04c8b51000600f48e08f909d6b0f3c6c181bb15b21b241c48ffa8d93474c78c43cf9b063a4c7fa8eb509423cb40f383cf1f16207436488329e5b12840dd8ad91e5a28d40588ffb9afa12e461c4ff5839a38047e9c7d915b10f3e7f68a35199e360c0c78c8d03ce2cc41e786f51b0a1c042b3806f01322d4401e83ab1fa53fb60b281e71fd32ea45a84eb59d6a2d447f3c0811ae93cb679687d89fa735f41c28d789cdb0e241c38e6c9f8f0eac34a4fc1841602727b4c18f01353d8e0f78ca89eb3487c40a4dcb8946451a49acd79126a2b62480c4571b9516a62d385a8879f07546c185c91afe056c96543c187820f3c4804dc182e205bc0b181571afe28d46468ca909fe370480a8fba9e7b07b46674709816602d43844f1981522d422d4c8470b5220ba781c19b15b13c063f5809d1dfb024c56c4ebf902218542d84e9f87de35f274bc59b13aa360a749cdf707d635f2739c813101e16c4403857f065a39b66c191dd1af11a9624d86a493ff0dec237470996a21c2456c49d593aa1fb42c2884493ab15fc2c186ec84cf07b46c2426584ce099490d49d189ba13ac2cb419193fe27440c889d4834f069c5ea4e45986a413c5ea4e2b831e0842708c40f1c1137fe153905a93cf069c4f34c3d831e30f26f5c4dd250932de65b8c38997711542604c8388aa282e78a8a0a97db063c04e8bec9903161474f4c7d94e62b9a636c32d1129319e19688ce987b2a147f291fb1bfd306e2c28af4861f0c3c6ba42cd87ea0b325ffc0f11e012fde2d385ab11b52fae0ff903890ff0ddc43f4b53a1e6012a51bc8a31d9a23aa351c6170d4528a60a08f6284bb09745a84a238c2618547628752927f33dc1178c6e8b830bbc2c885c0927b37f40f4493b827a305249cc0f3247d24d61c58d8292670f8c3e1493185223fe2497cd971f162bb248fc09d15b1247632882870cd1231e1f28f18916b0bac5eb820b027a061c0f048af890e3e82441cf59218521fe7e782c2808f18d402346cd8a5a1b32439c1af146d0cbe27e832e8e631954398480b838e2d4a12cc25922ad1f7e27f8efc8b63130440545ad8b6216b42da80ad09ed1f1e7bb85ad0b624a2c0568e4e8f7f0a3491443979fa60e5a3dcc3fd1879122632c8a2288d710dc74b44078a36101a233c51326290efe250844f03d2078416ac07923e50b366e391f2816f472405b42559e2a2d2205bc0b7077e11ac12a875323fe119c49e425585aa39dc2448b6d0599094e12982551c510b5623584a1077e39dc16a87b91d8a02441488b6d23960b341e88f3d122d122623582c909121a3460f439b8b560e6a287c5af03123842235c46b10fe220a235c3bf08d61afc45a8e9910fe22ba235c8b508d63a641df91ff12a511ae17f88b50f8e1f7c175812108d6143c06f8291027a082c68591291ec609b410c87be8fbf037c74c82ff0fbe21cc090910290e732ac1df84c910e51f1e45a83bf12920efc0888e99128e127c3e3811d0112037c946830503e60a047e082eb027a09dc82581e8916b0efc05b927f126122ce95a85f519051f1e1df87c70f9211ac16482d50a82251a166c0b7077e1d4c16682d5117e3a644a648af929239944a348ab864e0ca4636446b88d60efc455846b196a220a456c2831ce522ae75f88be8f730efc3dc4883877e3afc45c47b9859a0b54462446b816e0efc3a98e9908d632d48ff894c88d70efc05b87531d32251c16a849f08d62502319c6570c66188c4554739a35a447a1dfc0b7077e1ee439c8f1707c6116417f855b18fa3efa3dfc693235d1ce63df81111f02184c39c921321fe1bb4953888311651efe7c08e7705920b3424487bf094618c48cf88b48f7f0b5445987bf127e1f0443748ab9cda4aba3dcc3bf0f722db48ff84a125be044478d88c1059a43fa3dcc3bf0f72128c05b8b6d1cee0b3463388b08f7302dc73b82d519751b4632b845920f63e921dfc6d1077e22ac3dc458da11218bc19284531d8e1294749858d1d1d22ae3178f808b1b16343468ea68f731b441df80b70f72) (ReplayFast.packedGroup 6 0x97c33f4c738592187a626cf59101d16962d28c4c986f0bf41634c2185de1bb239cc3d70e71302625092de97cb1fbc04e8c371c35288e3308a2297bb2f74610824717a129c65fb8be4944f302453880af144d30de10287ee983b02dc92c88008e731ce405b86a5223e201430d88388e7315fc39c838c8d4b15fc3524bbf84360b1a5c3c61f0fea16c41428eb29463343c55780b1146128d61648e76941f02cc507472981622912371c3d111a111fe5df825b1a7d0ace371802b80e2343451a802b056636140578e9715b10ace5a88f7f05650c3e0c78728856700ac187847f0bd20aca23fcca91a1a2e1c51a830f1a1a00ac2f3847e861f01c451a8d0d061e11fa568c18f1ec10c3e5a88ca915a20c3c0bf4ad19a1a00ac5c3856b07563d5a364c4d909c616721e6c6c9079a48f2197c027065d1d5e5688756920723d405b8842877b240c48583bd1241303e3a98832965323bc05b883c951712b415a46779c9e2a2a1e0c3d30781188e22986230ced2b4605b879e8a130c9c194850891db15c44764a5b874a37ba476c68d1305219e3468a00805300a44d947d794b62b441ff8ad68e6f065459446c9919a0ef446c45059dfe3c4a133c513186d07269908a6e8063164c758402b806200ac8fa8b5082b706d456c402b8056360c018815b1a1a175c6bf8e1516a1056e0158d830062056c6bf85c9039100ae0158ccf006201c468681ed039336147bf8b508057333c01580b7006207240a781531a1a2fd451a804b03ca2d441338f3108ff02d46be41c99b06333c01580b7006232340ce804b03ce07840ac820b0a0a23b2050c609225d01be54c8f8e806300c4686806f01422b645a8873718e502866868ca901422d4460e8fe902f506ee0c7818c814334340e48b5080df00c40378d0c806300c4038c1f3196d00c601580b71952360c0188d0d00e22b640d7804b16a2079463980b31afa219c5c34071806232a405081bb00e207046078b508377028423f80310fae05e2050c47f00623434654817b00e20704050403180622b64048802a806311fc01580b71b0606ec0b280311bce3234667819d1fda012a0ddc1bb039a00ec78041bb9afe32340be81bb0b9217546c286c91af906ee7e081bb033a37045a89041252d30760e08f3b170d11fe01580b71b0611fc6868c1d15b206bc02581e902da31ce0578a34983b11fc6548c1d013e01c60388d0c983b360c6548d0d16a200ac05b8c8d0352012c0f081c9983a28d40ba81c91ab930760f78d85016a35f42f58c1c8377333c0dd8210983b14947e34ba786aa0fba5c3c1ef1b0917e61f485f8968723b405b883a963714f46398225170d14f6111823b174d148e29184ff0a7a40548484afb8aee3d5a4f1c0ff01da10fa3efc6231c811c9675f88128e13139496b46f78e4a19e22b3cb1b168608bc57d43cf886212043674029805225621b4cf6d06ca3c5a1b0c35507d50cee1aa833a85672d4484a92cc84bb06ec7d641c99aea0ac413c8d3e814307bc6c28f3b16a101c60f58cce80df3c64667402b80de35f41ea802a80df01bc038856715b2024c0e483cf005612bc03780710bea0fbc1b083ed077607cc2be87ed014216842ef40a18b36361412e83b9252611d424280a10b31097684a8709199d07261e7802b095e01bc03881bd199e1b243848d8480df343437b83cf00de01c428b8d0d04ba3ab40e48d8484bb01bc0388d0d005612bc0e18e6c8393054c7b1406f9a1a0f3c0388c8d00de35f41598ad920ee0e1c6bc83691c2635fc1aa85db0fbe424c37f8d850e323eec12e406f991a34341e78071005612bc0e48ad900de0d541b58d7f09fe3072037c02b079e01c40e48d0d00de179c6c289e316a12cc67b68ea51e290f3e23f83ce8acf075404e43cf946a343471282b39a1a01c40158e9f0ded01c65a883cf16622b646c18071056628d45988ad91b0600ac257838b0ace2d446bc83ef07d20da481d42b396620acc56c4b319bb6360c015809d03763fb4282c4af146a0f546be8b51013a063c0e68c8d16621bfc38c85050376333c8208f111af2361473981f107de32a41aa815b1d2635fa6edcfe91bb600ec75a426784ce343275aceb50131376e51a8d831a1a32340d48b310dfe1c6401584af013a078403c8099007a35e41c28d7d1e5a36146ed8d7f0bae4a5c7dd8ca91e622d426edcddb16a13cb651a81a916621bfc38c850503de32a45a88e151afe4a5c7494f1983d632a20e4cd0d00620724780c09b1d6b01d45a841c9895e07247364ead8bce3d8274fcd0d095e2d444328d851d2f07b47eb8cce9d2717248534e738b8e17dc2f78d7f1b0a0d6c8534e6d999e2d444328266983b1f7c37f871921522d446c288658bce4022384c1f102b232a2364cf1116a111fe5a883cf9fce30e2037cad9005612bc74f8389070e360c7098d78805700ac56c8fe9079d00ae364802b1a1a1c246be80af146a2d44026806f0ace0f846c188650bce099c667406f8056343423f8b51015e28d436487091afa3c0403785e71b0a278e39b8f3c8d9311fc0158d0d03fe20ea23fc47f013a2b640158d0d0e1235f475a8e970d32024c376447f879e11fc7f48ad888ff00ac68687091afa11fc1f183cf01122d440268865199e07942f3826688ff00ac68687091afa1b240158d0d0e1235f41e789e113c611fc56c80310132)) (q (ReplayFast.packedGroup 6 0x272c4f889c88dd3272c4f990568d3f27d450289ea8b4b2a9c0da8c62898b0b942d24497816e2102175c8ff016e213209dc49724ce04ec17580b70592397465587ec892f04ec05b8497098a0bac3f7413b85ca1a7c933813a8d472e7c68b83ff1a551a7e09d82eb01560484108804b1e7e0a84983413b892e04ea2f5c5ad255d13162f580ab0d3e02dc33084c505d61faa34fc661098a3e4c79345eb8cc20b94262813a8b4b23c405b883e892f0b9424b8cb7098b13140fa82c9060d131624b80ab05ca23c474e8812892f131423680ab24fe20f2237c3f1092e11ba265c0ab024113167c9846d05ca02ac406828723490f1e0118c4e86d706546734269959a340c0d78d6e84a322748d9889e842b29cc7f940ab98e602aa05fc0a914a102ae055821504a202fc1738e590fdd02fe10a8269015602fc128869305920dac1e384c50fb24994409880f07ae3dd42d0865708b22d7c29c8f82898b307440843c78fea39743ff436b84a202ac05f869305923f641e3925910220dac40443c78d2620043fc836b8cae0c0e1bd914c84a3085412883030d320bd43764303817e02ac1288661042a0b9c17d87e10dda185c14283030b3627546dd8d6f0c8a0c5473443039fb23efa128c21504a209a634c8c2084a302fc12891c9101e1fd440982850ca2185c892866916de202422685b123a2201a128c0bf015619841648fd9015243d43fa88131012185c1e184cb07ca13ec3228b62842b02ac10a826904a2063c3698be11cb227544218be5062e313a10ac18f017e0be405584a30f8609a4128809d09520844181880f1022116432b8f3f05460852181c3bb096d09a61348251031e0274055818f0da6333a134c18f017e0be4128809d012609a440787f5040a0a141088aab22f61abc9648ab50c3216c2134c093031e094404e869e84a309440558fd904d23964369882b16262122134c0ab04a23f64056818f017e0be43e183bb096e20443a38e6e84a302ac1288e5708563f648a182fb04d226f42624269812602a40c7809d062e09960fb8a4484a302ac1288fd9031e02fc17c88091dde09941bd8f2f100d0946164828704020c0a05fc2ed05ca02fc175859b13aa1f648dc40bf84d202ac7ec80ad0d260bac04e80a908b60dac6548f75017e09442f5812d0e961d3c1e3873e86d70b940558fd904d20b2473b8811100e2994404426981560f947ec82c905ca0bac04e80a91cee202402583c30126292a12fcc410716313a124cc0117de07ac60b40bf9df2394412f82491d0102ae63980bf0dde39a426080ab04d221342d288050c360dac7f8882286d702fc17380ab0dde2404417837b04d221343748847093646c43f940ab98e602aa134c2e9017d02ae732836b017e02ac3778e691caa09a4904829b14e60b9c04e859b0dda2754351436b817e02ac3778e6909820dac14d92c50743184c7f8436b815602fc13486ef074225bc40b8b1306d50e864b78e551042470c416436b85ce1f92134cc7307421a6437780bf015639a44808f2108b20a6c95592e504d227bc05286e9017e0d541738be1013a27545268b0284d34b941348ee70cf60dac7b543a18dd202ac3778f211caa24041dd8845074220b2377c11f017d1ba605f80ab1ebe0c5451246a381262b922d2c2e5017f31cc05f45838b3627546274215840a171c049917b12ae382495840bf817e08542c18815108e081c16482ed24ca20122c1c6a3042a02ac05f90fb0d323c6c17785b1101e027437680930b06169457a83df23ba3f0c40346a593ee281c1c589668d4702fc10a869905de027437680930d3f08044474215815602fc87d83e31dde28d410a44b78126490205fc0bf059212dc40a884d108e1a7c17587388d3f213404e859b01aa1fca25bc0bf059212dc51a86a5101d12de73b8812817f02ac51a8813096e0f8c1788f17100e16c41e8832d017e365c3fa876f0dd23b9a25bc809078612dc1f284cba386201a178c3e312de1164512855901fa396a05fc49b017d09961e883c3102d094e04980ba81ab024c60d40bf865a111430d8400815702ac8798c7301aa1a6405f80ab023e130417288010c8a269209ccb7d2646314a06ac0bf01560b2430f82e9109102fe055905f01aa19142608c89017d035617280aa817f31cc055811f0982417c05f8645201d02fe178828f013a1bb4049811f20be02fc7af920918f902fe2cd89d515e902ae16480ab146a187c40840ab946a02ac164861f102902ae51a80bf02720b2430f845b1e8e128c254868d05de4134055804b0126094c407858315ea1abc7b0877101aa2bda129ceef23ae085640391c3101104e605f8a3502720b2430f85b10fea186417785b1009602740498af90d5e2bd42c1880f1dde392c403413985da02fe51a82c9017e187c40987f509361a8a06ac3e507be313205fcb871e2e0eec25083fd146a116c132825301be3b1486187050c2645f410f82eb0096027434f8095151e298450a8ac1004a02fc06a86ef0de21c1c37d8215099604e234fc69f10252e1e6bc8a3505922e1a6bcca3505d631cc04e804b1026024c75f858515f22bd48af8e34923b111c48e4d0f878612da667c9d5199d169640785a51011333e2cd91b694cb11345324cb7909202dc47d4b61905a02dc46f4b2d91ee02dc42243c7878e2d8452581a3165932a632b845916f2) (ReplayFast.packedGroup 6 0x7c0c381e122d645a4895421980c6356a0a0c297022702ac104811f0641013e0898209052e0b9c0a0813d009e156c91d90cf225603fc2a3404f828204f493f81131cb2013c10488a90782130414b8209093e0b9c732813d128a24440ff83db088a02ec0448ff9092e077c1588b3a828349fc0898e59009e0824446861f0d0a0b6c3c387890282156c7338f850b4241642fd4141a4fe013c0898e59111a347c30f41138282044c02780710582013c089814104320d2c038813d05da082414b8335129e28a410d80df13ea09b431582b103c2077c2be8f251bc21f4c1a1876923062f5c2d99007069a302a10dcd7904350cd6089813d12f2082414b833507ea115406f89f518e618fc898806301da40748cb893a866b044c09e8209052e0cd410d84d9173d0d2e08982ed23190d0e1c98926866b04ec066821b058339944a4421b8ee6130210cd0670225050663081138226013c93f87be822735d410482e7052e0bec82386d7009e050408984c10c8a086445c82db1cf5086674a8feb1a2222da0a0c209052e308417390471aea0bec36b811388aa40ac1fa8693095a0cd40a0813f0686086410d8479022643ac655806301ca05fc02d82c1087d0d0e22a83f506960d0c2a7821a869740ac2568479022643ac655834b0583196c75781891225086e16086010586062481584ad1d5e1b5410d85310a5e278c0bf421b85860b04815887f0d2a086c65580e52301086625691970ac210f410c434385820d0c300c01d09e208721a1c2c303120b0481584ad09ee3abc10d834b19550cd622a8334809f082414b8cc706860bb409e8ca90ab63d6c86781790c6e189402784c11e3e0a5c104855b02f2253c2fd860107763e9c3ac8c1317ad0d0e6678cc7052e32a437b82970412156c5158f5b22563e14262864d0caa0d0c3ac8841103629cc1cd882686873af43b3882314e60d0c4174ca9999e32a473288409953333c7c98ca8999f35d4663426f84ee031c1374cc7999e39946634ccf9cb2082434986d705f60a5c6678f93107607fc59d8cfb20c2463c14287930ff9085e17d8297042d35d61738d749a3f0b6c68f47bf8f7e187a6bcc0cd027535d614b922c9ab32db44a24d1f9cbe22da663c841198e211a3f8c7f11075345e0558320999f212441e8843198f12447ce4ca99096399442446d785ce0bec34986d6934b162c6e78e8924c1253e00b8009013245e248cc2e71d0a420c35a490786920d341f548938c1e0932446c61f12960b6c45e47bf85b6241a36bc019001a001400a8caa866b1efc36b83348fe30f2441447bfa3e6316a36bcebb20422ecc0c3800701322e1c2898ca8866b115475d8335083203746e19155170d0cd636b8335007a32a236bc099170e145465443198db6387a10bc2e7063501c661082ed051e01c410b88a9041e44d47c98e6508da224a10bc071051e3084176820d115244d461080df18e63e4c73284c9123101c661082ed09261efc454894f042e01c416e8f931f3a223210bc69305f612b414788a901be269422a82ed07ea0c6410b863f0fe201a403180ed00da1b5c8cb8c1504b23aec16090eb1c2d1fc610b8693095a22a417683f50e4e10f407286d50ed2096415e8ebb0aee260a10bc69301be1fc413b8a11064a38044cf806d0dae085c0bf47bf841230844a7869305f622a44bc828f01be115417683f5064231cc4fa813d0f7e44c431f80ed232d253e61088a9092631ac7c98f9d129d32ae815914e8433149436a4217842e0bb4815801f1c2e0b041618219031621aa654c1df03d206242ca4c898c5643da5e9c6a10c26033420c832b243a0e325e8cbd1044a2f4a63ec311156d31ce147813d0412267c7554c5da50e4b8c35a4937926e1302060c0cf0181313617d82ed20d11cbe11c872e842f0bb410b4c219b92130260fc2ed187129ce5eb850f14e5307622a872712fa4142508c0db14211316262886098370a745824be58656404a42cc65110b12ef643084c51f0122962c888a49763037c14a863717f6380413b4b9f819a1d448954b9b825e04a41374b879d2207a25bec01d064a42240704b6f9eba040a5b1d05518452d7e6178c2304f22fba589c5c91a3d2ad65168c17015e29ea559cf5b0ab6083c895851b028e29fc0018aab829a437a539c14109ed29c62d985af173524f6700893c94cf0a4c13b4a5395e22b343318af8949b2ec46ae4a11828609da502c3c3096d27f62e38a708def153437b4739835e1ce24fbc2ed1c451a5e0558d5c87830a744fe43bd87820ef229ec2350a790da61b48e008a1f1a5c28749f585da461218ec0ab0639119e176846693e702ac8b349f185da3c72311c6550c4527b674c8a668fbf19543ef49eb8156307a138c2ed04e109de176827684df0bb4137426d85da09b217cc2ed05f11cc6344873089770bb425d49d585da331a4dec0ab25052696176912892f70f0c62e497787fa2ef2480c1f313d9220625088808ea30bb43a8488f85da2842439c2ed23451016176840485330a644bb435387f60d4a3f2c0331565043634b810c8edf10d44bd473994a621ca383c2ed234d04ee09d8d588e0b02ac6ba44c5853a414a24bce4923290bb6176813a85cb3a64472413b815649fc2628e65015604ec93f84971cca49fc09d80ab05ca23ca378c759016e1e822a8d2870cf2154424446efa0ae))))) (q (q (q (ReplayFast.packedGroup 6 0x187472c80cf05b60fcc4f48d5e8533084405b804b053200021a2c001042202dc0258e59068a18dc2ffc583042202dc0258c2110ae17fc76882108c6f0d1410880b7009630842c1888b0c03160c0008e650ca61874774864c868b00044548001211249fc114c61d0b060844775885681a31a745b340cf9cca217a039c211016e012c72c800184220004039861d019e3bac42d8f2510bd033e0398001042202dc0678601016e187431f864510aa314a067d27f0422000405b804b10ae221c14282fb052e357a039c211016e012c369927f00021a643768857110e084405b804b0c3e222c76685ff094a320c142900b04520a5c6424001842202dc02585830002221c49b8e99016e012c038861c8003160c10880b7009618dc30e8e9918421b4c44581110eea1ddc2ff844707e2194410f865b1f6e221404e8f3714ee024430f86c3132e3f2c43b80cf01a22adc1708469082607b438a807310e20d14000465b816e012c107864d9dba221231bc211016e012c2c186990c9a01c405b804b041e18da326c211016e012c2c18c4d0c9a3994445464d8d3202dc038804a8c6f2db44424583842202dc31f8ea30423084493f87ea842308442c186370fdd160e108863f0c9a116437686991602160a31bc6ed0c6e18fc9058b0284231bb41088e650fe508460fd82ff0c9a3f6434987ed042247243f78f75208a0eac1eb8d208c9b196c32687f3015219dc37681fb05fe1d0439f8309060e0b3c3f082870fde21bc3f68211208919de025811f162d196e3f3839d0fd519363f385ab0c9a0f243f5464d98ea1bb231fc11f009518de2ff91c916a5180602582fb2286113c25084bd1d6e2d622ffc4c1009602dc3f4452183e6148429e45db97ea064c0d68ce68bb302dc17f8b2d059e1ffa2ead2a90baa326c0d08c628bab06640d98ce68ba712948d045d18f4602dc3ad45cf8f0202dc3a145cb825a3f3a2acc1c51f5914fe29f8d1b1a46172c692453f8a7e17542e78d288a7f2c4c68e453d9b46174c2ec8db08a4317442ed8da689fb268c85a8968898b13140d981b114f1131653181b717b5069626281a503663042262cbcf035a2f6a238c1b71a59118e5348a6f034a298a222c23d18a5108e635885e8843068c65e4405857e15ea1cdcbe1189d0726990905d03910d5e5ef8c4f036a29ea1a5c1eb194d0bd608a818718310a2e5d2853d046e08845c1421b8cb2333210bc94f04110836066811716dd04ee252919c811b30843e9404f809e417c046804f24d2130472c82f5052e04ec10690f1129e308410b828b0b42265c10d428b8b2217fc2fd855907d2143c58286db1155086e76888bc842f16443ac8841160a194c2878f37104d04ee0468e59009e0a5c09d86311736013c04682f5052e0c6462e413b811a013c9348e591cfa0c6410b83110982308409d8d5902223edc45b80d31dc104ee41d884103fe2fac1eb813a842f118434682f5052e0c6c815891925ba18b40c481bd1d1219dc56a8be70cfe3c3c23842099de6408a09dcb411d6e3482046c63f24fe013c82f82f50276252410d89970ca63cdc2c892a50b42248c35a8475094a1b7c309808d098104ee104863f24fe013c82f813b07fa129474c92a50c3e194410b865b116d085e328865b051504ee73e820924fe013c82f865109820fc4223842306823b3424c82f50d320a5c0c782ff0276171c1068591215a4504952887b08e6184c200866506ae14e429084fd0a7e17ec39686cd0e26278c170802a8277013c2608ecd20be085c5b68091027629da145cedd23c1086e10d89408277033463983ef02761df4497421796da22da104d27f009e417c41e804f20be1944104863f1082085c363883b0b421644952887b0bf61294309855d09823fc440d427f845a33b210dc21b196a3edc4a4421b9f6e212a10bcf991f6e21020a0c3d502770f5c1e8890a82272d0450f80af14a103066bc8772811b3fc4486404f84120a5c1a5813b1cb2044c06b821b027a08241e08bb1098212641f889370cc2087c027829705fe243c3e687d10f961f3c4a584450222194c7e58345011a1014109827b04fe030414581490e22324c3c986d900c6410a09dc1410226419c14b820921da086c09e804f042e0e6c51484211d4204ea210c2ed129e04f44bc83f508aa037c4fa826d0c560ac40ef8de10ed203b4803911b203a22d42a4893a873719344a3894b12860b9e3288edc8437082414b834b009e20fc10d8113053322a4610421b809e1d9408982ed04120a5c14c811f08b627cc10c821a8533013c0898c61215d044e14b81130c7e013c10482970c6e1bdc14c87cd0fa2252c7db89431f0a3d6c51490591d121314287890f0736249214cc29904120a5c173804f1842124c1fe87df08c618042ad894f2256108422487b1073a29cc482460189263a6c224860088c7157c430806d1b9a19e421e84111edd0a662308209052e013c3b18765109a20fc7db88451f0a156c14c865522560eec5398463105918de31f804f215e18dc45d89470c3e194432dc2851da609ea31bc04f0c7e42bc32684930c6d193674d844b129a3edc4a9463f8412085a31bc4210896112448b839d082624b2300cf9d1229125e272854d0cb24ae21a5c11f1a2d0d0e2a69254866b45dc5dc42c199a219fa027c2970226013a10dc13d01ae481c3b4806d2326) (q (ReplayFast.packedGroup 6 0x2c276801909be02ac5a48097053100762ff804f011a1d840b087db002613b4278801d003201c4732821d0fba0bec875847909a1058604681610f92417c2ff4161811a1d842ff84930da61f7425a8997077616841d8409b8026129419286af099d018626f80610b59004e1dc8173016e13c404684df02c2190427380130ec2026c2b088691b6d026e04d80ad07be35aa0b9c16102e61eb4027809b015602b419484ed064e137c25883e317c61674836820f03c912c60b981610f5a013c27684df0b2e1dfc284417382e612c41dc804f000213d42c084ed09be05842cb804f0a1341b42c144b182e602345c287a88773026c0fec0ad07c631120b9c4df02c213b40fe8595013613c40468641015a0c9425887a5077215fc8e08fc91e8a05cc69544b189be0584276859509e20234320804f0ef636ea1dcc08d0f521e74905879683fb07f4056809b07c613c404684df02c2190419284ed1b3e36bc1c28dbb0b3a013c95f41fd815a026c1f183b10a120c9426f91c11f922ea42f28b8c813705840568329013617ac0fe879d1dea1e5c2588733077112c60b0809b03fa1eb404687a90f3a185427884df0c8213b42ca8e8b0f4907f605b81610eca18040fe85eb0bde112c1d8842d877612c20fec1fd015a16d42d08601016e3d043b341fd8bd602dc30e85a10bb61d740fe842c8bb702dc2ed461d8bd617bc1d883bb096918062f5808d0f7a110c0b084b30fb517fe0468761016e1ea22f7c161091a12443e0401382c20234005801d0032004c3b287610c2a441a2f5c09b0de116b62fa83b089eb058404687bb0fa9026e27a804f09da137c0b085970032002c04d85eb0ef6160e027800109e2023426f81610c8213b400c8af51b761e141768d83033e063467344f58bd6160c27884df09ea17bc2d691428bdf39943b345eb8b06176e0b087648b330c945c64583926e02343e484c10b060bb476687888b07013c0008161126e1f4416e808d0f921de427884df0c82361a0b0c08d0b32176c05b81610f9230843d441618bb616640b08e9d0de105862c1804f001613b400c809702c20c622edc5990b0602343b387611faa1d622ccc583063224cc05645838b32160c3ac801d0026002c00c8dc9220d1666056808d0bb626f430985830016007400c80130ec2441c8ed874c8b071b4c05b879d0b061e9404687a9088e02b42cc85db0de20f4c91245db8946474a2ccc7a5011a1ea419284e709be158477187968b0702dc056832506521ccc7438fc50f2d05860c680ad06520c9c0b044d1831a26521ecc04f0dde00021dcc7af0e9231ac3d64345a1e200020b0cc450db605841dc42f3862e1c3a0b0c5e70bde058214cc59d07ed058602780010016137c0f2899105da051a046ce8705320bcc046829b009e13b426f80ab1a2e39542ce83f702ca059c7b59098811b0bcc046829b0532058416490dd0da60c620b0c299183e0bcc046829b0532002c278801d043a2df4685810324d605845af408d85e60a6c027800105323a1c278801d011a1d943e88937011e1f14536821d0f1e29ac16b822507e50236179804f0002023416e829918720bcc027800105323a1c00584ed0032137c1768147031a1674387408d85e6013c000829909da137c04683450eba165c2c0820518c90236179804f00020b643a28e5901190d163ac80ad08c20c94495874d07b240b2179c4f109ea137c1798345016e1d9426887b30de23e74732875d0bd61d9a268c4d1068a0bcc05b8765059e02b414182991d0e0c9427684df015625bc2ca829d15850d1626882f305323a1c05684ed09be1d243d682db068a02ac4b787a50b2a1db21a2c749093e02b473287af0d2620941a244d185e60a6474383250b061d243c18bfb0f3a13443d680ad064a13b426f896f0f4a165404883d70afe2bac57283df257d160e1798299015a13b426f80b70eca1d142c1896f0eba16547824583803a02dc009800b00320c945fd910709a3372437842f38532395419290890de20bcc05b8dc90f390bce14c8e550de21a646e48c0285330a6408f87b3009e0004743832500163964268908905d213041798b7d1eca1d643c4808f24d90bce02784ed09be0bcc774859889a30a6408f8e8709a202363d9832517f613040468f651cca1f42268c4df009e13b42ce80010016051c1fb83170ddd0a6614c812087ef13b400c818d03cd0a6674380ad065213b4193801909ce137c00980ab014631141dc8dd307c612e42de82991aae195c26880ef01ce42642c190cb0b2a0fdc0b3813d031a07921fbc32907ee079c5458f4c8b07355c764832909da13c41fb801d09be08743248f3f228e2a2c2cc85db0b06073c3a48745051649922edc32521123a1c00584f1003a077c14e813d043a2df42c18229155a1d122c1c0b70f061e7439d879688471184718909883cb2a6c0f280008713176c5fa8cbd034234b21a2c7a51f3a1e8214ccf45009e07dc00042298e92081c3ae41e783ce30b400042118d0e2242067d29b17bd01ce7b6827680970b3c6ae40018b06033c039888b0002180442b4001819e084400080b70096087c11492690bfd033e0008211016e012c14d834505323c5410880b70096000461092690c3a396424980cf08460b6c08883f3019a3dcc30986a1023a0e2493140cf868a0a6478a8211016e012c0008c2124d2) (ReplayFast.packedGroup 6 0x48484544b587de05045e142d185a22bf45e842d196e62dd41118b6a8547144c92e40f980460be40ec81d305a20a8c07c818085470a8c168802305f2076417684b509a2099c16044d185da19147ed8988896b008c17c81d903a60a8c17682d10cfe19144c480c701c200cc0c042a38016134422982d100460be40ec81c703a60bb400886790c46099c33f84351d12370c2b582a30969134601182f903b20bb48aa9161099f370c4c442a389a20a8c26744df8242131461744d198de340c1118cf6899f357c25882231aa607b466144c582422d8a168d15505a112c663181ed19390b4600582ed1b86142c01182f903b2071c0e9801122d20ddc25882c713124094927866f0ce2002c23e848301ba385c072805105a112c61768dc300460be40ec82a3096112d617684bb1c22493a258c2ed131240949278671081e1784253c9d91346088c4e3444598de340c11e8d30885b30bc2228bde87ef26246e189e487b30c5c027811b00010c4e2988d088617002c8cd859709de15ac7bc41f983f2066478141f9991a067c547415b82b6323454781b71935056e0fc815b1b0507e60d981b115e901c62628e44804701c418581f9052e013c000831f0542008a038c07107b20bb404f8313009e059c0b281f91e2a02ac0008ccb012605041f78a7487b307e4027800100460c2a1dcc3b907b2089439c8b9287b3295454b43b9942e065c0d1822515510e6e506839b044a0ee21d8c3b107b234dc1198d6c87b30ec411f82251a9d0e6e6798abd032a3302185c39b03f307e40388be105da013c18a830b139235bc1ec8bc71fc61cac6dd84dd044e370c6a843d985da013c000823f044a36ec6a889db054e0dac57a430b809e0c5c18a830b03f20f6404e8ae087b3013c00081a3035e37fc65e43b9942e2e521d8cbc51756089c5da41f9809e0bb4000809717c207e402782ed05d240cc4e44357881e129a038c04f013a2f8403842f3809e00041798990865326644cd848a864f0c5453e43258626262218cc97f12022a544f38acb04622a0a14cc3d707860f54490410f815639e200eccc91ade068c566401b8066488a008c299003a043c00d87ab0f0200443a38129025e0b6c1f980cd0ac50a66087801d06320a743d3412b853a04aa0f0c5910001006e087801d06321e9c3c080110252006c004812f0e8e07843cd80e10886034c19283f305321cf20f0c01d021e1d1c00883190f4e1e04094812f0c5e0782192c129025e3a3c5b98b6b0f3608c42ba4319821e00740088e9d0e8d078620b80cd07e60b24746411b98022f7c0cd8a7a821f046c08780b703c10a66164861309f1046e087829902364962186cbdf184608c46294299816e1d6c456810e83fb02dc3af411b825a04a4004801705920b2c4528000802307f400880b7003a173c08d81e18ec60b3c92c411b8022046c008801d0b9e0a0c184411b894602ac0f9820103c20002008c01d0f3e02ac3a380110f860a645b687a2802300743a381110f0204a400b812f00221eac16d849f0236028c066856685333bbc1f1879523861e62145c5f503cd08a604c81e684432d7452c421785162c6a0fec01d0ead078600584f309d2138410b4173825a04a48bc8fe5000105860f08b4f0001043e2e7801d803a043c027907d0252013c000812d0d3d04ae2ad8178821f0c4c18b812b025e2d7a00ed02b021e04b4094812f02e60c340b0801d031b08d41108c7a82e7013c000812d02522ff20b0c04f000204b4094812f191a34fc5fe8223061a3572087c10f002e00440518161021e025c027800109de04b409484e10f1a165c2c08b1c82c3025c277812d025613a409786d30f2216f42d38b24821f013c0008017025e00440fb80a3021e0a5c1078b35166d043e096812902562c8459181991631025e04d88b7012e227402780010ffe417c08f88c10b363202056c4d92069026e04d88c1012e227436988c31faa22fc9348dc91161026e04d80971139026e04d8e651185026e72c8f93117d025e05b87fe811b002c0968fb480c3340c66481971add00760278001190a35740cc8cc88027002c35a826709461164293400b8026002c04b905f0eb21b4c3b38fd50039004e00e8e9d0026025c74c80970016417c02780010f12006616b861e8017018400580b70652025c00980ad09561a1c500810f094a007404683251d32133c309878b0ca2006486091270de1002e00587490452471c00e406180160c6200cc013064a048486180cd1dc1002e0b9806105da025c04d800b00320264056801323ae137c0b08001028e0ba4090870e82e7018404b8013015a12ac19482ad10cd018600c84ed00c206340b0c013012e129495240618016006404b809900c2164410581e480c3002c00c8099000205840308aa282c3002c00c80970132004c4f681e6812f025c0b081730f5905860b080970016006404c812114f607f4048874883fb388400e416183fa05820b9c0b70ec9058604b801d002602345fc86f102c202dc2dd4161812e002c00c809909be13b42ca87ad0f4a3d2c3a44097812e013c00084ed09be167483681610fa21d642c2809515e90586009832501562d241fb4097803a112c04b8e9b0ec9025e02784ed09be41b42ce8491003a112c216859880e3013c00083d9062e0d5a00ec08d00e200743e440718bfe013c0b08013064a))) (q (q (ReplayFast.packedGroup 6 0x48dc2ad8c7508820eec309867d0ff21d8c244420385da02dc20e880505920c1c10182ef10061a14613441d85da02dc171880105923974933809685c70b2487a4025804a04ca170c2e3016e0b82185c51102ce1b7c0f2410d821a1c4a159c2b302ca3432172c967035626e2143c53f0a42175c29e422d837e2efa0a4cac114c208cc57c4119892249f204dc09b24fe006204dc09b0292227440781191dd623da08cc09b0292227440781190d1a194c11681111faa23d414388e508861cf43978ed6850f1294747862f019a1adc16483f2845b026c0a4889d101e046411688f50c3e0a14088900b04563b82116c5d105c9052604d880f045a23d474e809b029208b447a81191d323c9447b422d81361744116828705cb02541068148850f3724172422d8232026c47b86851cc6046204dc22d06160a1c141809a850f0c2c05b841d050e210a20ec22d016e22a46e48832861702dc351422d816e046404a8149045a3994422422d816e17441068843050e193c74c900b012e0c1411686690cce10742268539103a1b048e28828831f063c6f542f5831e0c2a000c2f50001174e2e980008017002c00045cb8b9600023b2c18f14151d8e51480008ce319c40004761970e0002326c64d0001013e02780008ebf24f400046c9831e1b223aec18f15651d6e0c788ec8eb3063c5984757831e27423a8c18f24a11d360c78c828e93063c4f64745831e3ab2287c50f000109560c782548b831704000474393ea00021dfc3bf00010bde17b80008c47188c0004031806200023a0c18f1c051cfe0c78a808e73063c5c54733831e2eb2398c18f17c51cb60c788508e57063c4ef471d831e276a389c18f13051c460c78a7e8e1f063c4fd46f78ea200022edc5db00011bc60c792fe880f063c20346ef831e27da233c18f08cd1bb60c78f148dbf063c78346dba546000236cc18f1ecd1b5e0c78fe08dab27ac00046cda33e0002361d01100011a9e0c791508d17063c8c44677831e3cea2cec18f1bf5166e0c7905a8b2f063c7954593831e3f8a2c7c18f1c71162e0c78e3c8b13063c70344f589ea00022a5c58b000112de0c78dc483b3076400041db83b600020e7c1cf000104fe09f8000828f063c0a341d383a600020e5c1cb000107760ee800083af075c00042ef85de00020e0c1c1000107160e28000839b073400041d183a200020eac1d50001071e0e380008387070c00041bf837e00020dec1bd000106260c48000837306e4000413d827a000224ac5890001082e105800088cb063c2cd4419831e16720f4c1e90001078e0f180008743164c00042f98b1e00020efc1df000108060c785968333063c17c4187830e00020a4c019012a04641d08b2d029208040cc80d70d1a203c0488499094617444cb8e630b4229dc23480cd08322fdc6eb912309a248ba20ccfab18ce0e3a198c53917c9080600c809507422cb40a4880f09460664055868d040223d487d86b70d72184c2be833084033b3404b4149833204642e88201012e0524481828f85123aa2100c5d1015608044818295051d08060cc8119092a111c143900b0612084c100893100010e8600c8e6502310cc61c98ff123ce236a147c6310025052625180b70156052440e868d07421ada0a4d0fb0776128c05b83df105212dc000828320164a048e2821302920d04951873109ea401432c854b1d850836250844f01563a3c317908916fe083408786b500821a2c6fe8677066108261048000841b02ac83c863921dd06ce61e8c5b0001066641980b711c9046647c80b7108d02761c9861f035a3b2a00cc0950032417c422804f0002166c04e80d48033013c00080950032025c0cc808f051e417c08f89510222398c232811d023207dc1064199812a013c00082dd011e013c055891e812b20ec04a89431686013c2368000812b2d0c02780011076127404a8111023a0b5c04b811903320a3c04e81f718fa08320ccc199019a2d0c0278001107602540889028833310645a1804f000220ec04a86c300460a5c4f881991eda2b6c3be901302ce1a9a0cccacf17022a1c13b81b3033218ec56f90d115391b0e5a186bd809e0272353c1f7155d10665a1804f0002025c00c883a87ff013c000841907fd1a8e3ec83088d43098413184188d1f29a40d68a7887ff13040d4c1a90d1e06ac0d68ae515e60ffc52e468f8d4606dc7c341a99a0a1f5c0d78bbb1aee0ffc6c041a5834a30d45ea81a9180d04ee2bb84f28017002c09d4209801608222e5c00b0b9519de00589a48ce3002c539465b80163072326c00b195519060058c1a8c7f002c538455180161542282c00b0a0918de0058f788c67002c319462380164162018c00b0061187600592208c03002c58245ff801625d22f7c00b133917ae005876e8bc3002c7a745db80162f5a2e7c00b1de1122600584888b7b002c38e4541801615022ddc00b1d9d11ae005846a8b5b002c35e45a580163a9a2ccc00b235d0e5e00583968b2b002c35345918016385a2c2c00b203d160e005886a8b03002c3f1456780163bca2b0c00b1ce9149e0058e4e8a13002c75744f780161a3a1bbc00b06ed13d60058dce89e7002c27b401f8016007a278cc3f247206742d244ed9af606dc57444e7809e41dc00042cb85b20b2c40944d1801610dc21980531c2e37b400f40f98156008c07c82f903b2) (ReplayFast.packedGroup 6 0x3e142f585fa810f03241768011010e18042d785fa810f0bb402792570c160bf41164075824603e4074812b00ea118414e8219041603241768011010d04ae1058461053a08640eb812b03022ea4803807b233103a610580f9019202ac07481d707823eca074c12308c20a7410c820b01f20324176801100ea021e0c081e300d2061c00f4075827e0a741768bb30246118410c82ed0022007c027817901d2061c2c89267041603e4064876305fa021c163807506ee078c32c80a9069a16cc29b92fd08f60bf417687e5144d03a6008858d13de3e22043c20b0ec6118410c82ed0022046493b8591030e0b1c23d8485010e075c09582d1030203a480e417981f2048c06481790396146c09f8461043201240e38b0d255e026a0e3c46105da0044177859121320b0420785ea82f3048c0af811881f3156c2af812301f1057e5b18c2e81f302ac02780f8829712b42b98f748247013c26540eb8a360b02064c0ab009e0484091815f05da2ecc064801101d6078481386610c1a176c15184530976052c2e381d903ba29ec6248bdf1326148c29a8bee82bf057c0a5812303b2074c12682ed1b86139489580f308fa053402a8b1682bf0a7c091414b82460a7c0a5815f03a6071c6028d1282970764075812305da00440a585db009e074c0e385e502321834319844482971524075413781fa1222091c0eb046207740ec81230bce124c0a581371bca0d620a5c14b092607740ec80eb092a0be4091817908120e1c0e384b0870f0bb400881190bca179c298861d0b8a2a3c7f7815d070e32447ef90311df51026091849301d607640ee8de50462179c1acca8f19220e1c64a423182f2048c0e381d9096105e609181d903a631ba0a5c123038e07640e98c5518c607ac63741238296124c07981230ecd052e0ec8123026f262408c412385da03ac2498de5029613fc09181e1038e07740e9813704621bd420490250c0a05e465e8d191a5e15a41918fb082f30bb407581e103a63794204864507fa179c0bc802f1a3105e668c83591a4104de0758137092637940e381dd02f236742f38ae70166365a0bcc1ed19a904de0bc82ed01d6052c27f812303c2071c08c8323026e1bfc38c84c70a3e3834854866106b6409430286e50ad228bc661822302ba3322263c1370dfa1c840bc82ed01d6124c6f2814b03c2077408c84c70cc219141fe802f065e1482263c1370dfe1c640bc80eb092637940a585c703ba0464263835b0a430d6429085e70d46057451d45218232354c51f822302ba35c2204c0eb05da10247c2417983b2052c29c81d302f2124c0ec814b0a72074c23ec0f702f508c609b90911561052e29086e10296046423e82311b6d11f629086e11a99052e29086e1092603ac0e381dd03a604646f2814b0c46088c6788cbf08fa179c0f68d4a8c4733f46b08ac7198a0e1c6b285e70ed511f66a38abb070e350a204c1e10022188c39e414b8976148424980eb03c2071c1768011009e11f4394805b00b2052c2ed8609087e19d420486448e53013c0e3852108fa12ec394842b087a4072394c52101d60784176814d1f0a21b223ec4ad08f611f461b46e183b20464370815f13111b8607585f10926077408c8de502be1a8e3b686e11a91148629087290d451db63b6822315820e1c6a2476d9ac60e1c566472981d6013c2f281c70c6702ac31946a381d617940e381d3197a32840f88d2e8a4314840e98d268a431a8c24981dd023214846518a91046232c46f2838719591486351849301d60be40e381190e520e1c0f58cbf04621482394c1dd15e11a8e35180eb0be232bc07585e50be2071c6d681f119b51a8e07581d30afa1a8c8898d1a8d4732cc07581c703d607bc66b85e719bd12ce2b18118816b493405a87288927076402780ab02420b8a126c4b30231091e6318b97048e33aa07cc24d07de310a075c0eb038e07640e9811901f21a8c3b68493172e07b40f58bc917223dfc57f476d8232074c0ec80eb0d46071c63181ed03d6327462a8f7f163d124e08c81d303b203ac35181c7045e330c0f681eb1aa632947bf8b4681f303e417684930d5e144c14e8e048927013c055812101d60764249424d815628d45db40fb97ba43345bd40eb81f203ec07980eb038e074c12684bb162e30044c98c1704e607ac5f7424d81f203cc177824d0ecf07641f9424da2aa093207cc11905de03e239ec60920491cbe0f88c54874f12ac1d346e1844635a2319c1210c651a8e49f8ba28cd3109c21b81048c671b84628453f98a230040f88bee8a7b03cc186452199a6429467043f3861a0462110c22118f60fcc6aa44b39b26323c1238bc089270464244cc2517bd110669a8c7f0462359a20ec5f105810fce1238bae87bb0f541eb809487a744cc182c3dd07962362171c0cf02310b2606c801e840702dc40f411981560bb408c82c90c3e1ff208cc2ed04060464182889f1d3a0b8a182c2ed0232080c1e988a305c60c1417181110592481417743d39e7e0464176820305c6372444c846100220b2414f83f307a618cc2dd43d382320b8c17687b70406228422982c9012e0f4c2bf8bd2860b31ac45042e385c6046617482ed060a046440143058222124c02782c923f10b8e10182ed0fe9080e17682e3016e200400882c9083a20141828307050207cc101809703ea0bbc40184b324c6)) (q (ReplayFast.packedGroup 6 0x2342035c821016e234a032c1e50d163f92026c0ab17e500e640382db11a500b61348fd9007224cc039804d00d63f641348039126600b440a8e65102500b601c8933093a116c25082d51fb209a40268661005a0f8c055809100ca23fc209824d14962b4c89182db082a037c4514065812204443278f251dc2033479c86c7218611a42d0832b072a0e3c2be83d10bf6234c0f98dde809b01cc01c826907c601344088dd90b6101360168039009a01cc032826907c63f6478b88cb05fa0244059406584d20f8c7ec912105e203b4078806511ce38a456291451baa18249224073882601cc01c802d04d20f8c7ec812d023a205447e88d51e521cec23a88a3210e2d6c7738f430ac104761fe8073038e126c01c802d04d20f8c7ec811d100e0f4419682fd16aa36248918338823b1a1413483e3025a0444048846f08da3b8408e837901a6421c0ee88d1112a06242b08ee683bb0f4419683911fe1071e01c893304d20f8c7ec88fb10260bc404888d305fa02ce1e88b55205e2b72039c3fd009a116c01c8933005a09a422380b31026127408880911d9a228477080cd038e1004309807311a60f4489c874280e7116c8908e8301fa01ca0e3c32b1d06229a059c45b007200b41348fd90936185422386610802482c1958e83046101361f1859f007224cc1348fd901660134035c8eb1e4a23a2026c0b307c6116c25f8475007224cc016826900d6204c0488ecd0f72228402688d280d702cc1f1845b097e11d44b7803904d23f640e3404d81ae44840358f33009a02320e3c615088e071c7928814838f024476f87b9019a08c48828ac51e6502ce1f1845b097e11d42cf896f007224cc0168269196e239c4088111012248443dc88d1030e44848c78f3280af2c3c52080b3160d014e36c859d251100e601683e30156013c36c93031e2e1cc4214834f068e3d1c56283b50aee16740028339007217a45c64039a606180c20c851720ed00b61f1802d009e1b643988429023e2c02016c3e3007217b40ee82a300fe11d4016403992660f8c7ec80ab00a6015c01c807f22461d8450182c680730f8c168893300a6015c05581c70ec200140f4900700720efc13483e31fb204b4214843b08720d341ac8577097a11dc2a9855b042508c611888d0849b1b8c1e882319e4a2352109c109050213cc4be86450c22084c80588fd146e20520e3c3e31fb2280c0ee405784620932029c3e3013e014c36c816d0e620d3c56280b480a7071c03f80a300a6015a0e3c09f07c605b405ac0b5038e286202bc933025a01fc051918f00ae1a042a4855b02d604f4338845b07f2028c02b918f0a2212a471680a112e22a64084426987c60a8c1b5835304d20f8c03f80a300ae3d0c0dd9123060e02ac23a92890bda1d841b4838286d70d4c134807f2246463c183912106d6128419c838387c62e321b5c26900fe463c1a983e30146015c7a181bb22460c1c05584a9025a0dac3b085fd0b660eb433883f9056a07ec518436b87c609a403f80a300ae3d0c0dd820a86a709a403f83e30146015c7a181bb23ea463c0de81c306a60b1e163802c86a73f64501817a860f40bc134c35307c61b641da859d000a162c6e982690bd23c5c19c8b8c84d30d4c13480b7060e1b646e9882107c60daa183c26906a60f8c36c83b5060e168436243079fb202dc42681f583ea0b4c183435387c63f641a9834704160e0c05b836b10450e0e1f1838303ba168496843838706082c1a98347016e0f8c40f836b83f60daa1c1c35308723e121b5c3d116790d661f181dc86a70f8c168c3b3058f11d4151c45b097909a61f18f4703ba10a43998754834f09a423181ab034d09a62318c0703622f3a126c0ab26062a12118c5710a161062116c62b0e4507761db83b508523eba0aac591058904360bc81990046074c2c9810d05021bc401a855b02aa05fa0e3c1c7139a28ea0aac28102aa108a0bcc179021a0a04176871d0232164c35781dd0b121b641cd41dd8d621aac3578179021a0bb438e85930b120a0408c839b03ba0ab424589c3044a261a0eec9c1044a26120e9c179021a0bb438e86f10b26074c12c916308ce0a04002811903760e6a0e9c10d023202ac30981dd05d20a0c47788110e9215d4473417982f2074a0eec10d050a04620e9c57d021a0bb438e81190b26146c2c483b882f30a9c08682ed0e3a164c08c8179035e04ea0bcc2810b36046209dcac1044a2982086c1d3033205e4176871d02761aac358810d1a5a0bb438e817902761aac358810d156e068c65e82ed0e3a04ec0bc86ab0d6204344dd89b90db2122a086c1dd054e07741508d8f045a04340d7895a845b06bc4ae41dd83b206bc1b541d9954e065c57a41d383a60c54176871d02f229ec62781af182d074e176871d02f209a20e3c9cd141d05e60e386f1006a000c0bc41c78d5e11920bcc6af08ce1bbc3648aaa827711e409d86af031e101a09dc13b055a0bb438e8a0d062a260209dc2ed0e3a0ab40558121130104ae292813a81f30e8c1c140e9855a043206cc6b3094a1cfa052c2811311021e6198a7503622f6203ac2ed024601d414e81791766096c96a40758246046414e807501c639ac063815f00ea0a7409180e31cd603640628543002a499c2308219041603e406482ed0a36021c05280e924ae125c304896d06a503a617680110d62) (ReplayFast.packedGroup 6 0x60e57d83a3151503b6092821104c208a405583f9079e086c2868183025649dc13c80ed0279086e22c86571f0508460558dca824b077c092845924ce0a6425e83eb0ada1a1c055827104520984310865720f608247298907041a456c1b98de91eee03f410d41df88b2195c83d82610452499c2b686210bc1049622c829924ce0494055827104220a6c0ef42f595163cfa14dc4ad0ada315c78542118d260a6410884590cae19fc9338f751ca633fa14cd26708ee1b447ba421188b2499c0558299042215b214cc459097a0984138822924ce15b40b486731eee188427a8f6d07d614bc1b94125879e11641308229024a0a7410d427188b2195c83d926705ea2b447bb4261a1fa2de411480ab04e205ac2a685550c6e098413cc5770ad60582130c22916f215542de90fd02d609c44de926708b202ac2ca8e810562098213ac3ad16da025a138d0fd02e22de2130c56d02c108a6008883724ce1164055812d0252002400b856d045107e62bb85fa831f0a6c1c8804f11521d72033c063003d01760b280670076058c8008ff704ae0172033c18f00ce0fd437986a4826b04d44af838512c9063e0c7816302ca40020c7c431039e1a2c12b814f02ce164c3858483090210bc23982c504ea14dc2f486b71c1d01760e6803b0252120c24083fb085e10cc4ea82c5029e01e400f81650b2e0172033c131053204f414c827104ae09ac130842f084a019c447827880cf10c4212829904e207e4217836d06e60bb4981818f136200fc1fd814500ce054c0468955080e10ec13a4407880e13344d94407835606dc4db41f985320bb4981818f136210bc212816d06de101c0fc443b8e8a14da1c2c38512c1101e2f88c4680530bb401442b582d219fa14cc06d1fa210cc2a28425085e05ac1b9427982ca0dca138c42f084a01b41b9816b200107e650389e1035a26e20c7c18f12b2064c4ab418f833e06544d9413b82ce19fa07ac04f012610ec35e80f5062a2b340fc804f04e203d41768147000e0ba40c7870b02321af410e813a81eb013c07a843b0d7a09e41888aa284f31af457041f981ea10ec35e804f03f21af407a869f009d09c628b80f50d7a013c34f804f0a2e03d421d86bd03f30c5c0fc40f581ea047c21d40f58ae210ec35e804f01ea0c54174880b062e106428b844481eb101c14c8571009e145c20c843b20c60c1c0029271052e1af404982b1060e0214006896912ce2b3456082b50d5a09c407380f5203a09e454944078532083c35e84e685331af462384e7009e1194369872d0d7a425420380931c7634ec14c8aec88a7321464f8663192d111683b8119054e262221dc04f0d7a10a60498a7a883f2bbc3318af285330eec14c8dd5028110560b283708813102455081b719b910260d0819f15dd101e232856f1a02144c64543ff8156128c56443c5823e02ac66c43b7949a0edc0db819f22750f060c7914a85170a2c15c43bf8ae2145c20c43b9815607a60f48f16876f2a9c1dac1a115e907e60fc8aa6875b09a43fa439b8166187a1c7c269114211b43fa43078ae20c1a15dd24b095215c415d87410e260054251818f043906a60d4820f071d0e462308546835304640d4838f009e0bfe17f8bfc83530e3c14b838f041e0e3c027839b0dda04640fb83ad076a1b5c0a384d909b6154c0dd800d00f205340bf81a901e20e420d4c04f035232ec1ff43b5871e013c1cd83ad023207dc01d8394875b1d04002927087370e3c0279303071e013c08c9076872b34342388ab68723013c1078c0714d206dc608438f84d208c493f889a84630e3c13481190722225c7ec83e3005a08c4794439184d20e543fa438f84d21fd41348391112e0e3c44d839594ee4214066805f25da0cac8618899118e31b21c8c269071e226c7ec88a3113e24cc79288a0871f09a48f8889e8713127408883930c3e1a6c4ff42ff87123f74551420389c6080a16ac0790375080e2758202856f0784105885284d309a434980b705fe0e3c04b82d51fb20e443fc80a923920dec5ac8801056e3d2216ac38f012e02dc16a880304d20bfc3fe8121073a38843fc891b10010e467ec83c30ff10e3e05b81fb04d2472475488010502195c3498f75213221842d0853913161fda16ac0b703f609a400891c91d522004140865708c2426416a838f0a72157c04b87f9078a1fda134c269012e02dc7db880484d302dc40283910ffa09a44998755140a1fe2134c0b7049a1fdc1e8811923861fe401683e31e2e35f43fd897704d10e4605b8805016e004408c8dc9083e1fec40186eb1faa20021c7cf771db6086c2db852685e7123c7ce414b8d22052a129c20b0ec50816102825285af0bcc0f342cb85ae0b2a1c3c1690e210e0e37780c886d700442c2412b825a04aa1acc4950a1d0846252821080030bbc0004353852228421a7c99103c50c1e0dd804e85e32e6c008412f825e183427942d58d0e391c3e385bb1eea195c76c425387ae094a168c52d0e110b1e2d4809a84d324bc6cb808923ba09a215ccaa303bd09a67b681e6849b39941f28eef016e104c687882c84630bf4810421388b202ac08786b51d8e1a242e742038b9e159c35c41e98bea056a0eeca8503d1071e6f782b883130ddc72184f2823b232405b881681db26c40768193034226da076c9b3032e2772059c0b705ba0b5c45040738406)))) (q (q (q (ReplayFast.packedGroup 6 0x3140198298818b029414e811905da4a1c33c865502ce133a019c2ed015618bc54c812b018a0aa4070803f006640dc09a8f85004605041f7814a828304ac31782ed018a2a64070803f006604d47c29037015605020a5c29d03a104d610b829d0cde42f2095c0a50d620a7431786ab035a0bb431686af042e004429381190156379481b817902ce156c09a83e7077a062409583291c8e052c14f89bf0446273a09ac4ab06fa122c1f78134831340dc05280ab07ce0ef40958b0b03721012095c2ed0af204ac03a4179a06e0294358829d0c5e118435581ad0c5a1abc10b82ed0022149c055867f086210d42f5848b0af20df40bc83e7077a0bbc095c751025505e605585f8814b085c14e8179031202940ec866f030200fc510821883b30bb414e86790abe004410b81890aaa159c3b889ef1f0202940558dbf07de05044eb40a5831205e432a82ed1b86085c14e811900da01a410c8f810cf205b405281d88433195c21a843105da0044055866f0c5e1ac429386af01c203142b985fb07de09820c4c1790caa0bb46e184350862085c14e8011059603c403480630b220b44337912b24ae146c207818904310b4614e81190cf205b44c442cb82f20a740558f6b05963e040ce804f02410b2e14e81790cde06042c980748533066403a4179853a05e4230867b1f0a067403a417988c20a7433d82ed10c23dc48448f85015605e4034829907de03840118141018e07420bcc2ed10c2118414e867b1ee2422454c82ef02f21da2164c6270c7213ca162c0b5164e067c59c41ab858a0b240d5819f17e10b269858c06858b4c2453442b5813e06be0d78c35182206ac53c41af835e06dc34741af980e06bc537425784ae485a10cc0dd08aa086214dc3d3060a0252143d09d02f50a160698752850706ec3a489ee810b04546e3848b010a13c211cc3f5246900be055804f023200bc090842c805f0a0c176850d1c6e49dc7d186451c0a103c11c802e81bb037416442398232129c14180c9009e02ac1058239098a03246df9110805f0bb42868e05050619141fe8e371d720d5401781190156013c262402f990a00bc6b142838232279428680c905da12cc70286b10db509fe4498f8c8473371c11c81e284670a0c1428810836b0ec40da81af04662a320dac1b514ad09d641a80b711cd076608c80ab07de050422041d1823202ac09089a6835b0bb439f81d0812f06a404b4127939606b40ec812715ee19dc52841ad835e06ac6c181f3021a36ec08c819519ce0a9c6a882271ade05a40578a3c824f272c0f981d915ea17342b281ad15b20bb408c810d0dda2be45738501064609d40a38511054e2bc4560851f024e089c3038acd0dba135c0b486190e360cbc50a4275823200fc153814884db02543f880b70792236a0efc3c303bd098e05982cb075908ce119823f044a33d2119cba1044e2e620dac1b5157e089456541b5847e08cc55c419d80460662095c70d033a06d4095419d95122bac0ce8a9e84c30a1c04d4251803e08e60418df084532f7c6208a2d0d963122074c68d05420a9c074421788c20a741a1401389461164055834300261884104420d841a08e41138cee841b09fc67c41a38352025c0d1889707960eb40efc49d012229dc0668882834700440d480970346083444f83d703be430c20b832b0c26085c8e8835d1129085e0d485390d8209420efcea10759068e45083ad089e12840d4809709520f5c048857f03460f7c1a38c3103be2bac04c929f1c7d077e1fa91fb1c16423445741a3914206a404b857f034609444408c4b1b65068e0d480970076397c45141a1a56e237a07cc1a9176603e20c9c4090326060c0d081b7033e33920d0c41f03422a920c9c6630e4a0b7465b418d8a121b3a0c1ccb705ba204209dc12100e104be64e8ce903362bda095cc5f03462a22076c29701d9049603c8f6881db0bec18e40b5948a291c0c98a428077396414e84590cae00ec93380ed045202d43498f750b6e09842dc856103be02ac16f867f0b0204bc2af87df1ef6049413a80f913de36fc5c641258cae1164114803b24ce1a4c7ba80b505be16043ef867f0abe09842db85b90ac2077c1089277025e03b430980ab074e0eac092812b04d222547f88898825702ac584818d13510496073827501f3085c5d240ed82c604ea05ac65724ce00ec22c86931eea02b42df81f301560a74430867f0686059c0958cff03ce02246fb80ba80770984114926708b202ac0928211007611dc23c84a11c8e3dd405a86250c6a160407681dd02c201e41588dbf052a09b2076c65710f2098c33f8afb058902d622c865701da0a6401d84a1024a084423b8f7505a211cc93380ab095a03e40f28695030602d214cc16d056902d605a84b91f9909c65b68b2c83070ebc03f8e2c81f300ec250812504220984076887908ee11e4055809f058903b60928211007611dc7ba84a108b20b4413080ab03ba058403c90071bc205340bd867302ed00ee0928459015612f4076803b03ba058403c92af01f20bd201dd2af08b2195c01d867f01da12f46f4818301de0e9a10dc4ad0435060e22c8657007619fc1308263024a02ac933821101da060c0f2851b095a16fc324821b8d260b320c1cdef05e900ee130851b01da116425e81250452499c05584ad0b7a153431b84f70306079401d8dc70131) (ReplayFast.packedGroup 6 0x137a030c119004601d42b1806100ea0a7c6af40618232008c03a856300c20a7c6474061823208ec01180750ac60a7c5e04023804601d401782ed03ae05947ee80610046075c1768fdd02ca1c74042816d005e046411f80cb018e030c0cb8ce2818f0bb40118fdd02ca075c38e803500ea04645d180c70b35032e08c802303ae0bb47ee81650e3a021411f8227006a2f1c6a880c783320aac06c40c38232008c0eb82ed1fba059438e8085047e089c36f84db09b200d40178011032e175c5cb8cc303320aac12b927b0b4a026a011c023005e2a9c0618165156e07ac0a98a928187008c03a8acd02322a3c11d8a6101e229ea01ac02f0d7a00d407a82d6806b1af40278165006a030a042c02f19d636ec0cb8d3080eb03f4017816f02ba0922011c02f0112008c064807503c605bc03a8119010a04ac2b14085804602ac04280f1005e0224064807503c60464105806d096902160428023019201d417680cb018e386412f40cba116046204fc11904b6422a042c0750232021407b8136810b01d408c89e501e210b2011c075011200bc34f83d900ea00bc04484f10706022403a802f0d3e056427880230bd204bc042819b0e5d008e03a802f011213c434f811902de008c1c1808513ca066c0788bde810b00bc631811919d6091c11e80f7199101d60448165005e04640b48085013e30040788b97047e08946758cc301e200cc07f806d1bf201d412c409f82ca022401a80c3013e048c60b40c385da1a9c03c409f83d606540a9812317dd02160178d031992065406481e302a60d2a03cc02f024e34b42108ab680eb12946f1402f80f20bbc017405b8bf6021404d402f81d20bb403c804f006601d4322886d013e197c017805b018605d415682a701960fd40c380c9038a06e400880f31c3203747e6926f141225a41c589f881d30a8403c82a7037e350408c405b85da01e4027803300ea191422a886d013e197c01783f5054e06fc0e281b9023205740a680e500aa016c7e6843f01e6263a061c079005e06fc0dc847d182a030a017c2ed00f2013c03a803310da06fc0dc802f2255027e1768079009e01d415081bf03723d342e18ee5013e1352061c079054e06fc171409f80f20a84027807505da00cc3228f4d037e07141fa843d1dca11540dc80ed02320a9c6a0408581d636d46d985cd1a4d01e603c80fb0dde01d203cc0e902320a9c03c8075013e0c9203cc2af055a0bb436c80790de2146c00281bb09d600cc32186470d6232e43b240798db20abc15680e905da042c35880331972021403c825d201a406c7b44085821600cc35886d9055e0ab415382ed09fa280480681bb13de04644c780c30109042e0cc80fb8046083c074c10b01f61bbc085810d01d21ba2085c0fb00e903a607d807501d20bb4019900d0ab103a61fa810b0d62049480d842701d1042e0cc80fb81ea00cc07d81d30dd203ec17682e922c6156207dc09f054e046407d8327063103ee04f82a7023203ec03c858e81f72d1418a80fa813f01d414b8075009e0ba415382a10232042c18f819d013e06d439585fb061e24e2085c07501f3083c011407585da01d40df80f9096e0a0c0cc40f980ea06fc0498075054e046404f814880eb0a9c08c8075044103b625680f301ee11f41398fcc81d736e469685c90bae34ba061c119138a2684117898c80df088c11d847e80cb0ffc0328571009a01bc3168c8a80df1a340874065809a006471580ab05fd0136055804d0022084c31684a304061902026d30301d6019405581e9009a01940558f81053a297c07c80c3002a06ec0f3404d809a03ac03283b8809b156c032829d00de0e44026814d20e103ae03280ab260641da032c45904aa0a74032407183f20792032c55b0582146c7ad404d9cc2013407580ab00ca01c40d4824b01d901c672a801901561d5c9278735071d0196026807108b2006405589ef0b1e01943da8e2a809b03ac038804c81d701c472a845901560954085830b01d619e2085c2551caa006405585170d1603b43ab925707362ddc1d640ed9caa116420e8f2080e33954076810b00e202ac15a410b80e202ac0d28e5501db15c4061c267083100fe289803e80e3006472a8459015638ac6f48f211eb617dc2508a5f058206ec28d801513de03e200cc11f0032013c00880710ea2051c00280070bdd01c607a80ab023e013c35e8070807f15c41004019823e050400c8297007e02ac4d583210186059422d810a803303b425783c50032052c05581410a36145c288804f0dda095426c84c126060a5c35a815f02f2035446241798126294a0afc6b502be18641db8e3b1b79057e04987d724da0b64424414b8282146c26e84db002217fa0a0c0f509b6013c055814105aa17520a0c04f0156056a09ac5f51e2d031622784a301561a1c87c80110eca4c0c2a08e2b05710296093839480eb14f44c440499b36175c6cc403388c2046414e8033009219e4764810902da2792024c0a50092031403a82ed03320e1c35780e1a6061ba2062c04900660a7408c82ed1ede038c03a8bb3021a158a024c033009202942654049853a4b0402440a5804600cc14e811905da3e247c2855b0caa029402782e9062e04340c7924f0e720d3c4e981910e1e089410e8c58814b00cc2658f8880670294062803301c2083c0cc820a825703c40af40e18046)) (q (ReplayFast.packedGroup 6 0x384468803b11aa02cc4698e5f0d0a4844467846f06f227fc770807f01a60d641f18895210e0a542b085508167006405780e111a200ec46a8653016503860708019019e23541f888d301d234e207ac0191a6503a600c8807015e3f641c4807e81c3006406788d5100e02bc3ca8ecd112a16b45b688ce819f00643278f2511a602ce00c80af1dba3cdc467893300fd02be00c8057100e02bc74e8072815f02cc00c80570f2a499c057858d1b92232a059c019119e015c65a8806815f00644698e6511a9029600c80a500e6499c05780b71042399441140af8032029405b80570e9601cc2c68dc9103102968f880578032015c466409f803238aa03fc019023901ae32b85b70b721584943406580fe019201cc01900720b3c035407f848609045e54065993e01941228b8e80f304f4533406f8032098a027c0b7105100ae17280e8804f01fc070401981ea006403c804e8047008c03240198d7a0064013806f02ca00ac0a18311009e29ec0db819f189e05d4600402780de00641888e6901ea3db40b2802702e501be07a80a48033013c00c820f01660a3498180ae8033006435e806f009e0a3405981f302b6050c0bc80cf1c1e027a00cc019051a0c720a1c0f5014a01bc0a1814502ca00ac07a8ad52102009a0bcc0f5009e00cc0b280f5009e00d4158809f005505d61078e0e80df02bc027816500561bb40134023804601ba0b9c023126905b6011828a80e3008c038404b8046012a0b0c0230419057e011921482bb008c13c4155804605520adc0230565056601186cc82a7008c276414f804605ca0a5c0230ba5002e011800a8293008c1044147804619320a0c0230ebd04ee011863e8273008c526413780462c2209ac0230eb104be0118aa28257008c5bf4127804606ca092c023228d048e01181e4823f008c2a0411b80464a6208cc02303b9043e011922a821b008c180410b80463262083c023190d03fe01182b881fb008c35b40fb80461aea07cc0230d7103de01181e681db008c0b040eb80462e72074c02313c1037601182c281b7008c63440d98046341a067c0230579032e0118cf88193008c56c40c7804635f2062c0231afd030e0118d86816b008c5a840b380460c6a057c023009e02943538005060e0bfa055c0231871029601180a5009d00d601180351851027e6c781b715c1023e66d819f15d901661a8843f00b214da043c1fd0f4d01fe0118c76804f013c0b3814f01ea009c0db91b6804f2b9c57a8af1142a2a4c281835b004e4ca2015c0230055019e0118d0c80cb008c646405d81ae019a02bc0b71035014e0118d82807f008c1fa84ad228e1d6c06240298046128c8a38687021e027c049930302e649b42d681a8803b00a402b9303003a014c01f802303ca017405480b50e6e0b1202ecfd908c9014e00e930300ae00a416e808f04ca02a47ec8270807f023c0fb8265017602a403f83bb00a50076011930300ae00a405b801d1c563f64049809d0341007600e805700520efc01f8e2b00460efc22d803b0f6a08c409a83c1057613e201fc02900ae007401f8291212a4c0c01d80b70d261c1c06d8e2b0bea17cc8ef8093078242fc5298064807f04d401f8722803b008c9818057003a01740f381351c550176250874d01be08b4057401d80464c0c04381e702c6059c00e8029016e015c01d845b00ba02ac0c98efc815f05140b181650252116c3498109087a166471540ab804604a434984ad22be191428d82590b26050c284805102a9021e02b803b00520f04011930300ae00ec01480b7010e02cc597808f15ad021e1a990bf05224c0c02b803b016e1a4c7158fd90bea17cc8ef809314a602a4032cdcd0dc6292a02bd303024200a402b802300ca38ac0d54065804601947078e2b034d01960118e2b035d015e09080c3015e01fc02b802316222c240db8a4080af048406180af031601fc014869300ca462c8ef805680cb008c03f812100ca02dc21584390a1202ac28b85150a1617a42fa808706da302c1e640c380464c440e481ab0bd2059493981631ed502be0148693015e167436740af8046048405b842b087a195c055810703761d0426d8c3902761d440c1816304d64c3a055c023024202ac1df81ae805300a40498bec80cb008c094812d039100a6011869308b6128c7a39147260600a42f385f502e61412014c023021e128c8a38e2b013e144c7a380af079e01940148eb712d6045c4aa40af804638ac2519147095a1d6c551409f8046164c04f90768157008c09081a6813f008c2c98c7080cb019411c4085804648c2028c0e500a2042203cd30300c101d601186b480c3008c0ad4035806a339c0db8aa6806b067c1da403380460292017c455203611aa011c033004600bc027831701ea01e2017c4cb004700cc0178a7b1802008c08d8bdf0192313c63c87030df24aea011c03314f6008c51680af182e072c0198035005e0bb40cc9305078e1bb40b386af0d16058c33c841b02724c3413a4035805e013c07c9304806701d403080350066008c08c82ed26060bbc32283fd010a033c04f8de51f461434114409f85da00cc322845500c200d408c80ab1326033c1ab82cc810b0bb44d78075806a01d414f8c3a80eb018401a83f280c34c0c0eb40358d7a132a011c06101e2008c03a8119085a008c03a803500c203c408c80ab013e) (ReplayFast.packedGroup 6 0x740c7849d014a00e405b81df00e6043a052c033016e0294030819b144a0a54069887d0c3d029601980b7014a0474030813b013600740c78025033642140ef805f021e4bb41f884470656062c22d83e506de0d047e5413b80c2066c1738024814b009474e803280c300cc03080b7023a3a7401292670399018601980b700c200a40d04061806602dc03080a50341018601981a108ae00cc2ae849d012201b44bd4033827601840cd8653006501860748061028220fc01d801d1ebe00940c781d794ca00e20a0c14101d303a40cd8fb7032103a60e6883f007600948e480e883a70f7c01c41cd85e6064209dd27f107d0186030819b0ca60484019cfb71e6e00cc422406181d2018441f811b807601c68e4802480c312bc0904033803a063a013c033004e074c7c086310022156c15b860302762ef41f44033804e01c47c08631035218bc0e689ad20922ecc08d402783a63e0431880270ab64c0c030816502c6164c2114027804e1c7401941d39f0218c400885870c81074622f80388397113c25484a10599072651c8d9483070ddc0c141c592c206c419440699ba200e202ec06900b906fe246840283130b1c05b818883770dcc01c412b825602dc41341b986b600e20dac11922da03fa0d9d121007106be1a38038835b00ec01241ab8a7214ec3608038834f0a740124141a4ce47c401240b588ae00e2052c01d00523bbc0c7404f809e050a016c82f016e050200ec02d016a11e423b80a48033006400e41a5803209b20d1c0190465068600c8270833f00640d1419d80320eb20cdc01905d5066600c85d0832f0064392419580320a6a0c9c019202d064600c8b2c831f00645b0418b8032229a0c4c01913f9061600c8ebe830700644394179803247a2090c019024105d600c879882e700643a3415b80321e7a0acc0191011051600c88d68287006446d414180322382095c01911b1047e00c88e2823b0064478410f803223a2083c019101903a600c881281cf006440a40e18032203a069c0191141033e00c82fc8193006447240bf803223ca052cfd9014902d61f182a2814b006417e80dc8117043c6d7408781ca196a038c345002207842ad8641041601c2040c16d020d009605f80cf0192029405b81fb004a0f8c7ec80d31096093401c83d101d23482012c0e70032240c0528025208a006401280a5016e240c07080cf019202fc1ef83bb03f6116c25580870756448c6f98c17137234bc25c85a710963e7c34984d124e6017c139865d1be9009600c890301c2047471580250102006406780c9017e0f7c01c8e69042a09d2012c0191206029405b83bb03f62d3405a82331f3e09a409e8b1f1ffa009404586f50df61c0438b82e10d3215fc7918b670b4646440c28b32823b2d6405280b7019e03241d58d910b4e170c42540e7823e0292070c0e7023a038208fc2811d51047605f8d3d01d3362c0408b6481cf00641eb890281c300640748903014a07ec05f845b019e032425583d7136a303459e9123023a00e4070832d04ea1284269917f01ce465a08ec019014a07ec48183d7017e047402f8b3d2246116c06780c9068e3c5c885411da5ea28cc07ac06d007103a600c8903014a07ec05f80cf01921b0401c83db1a36303459e912301c20cb41ad827517fe28ca070c03907b62cf41028d1520820502069c0bf019e03241f18d3c817f49fc05f40cf819e0e7405f40cf8032033c892890307ca470c01c40cf8732343a00dc01b23dd029605280bf07aa00640528811017e033c00c881101a602447fe84131205034e05280bf073a0322067ce270071029600c80a512062db440840a5803202941e186e308260322052c019019e204405282a5196e044404880d31fb202ec0f981f721fe02e416d805f113e0a4409e82fd232a2d52069c0c9015225cc1c440cf81a6033c06440d38032204404880d307c6167c13a87b91ebe00e2069c0191022024448183d701a6115c88083df068e11d453a929f0765034e00c88110122006401c8e6914f609d47c58ff2819f006489289031ebe00a41cf88fc8193006441580b711b902fe00c8b28816729dc0ef8284814b006424e83e307ca237401c81df014902be7d0803880d71a3407c402980d612b47ec8029089e12840488693059a02fa014c0191fb201ac01d8039015e1e6446e88d70052482c5b040af8032127401d807314ca09d2052c8e700e7024419691cc80d7006401c806b101e00647ec880900762994408406b803200e42e3806b1026128c01d8889102230ac4de82110a26184c29d874707d6476c2d8844f0256086c2c08af1012600c2035c019007200ec408844d00d6194429d844d10b219945b885b080d700647ca87f480af04f40c0404d8d0e43e4008811e807f01ac31b403980ae006401f8039016e208c01d91c900e500e602b80af003200fc05b8fb7103a029403980b3075a013401c40b3807e02dc1c08e65104102968e4803e80af00fc05b8057014a0bcc40e40af9cee00fa03fd3030126032201cc755007100a6251812502b222cc014403f803202bc40380b3119600fc6048073019e235407a88cf1fb2077c03f403f8032225401f80390c3e201a01fc019015e02cc465844f09421e5478d8073019e235408f8e4d137a049401f82a50a26189c018858107d502ce00c880709320fc408880af0f2a))) (q (q (ReplayFast.packedGroup 6 0x2d40d78030820f007400540e9802e002404c814e80ef01dc5aa40c9841633fc1898e32816f021c01c4029801606ec1ed8ba70051029600c810681374c0c214409580320672040c0a50015013e0648081007100d696886c50069011e01b80d6807f082c005403180724424060400b8062026c0058125012a02dc07481211c42009432b84910332496c02781fb1cee1764184828108c2011c1a1803e824b00c408d809a8247126c7a940138056004a08fc443037d047613f8f6a822f00ac2e0406f805601ba088c02b0a95043e01581e081fb00ac1d040fb86aa0cda070c3550679035e1aa833880730dd401c40c986da00e2060c36f007102fe199803881770f8401c40b986ca00e2059c367007102c61af8038814b157401c409f8a9e00e204ec557007102461b18038811f114401c4087869200e203fc45d007101f60ba80b70e9d01b601581488017002c018c01901c1002e015800b00ea066404d89bd00620f740908c4310ca2c5a005c09b0016025c31880708017184c005806d0cc22474607406d80da06b404a406d843e004425780251eee188431685a10b020692005c21f002200ac343862f094a052c005804d0a5a16e4147892906f601b41ce809480db3c5c1dd8f48809b00ac0188124805301fc51d401b8abe00e200cc0b700320e6400d804d00da00a41f28d0e80db00641cc801b009a02a406783c323862d54028c3e50071003e0078086809b00641cc812123f9006e00c839916da02dc00d8095032a293a00dcb6d0136006401d802503ae2db400c806d013600ec22d849d012202cc04e81df072629dc4bd80970afa033414882110ded00660288b6d0032013401c80b7028606641ef8b890a9e026c2ab84f70a7201b422f8f470066127c01d80250ca20d1c05b808f0192128403e801b0cce05e406b8c890e4e160c2c084d1252501465b68019012a0f745274019809a00e400c8051082604ac0168e9b18d6112c01ac0350065014602680390826006409592671d3a009200cc04d007202dc00e8eef0066014401d84fb004a05142238ef70c2a06a473880cd00321b0a028c01d005a027c731404d96da02940268051013600740164051809a0d545b680b7007600a401286510222014404b817904f63b8411590fe80a302dc1aa80290076014401989bd1d32184c7f8875280a311b409e8355016e00a401d802508b61a4c34c80b707a2024490580bb019207cc25081cb024d01360528b6d016201342268449004a499c04a404d814a02c45b68e9b025602549338025009a06a405f803308da0142026c0b71d9a3e54026811e80a302dc0ad9267004a02fc1488051027a00cc12980c1023d014606f845507ea0a44129813d041616d425683590a12322402884f30ed20d3402e80b92306302a05fc02b05ed01360268032816302dc26480be814b029405840b9841604f402e818701fd02c635f80cf024230ea052c3d116da1afc04d801d0122194c04f80a9019e399c52480bb03de07b49818de103e609f459580b90502070476a409f8d061a14019802b0da9023e22386150ee63ef42008665019a0a04198407d894202dc5118617033d01ee309807480ef286c0588a4880b700ac2b3805a80e700ac005405b89ea03ea00fc189013500067b68e0108a2010c28e9081025202040158e9900e6486c313801f02c6000200fc08100863db4700851d210201cc90d86271d321144094802b003e0006084899f01c63c34000401f8102010c0988f6d1c021474840807300fa007c23d80f8803f020409480430a3a04c47b68e01210201cc90d807d011e007c09281230c4e3a3c02d8577248a01da02dc081008614740988f6d1c024204039807d02d6049402d40778a0e0b2200fd03f01de054490d816b00fa3a3c094910d12123a64228801f00ee01ec88b819314020dac1a48be90a5a016a047c08100863db4700851d210201cc90d8129005644147848103049e0006000801e811b048c0468fcc80fb486c31381290056152c0e781db0d5213d42c18349011e19a48828f091f1a040c7e6801f02a201f479a8536811f486c3138129005613d41a48e990a96160c0e181db039e023c5d18067197a2adc08b809f02a2340c11b819c813f26ec0bf8ca1020207c42968d2e811f486c3138129005613d42288e9906921aa40e181e1011e03bc04981ff0135024e256865d087d023e084899f1e1a0552039c0430a3a42046f28072810300dc040806d0c95020e1fa8437005e038c12880f6810301d40368e128057043c9818979005501ce34680fc806b009c012402b806a01cc015875b025d01fe6d2835b1b2d018651e835b1b3500d6981807f012601840478061013e17d401a4061813e01cc34680610bea03e2030c68d0102024c039808301f6146c03086ed008618f438f406182ce04740b2807f014a018401c81b70391020e049808102ca1a340b39095026a04ea040c09f012601cc040868d260603e42fa8083018d020698180808277029450e8038823b054c6d040838e82020c34686d900e60ca40e281b112c61d6a049c09307a200e2087c07300d5024e04983dd07860f54209812a81a70f5408340939dde027a039c093260601ca052c167082901ce251812114f501865718a1315d20dc40dc4033806602dc030927f02390186039819100c23edc0cd40738066) (ReplayFast.packedGroup 6 0x8fc11e800701d6036c877825681371a643308617007a030a018c1d30061024608d801a80e3007c04d80a9167d016628a8059017202ba034c0070979010e6af8d8d02e2344a00dc07101220494055801b01ea02ac01580a1000e06bc034400b8086002a055c0ab00150236046800a81af06ac00540a18142002a037c06f0015007e00f800a813f027c00540298052002a049c09300150246048800a80930124005407380e6002a069c85d0015034697a800a80cb019400540c79f6e002a02cc05900150146028800a80830104005403d807a002a01bc03700150316892800a817f4474005401d803a002a05dcf23001502e6851800a813742840054097840e002a042c5a70015020e2eb800a810315fc005407b9c3a002a03cc5dd0015013e2ef800a807f14ec005403983fe002a01ac5e30015009e1eb800b804e026c073800b073e04ea005c00b006a054c013810720ca0292005c027001500d60138039006a04ea01cc1070249009e013807924fe02e401f83c3025606bc0e8808101ea00e201fc1d1010249fc05c8079006a04ac0d7807b018e013c01982d3007d01ee03c81fb1a4100d693f809b017200d40424079a4fe026c05c8085004e054c09580358b5600d2013c079004a02e493f80270066026c732808480f302e493f809b010a193c2268079026a3c940198e99094a025c041828923b101e693f809b0172021479280331fe201e403d40b9820e026c05bc0a9019e2d62058c4810906037204dc0b10242026c05981fb007e305a059d27f014902c601d80252392041c054800b02762d94532814a805700ac0fa8032815b34c4033869d1a59002e069800a806b00d400540ab8b8e2e9a050c5c707d9007e2e3801e813f171c83f40298b8e00a2013c0270015024e2e381b48123171c1ee4083822e002a03cc10f001501ce2e383a880cb171c96740598b8e45c2028c5c722b901062e39154807b171c8b040378b8e0e5a00ec5c721a100568b280c4801b02d40604007801a00740e98051095202e405880b30122000401e805905220254003804101e6379401b86e7023a0c32003c01103a6014425480b1016602440548065020a001c28c823902021824323864300e6024c2968078800f12e404a84a91c52088492581010c1e087400a8007013242fc0e380f680cb03bc0e980a9012a02447348eed0c8a019409b407f81ca02fc0414059804a05f40548059087a039478f927300f3007c5b44059801604240208de508a604e402c80950e4642fc38f815f015a00cc0688dbc80b308d41218b4a807b00ec00f82bf0152033c5ab400d803a003403c820b007a048400580590166024405c8fb7239202140128657053a19f46f2810280b302cc00580b11f32009414e81031ed601fa01ec0a5001602e4059832b024200f408180cd023e3e5c7db81270896039c2088e2f004900f6052800b053a3e64012400d801a42fc00180050146027a006c09f003a028405d800d074a00f478881bd00b1029e148809480b3048429f403d89561454000815700aa00f48378058807b102c206803c80b30fd47dc400d803a02fc05080b90166000402c817b20820264006837f2331016600e80bf07ea028405d84ab0a2a02e40598091000203fc0a78113036a296c1d5868d140201cc0bd85910a660162050c01d01660fb42fa80b90002027c050828702d90286820809f82422c5a01bc433013d007600e8121006d00f64f28277012900de050803d015600dc00180a70146082c7e640a7814e02ae00e8ba6814f00147d4820b00f102867d4801d00f2082c5d3409f884a0cfc76040798002028200ec079001600741dd832b013e145419d80fb00823a3c71488630049027e1ff801c80f31d5400ec0790016082c03c800b003a000405082f90676000c002803d006e029c08940798156010404f803307760cac03c86130a3203ec427802500762f3404a82cf1cbe039a03cc0ab0082001c0008e2901f6137403c8095043a088203cc041000209dc03c8281004a113429d86510cd502ae19d851901ae113c2508e7f0a2a00cc00092c90afe042c06f809481430464076803d2079027e01983bb065615fc1c6408d8b8e0d82021d125027500be04f80b68033074c01c4001827a00040198095008614747b6833b01ea006425080ab02c60a740128617005e486c0798b1520822ad2017c13d01560a740b18f6d0032128428e8043067603d40708001025237947d180a109860414028802f22c20232050c1310a3a010c19d80190952038409e80ab053a00040508f6d0942040405884bc815700641b48019027a1474021833b1eda03840558de501c619e401240e3827a000401980950c2e198428e804301c23db419d8019015637940a48d728157128407a80952436042421e80e3176619fc0a483350d2d0066090813d012a00040558019014902ae01982cf0155006600080330032310c1dd926282a702ec0054151804a049c0a2866c8297014400540d380320f0c00e813a8033006406941498032068a0a2c019032d050e00c8184828300640b9413b8032056209ac019106104be00c8838824f00642d840e78032039a042c019108101fe5d3807f003606ec6f2867c80df00cc0378084824b0484621408d9f360414071808c81c3074422a80e0810f021c04f81ba80af0a4407a80568063)) (q (ReplayFast.packedGroup 5 0x5ac0b88092802300146db8003002205bc005829d0006004c0198025012a000c140865101ae4a3c052401385020a4c012803f0ca206bc89380a5016a0062008c005007234c2007c4a100d100260448009006500161408613053a001429c86670049002601380810245001614880330102009c14e8025000600f4322806f1b6636ac01c800b007e001c69681d3035e023c0b780288007024400180950022006c00780330946025c002868d01f203f400980250512033c6af40038036003c01984a308b600ac148813d001203a400189bd04223d1c02686290c7604442c08037011a03d2001c009005604f400780331d320a4400d83810006128c04b8017030205dc29580710062027c07e8f7c802f03d4004802b0522007c309874301e2033c08640098036003c0198381004a3a6401580090e8626f4066801d01ea3d5400b401d801e00cc004801b137a0e040128e990006033c00e84dd09ca02dc01880d7013e363200ec00f0066006c004802b07020094001801d01fa01d200ec9bd0522033c09e826f05e23a64251845b09521c7c02d8087007e36343468f51028e007407280b10a510026015801b001e00cc1c0813d1d320a4400186130c5218ec004801f01ea00c405b401f8036003c0198381004a3a648ed801781a604ba004c00900be034407a40098422128c00484e91bba027c062803100f90026036804d0b720322001c01b001e00cc2518027012e00240018211009a15f42d0804e8007006c04b8003000b0a0414e8025016e033c06b8042800700ac00d800f002e025400180050146002400d800f0066128c03580fd002600941448b4c802f04fc010821f019e1c1417087150df204cc647400f80561a640488023027a007c01a80170082136c27184eb06ee172c0c18487022a15ec02e81d5001e000c02280a3019e001c03b400f801e025c04280ba801f008c1488699005604f400b801b0122010427184db09d6172c0c1811500ba116c02380e502120334007812f018a00b47aa8030808f16440c14041809600ac0118047008204f4148869900ca1364013814d02fa017c05e404b804600ac09e829100821a64032809100c605f4067805516b1011e34c807b0083024404080cf1b1d005e2708017001204b4277809900f603da01ac0970b4202ea00fc02b004604f404880810d32009c00d8097003e34bc0ae8d2d00e601ea00fc02b027a0a4400f80350a72035c02b8181004a30240238875010a04ba01ac0810069008e0408699004e006c0158097012a0b3c029809b004a0a7402082cf0d32012c03380510045010614e8041012a030c050805107ed028606580d902c2) (ReplayFast.packedGroup 4 0x3016600040038033018e039c01d80250ca2002409d81af089a00fc905812709420012004c3990015000600580b3001212840038033018e039c01d80250ca20504000844d007e0016002866480031284019803b004a0004002c6130c2e3b1404a400183a6009c250844f0066126c040800501ea06cc006802f013a0cac02c84f7017e36a40008de500fe0422004c0b3000e00cc24d80c701ce00ec0128127028a482c05a81d323aa0cac07a80c0800f031c07380270422044407e8687028206342d085090afa00ec0128039060604ec06b8078800b00140b88006800b003c0088007001200cc002808100a636ec121816b1935003e0038539001200cc0028281004a003c05681fb25220292007c00f001200cc00281fb0159003e00a8005002643bc227800e8027001c29c828102a1001e0098009004e00cc0028007002b0024019930301a9001e003808a8027002401980050006020400b81690026049c14e8025002a36ec0308617011e1a8404a4017853a0014009800900660204029801702de005464d8d9b00c245ba009c0090066000c040800507fa004c6dd40178066009400a80ad007e020c024805322de326a009c143024e0a4c30d8094801300cc00480a70c2e069a008c2930129002600480110a16))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26779 : (runProg 6 (evenMask 217) (s26779,get4 s26779 0) p26779).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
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
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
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
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 39] [40] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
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
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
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
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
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
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h15 h16 h23 h27 h38 h64 h72 h76 h78 h79 h84 h87 h93 h102 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u23 (R u15 (R u8 Z308 8) 15) 23)
  have u12 := (R u76 Z565 76)
  have u20 := (R u84 Z989 84)
  have u91 := (R u27 Z1360 27)
  have u29 := (R u93 Z1466 93)
  have u31 := (R u27 (R u23 (R u15 Z1589 15) 23) 27)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u43 (R u15 Z2395 15) 43) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u11 := (R u43 (R u27 (R u15 Z531 15) 27) 43)
  have u143 := (R (R (R (R u15 (R (R Z749 u7 7) u11 11) 15) u16 16) u31 31) u47 47)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u164 := (R Z3660 u216 216)
  have u166 := (R Z3679 u216 216)
  have u167 := (R Z3688 u216 216)
  have u170 := (R Z3715 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u184 := (R Z3831 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u133 := (R Z3363 u207 207)
  have u136 := (R Z3392 u206 206)
  have u137 := (R Z3403 u207 207)
  have u142 := (R Z3451 u206 206)
  have u155 := (R Z3575 u209 209)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s26779 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5124 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u8 Z1215 8),Z6678,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R Z2176 u170 170),(R (R (R Z7331 u16 16) u64 64) u128 128),(R Z2176 u170 170),(R Z2176 u170 170)⟩,(R Z2891 u128 128)⟩,⟨⟨(R u65 Z233 65),Z5496,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1413,Z6935,Z1413,Z1413⟩,⟨(R u109 Z2323 109),Z7449,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3104 u128 128)⟩,⟨⟨(R u76 Z610 76),Z5797,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1636,(R (R Z7053 u7 7) u16 16),Z1636,Z1636⟩,⟨(R u49 Z2527 49),Z7650,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3517⟩,⟨⟨(R u84 Z1041 84),Z6198,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u109 Z1936 109),Z7190,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2749,Z7792,Z2749,Z2749⟩,Z4430⟩⟩,⟨⟨⟨Z35,(R Z5163 u78 78),Z35,Z35⟩,⟨Z1308,(R Z6764 u16 16),Z1308,Z1308⟩,⟨(R u43 Z2222 43),(R Z7351 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2973⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),Z5615,(R (R (R Z299 u72 72) u78 78) u102 102),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨(R u93 Z1494 93),Z6966,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2356 109),(R (R Z7511 u64 64) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R (R Z3180 u64 64) u190 190)⟩,⟨⟨(R (R (R Z827 u72 72) u78 78) u79 79),Z5843,(R (R (R Z827 u72 72) u78 78) u79 79),(R (R (R Z827 u72 72) u78 78) u79 79)⟩,⟨(R Z1677 u128 128),(R Z7082 u7 7),(R Z1677 u128 128),(R Z1677 u128 128)⟩,⟨(R u49 Z2578 49),(R (R Z7677 u64 64) u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3639⟩,⟨⟨Z1104,(R (R Z6346 u64 64) u128 128),Z1104,Z1104⟩,⟨(R (R (R Z2021 u7 7) u47 47) u167 167),Z7236,(R (R (R Z2021 u7 7) u47 47) u167 167),(R (R (R Z2021 u7 7) u47 47) u167 167)⟩,⟨Z2787,Z7833,Z2787,Z2787⟩,Z4572⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5186 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1324,(R (R Z6885 u7 7) u16 16),Z1324,Z1324⟩,⟨Z2242,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2242,Z2242⟩,Z2993⟩,⟨⟨(R (R Z429 u11 11) u137 137),Z5648,(R (R Z429 u11 11) u137 137),(R (R Z429 u11 11) u137 137)⟩,⟨(R u93 Z1515 93),(R (R Z6991 u64 64) u128 128),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R Z2484 u128 128),Z7584,(R Z2484 u128 128),(R Z2484 u128 128)⟩,(R (R (R Z3232 u47 47) u64 64) u191 191)⟩,⟨⟨(R u84 Z922 84),Z5863,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1784,(R (R (R Z7117 u7 7) u64 64) u128 128),Z1784,Z1784⟩,⟨(R Z2652 u20 20),(R (R (R Z7711 u31 31) u64 64) u128 128),(R Z2652 u20 20),(R Z2652 u20 20)⟩,(R Z4132 u78 78)⟩,⟨⟨Z1127,Z6518,Z1127,Z1127⟩,⟨(R u38 Z2052 38),(R (R (R Z7271 u31 31) u64 64) u128 128),(R u38 Z2052 38),(R u38 Z2052 38)⟩,(R Z2837 u87 87),Z4688⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z5464,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1347,(R (R Z6916 u64 64) u128 128),Z1347,Z1347⟩,⟨(R u107 (R u76 Z2278 76) 107),Z7419,(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,Z3052⟩,⟨⟨(R Z510 u78 78),Z5773,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1541 u29 29),(R (R (R Z7015 u31 31) u64 64) u128 128),(R Z1541 u29 29),(R Z1541 u29 29)⟩,⟨(R u113 Z2510 113),Z7625,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3325⟩,⟨⟨(R u84 Z1025 84),Z6078,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1870,(R Z7159 u7 7),Z1870,Z1870⟩,⟨Z2675,Z7749,Z2675,Z2675⟩,(R Z4180 u78 78)⟩,⟨⟨Z1143,(R (R Z6598 u64 64) u128 128),Z1143,Z1143⟩,⟨Z2081,(R Z7307 u16 16),Z2081,Z2081⟩,(R (R Z2865 u64 64) u184 184),(R Z5089 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5150 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1238 84),(R (R Z6700 u64 64) u128 128),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2197,(R (R Z7335 u16 16) u31 31),Z2197,Z2197⟩,(R u113 Z2921 113)⟩,⟨⟨Z247,Z5501,Z247,Z247⟩,⟨Z1426,Z6940,Z1426,Z1426⟩,⟨(R u109 Z2327 109),Z7457,(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u76 Z615 76),Z5803,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R (R (R (R Z1650 u16 16) u31 31) u64 64) u160 160),(R (R Z7059 u7 7) u16 16),(R (R (R (R Z1650 u16 16) u31 31) u64 64) u160 160),(R (R (R (R Z1650 u16 16) u31 31) u64 64) u160 160)⟩,⟨(R u49 Z2532 49),Z7656,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3557⟩,⟨⟨(R u93 Z1077 93),Z6222,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u38 Z1959 38),Z7196,(R u38 Z1959 38),(R u38 Z1959 38)⟩,⟨Z2764,(R Z7797 u31 31),Z2764,Z2764⟩,Z4452⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5174 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1312,(R Z6774 u16 16),Z1312,Z1312⟩,⟨(R u107 Z2228 107),(R Z7356 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z2979⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u87 87),Z5623,(R (R (R Z350 u72 72) u79 79) u87 87),(R (R (R Z350 u72 72) u79 79) u87 87)⟩,⟨(R u93 Z1498 93),Z6971,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7538 u64 64) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3189⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5847,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7098 u7 7),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2604 113),Z7682,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3767⟩,⟨⟨Z1108,Z6386,Z1108,Z1108⟩,⟨Z2029,Z7242,Z2029,Z2029⟩,⟨(R u23 Z2797 23),Z7838,(R u23 Z2797 23),(R u23 Z2797 23)⟩,Z4580⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5190 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1334,(R (R Z6893 u7 7) u31 31),Z1334,Z1334⟩,⟨(R u43 Z2247 43),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z2997⟩,⟨⟨(R u65 Z446 65),Z5754,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1519,Z6997,Z1519,Z1519⟩,⟨(R u49 Z2491 49),(R (R Z7596 u64 64) u128 128),(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R (R (R Z3237 u31 31) u47 47) u191 191)⟩,⟨⟨Z936,Z5867,Z936,Z936⟩,⟨(R u107 Z1818 107),(R Z7134 u7 7),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u84 Z2661 84),(R (R Z7722 u64 64) u128 128),(R u84 Z2661 84),(R u84 Z2661 84)⟩,(R Z4152 u78 78)⟩,⟨⟨Z1131,Z6534,Z1131,Z1131⟩,⟨(R u8 Z2058 8),(R (R Z7291 u64 64) u128 128),(R u8 Z2058 8),(R u8 Z2058 8)⟩,Z2841,Z4700⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z5469,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1352,(R Z6920 u16 16),Z1352,Z1352⟩,⟨(R u45 Z2309 45),Z7425,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R (R Z3075 u64 64) u188 188)⟩,⟨⟨(R u76 Z593 76),Z5777,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1549 93),Z7022,(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R u113 Z2514 113),(R (R Z7631 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3352⟩,⟨⟨(R u84 Z1029 84),(R (R Z6100 u64 64) u128 128),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1879,(R (R (R Z7171 u7 7) u64 64) u128 128),Z1879,Z1879⟩,⟨(R u49 Z2694 49),(R (R Z7758 u64 64) u128 128),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z4318⟩,⟨⟨Z1147,(R Z6618 u31 31),Z1147,Z1147⟩,⟨(R (R Z2097 u72 72) u102 102),(R Z7315 u16 16),(R (R Z2097 u72 72) u102 102),(R (R Z2097 u72 72) u102 102)⟩,Z2870,(R Z5096 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5154 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1251 u72 72) u87 87),(R Z6715 u16 16),(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨Z2201,(R Z7339 u16 16),Z2201,Z2201⟩,Z2942⟩,⟨⟨(R u38 (R u8 Z262 8) 38),Z5506,(R u38 (R u8 Z262 8) 38),(R u38 (R u8 Z262 8) 38)⟩,⟨(R u84 (R u76 Z1453 76) 84),Z6954,(R u84 (R u76 Z1453 76) 84),(R u84 (R u76 Z1453 76) 84)⟩,⟨(R u45 Z2332 45),(R (R Z7473 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u45 (R u15 Z622 15) 45),Z5810,(R u45 (R u15 Z622 15) 45),(R u45 (R u15 Z622 15) 45)⟩,⟨Z1659,(R (R Z7064 u7 7) u16 16),Z1659,Z1659⟩,⟨(R u113 Z2552 113),(R Z7665 u31 31),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3581⟩,⟨⟨Z1096,(R Z6282 u16 16),Z1096,Z1096⟩,⟨(R (R u38 Z1966 38) u166 166),(R (R Z7214 u64 64) u128 128),(R (R u38 Z1966 38) u166 166),(R (R u38 Z1966 38) u166 166)⟩,⟨Z2775,(R (R (R Z7816 u31 31) u64 64) u128 128),Z2775,Z2775⟩,Z4466⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5178 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1316,(R Z6821 u31 31),Z1316,Z1316⟩,⟨(R u107 Z2233 107),(R (R Z7362 u16 16) u31 31),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z2985⟩,⟨⟨(R u8 Z366 8),Z5639,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u93 Z1503 93),Z6975,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R (R (R Z2457 u16 16) u47 47) u176 176),Z7559,(R (R (R Z2457 u16 16) u47 47) u176 176),(R (R (R Z2457 u16 16) u47 47) u176 176)⟩,Z3203⟩,⟨⟨Z883,Z5854,Z883,Z883⟩,⟨Z1771,(R Z7104 u7 7),Z1771,Z1771⟩,⟨(R u113 Z2614 113),(R (R Z7687 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3800⟩,⟨⟨Z1112,(R (R Z6446 u64 64) u128 128),Z1112,Z1112⟩,⟨Z2043,Z7248,Z2043,Z2043⟩,⟨Z2818,Z7843,Z2818,Z2818⟩,Z4600⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5434,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1338,(R (R (R Z6900 u7 7) u64 64) u128 128),Z1338,Z1338⟩,⟨(R u107 Z2270 107),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u43 (R u27 Z3009 27) 43)⟩,⟨⟨Z477,Z5758,Z477,Z477⟩,⟨Z1533,Z7002,Z1533,Z1533⟩,⟨(R u49 Z2499 49),(R (R (R Z7611 u31 31) u64 64) u128 128),(R u49 Z2499 49),(R u49 Z2499 49)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u84 Z1017 84),Z5871,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u107 Z1830 107),(R (R (R Z7144 u7 7) u64 64) u128 128),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2665,(R (R Z7729 u64 64) u128 128),Z2665,Z2665⟩,(R Z4164 u78 78)⟩,⟨⟨Z1135,Z6554,Z1135,Z1135⟩,⟨(R u38 (R u8 Z2062 8) 38),(R Z7296 u16 16),(R u38 (R u8 Z2062 8) 38),(R u38 (R u8 Z2062 8) 38)⟩,Z2847,Z4704⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5476,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1356,(R (R Z6924 u16 16) u31 31),Z1356,Z1356⟩,⟨(R u109 Z2313 109),Z7434,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3092⟩,⟨⟨(R u76 Z602 76),Z5781,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1556,(R (R Z7030 u64 64) u128 128),Z1556,Z1556⟩,⟨(R u113 Z2518 113),Z7638,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3417⟩,⟨⟨(R u84 Z1033 84),(R Z6134 u7 7),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1886,(R Z7176 u16 16),Z1886,Z1886⟩,⟨(R u113 Z2714 113),(R (R Z7767 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z4331⟩,⟨⟨(R u23 Z1161 23),Z6638,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7320 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2878,(R Z5100 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5159 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1287 93),(R Z6736 u7 7),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2205,(R Z7343 u16 16),Z2205,Z2205⟩,Z2962⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),Z5611,(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨(R u84 Z1457 84),Z6961,(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u45 Z2336 45),Z7484,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3158⟩,⟨⟨(R (R Z693 u16 16) u142 142),Z5815,(R (R Z693 u16 16) u142 142),(R (R Z693 u16 16) u142 142)⟩,⟨Z1672,(R Z7068 u7 7),Z1672,Z1672⟩,⟨(R u113 Z2556 113),(R (R Z7672 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3613⟩,⟨⟨Z1100,Z6326,Z1100,Z1100⟩,⟨Z1996,Z7227,Z1996,Z1996⟩,⟨(R Z2783 u102 102),(R (R Z7826 u64 64) u128 128),(R Z2783 u102 102),(R Z2783 u102 102)⟩,Z4562⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5182 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1320,Z6870,Z1320,Z1320⟩,⟨(R u107 Z2238 107),(R (R (R Z7369 u16 16) u64 64) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z2989⟩,⟨⟨(R (R (R u8 (R Z375 u7 7) 8) u16 16) u136 136),Z5644,(R (R (R u8 (R Z375 u7 7) 8) u16 16) u136 136),(R (R (R u8 (R Z375 u7 7) 8) u16 16) u136 136)⟩,⟨(R u93 Z1509 93),Z6982,(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨Z2476,Z7569,Z2476,Z2476⟩,(R Z3208 u128 128)⟩,⟨⟨(R Z907 u20 20),Z5858,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1779 u102 102),(R Z7109 u7 7),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨Z2628,Z7695,Z2628,Z2628⟩,Z3854⟩,⟨⟨Z1123,(R (R Z6490 u64 64) u128 128),Z1123,Z1123⟩,⟨Z2048,(R (R Z7256 u64 64) u128 128),Z2048,Z2048⟩,⟨Z2830,(R (R Z7850 u64 64) u128 128),Z2830,Z2830⟩,Z4676⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5439,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1342,Z6907,Z1342,Z1342⟩,⟨(R u107 Z2274 107),Z7412,(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R u107 Z3033 107)⟩,⟨⟨(R u76 Z489 76),Z5769,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1537,(R (R Z7008 u64 64) u128 128),Z1537,Z1537⟩,⟨(R u113 Z2506 113),Z7619,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3317⟩,⟨⟨(R u84 Z1021 84),Z6066,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1849,(R (R (R (R Z7151 u7 7) u31 31) u64 64) u128 128),Z1849,Z1849⟩,⟨Z2671,Z7737,Z2671,Z2671⟩,(R Z4172 u78 78)⟩,⟨⟨Z1139,(R (R Z6568 u64 64) u128 128),Z1139,Z1139⟩,⟨(R u8 Z2067 8),(R Z7301 u16 16),(R u8 Z2067 8),(R u8 Z2067 8)⟩,Z2856,Z4720⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5491,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u27 Z1362 27),(R Z6928 u16 16),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u109 Z2317 109),Z7442,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3100 u128 128)⟩,⟨⟨(R u76 Z606 76),Z5785,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R Z1571 u78 78),(R (R Z7036 u64 64) u128 128),(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u49 Z2523 49),Z7643,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3491⟩,⟨⟨(R u84 Z1037 84),(R (R (R Z6168 u7 7) u64 64) u128 128),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1890,(R Z7184 u16 16),Z1890,Z1890⟩,⟨(R u113 Z2726 113),(R (R Z7781 u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z4352⟩,⟨⟨(R u23 Z1205 23),(R (R Z6652 u64 64) u128 128),(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7325 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R Z2887 u128 128),(R Z5120 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5125 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1216,(R (R Z6686 u64 64) u128 128),Z1216,Z1216⟩,⟨(R Z2177 u170 170),(R Z7332 u16 16),(R Z2177 u170 170),(R Z2177 u170 170)⟩,(R Z2892 u128 128)⟩,⟨⟨(R u65 Z237 65),Z5497,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u27 Z1414 27),Z6936,(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u109 Z2324 109),Z7451,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3105⟩,⟨⟨(R u76 Z612 76),Z5798,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R (R (R Z1646 u16 16) u31 31) u160 160),(R (R Z7054 u7 7) u16 16),(R (R (R Z1646 u16 16) u31 31) u160 160),(R (R (R Z1646 u16 16) u31 31) u160 160)⟩,⟨(R u49 Z2528 49),(R (R Z7651 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3521⟩,⟨⟨Z1042,Z6206,Z1042,Z1042⟩,⟨(R Z1939 u102 102),Z7191,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u38 Z2750 38),(R (R Z7793 u64 64) u128 128),(R u38 Z2750 38),(R u38 Z2750 38)⟩,Z4432⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5164 u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1309,(R Z6766 u16 16),Z1309,Z1309⟩,⟨(R (R (R u43 (R Z2225 u11 11) 43) u47 47) u171 171),(R (R (R Z7352 u16 16) u64 64) u128 128),(R (R (R u43 (R Z2225 u11 11) 43) u47 47) u171 171),(R (R (R u43 (R Z2225 u11 11) 43) u47 47) u171 171)⟩,Z2975⟩,⟨⟨(R (R (R Z347 u72 72) u79 79) u87 87),Z5616,(R (R (R Z347 u72 72) u79 79) u87 87),(R (R (R Z347 u72 72) u79 79) u87 87)⟩,⟨(R u93 Z1495 93),Z6967,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2358 109),Z7517,(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R (R Z3181 u64 64) u190 190)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5844,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7086 u7 7),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2579 49),Z7678,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3641⟩,⟨⟨Z1105,(R (R Z6348 u64 64) u128 128),Z1105,Z1105⟩,⟨Z2025,(R (R Z7237 u64 64) u128 128),Z2025,Z2025⟩,⟨(R u23 Z2791 23),Z7834,(R u23 Z2791 23),(R u23 Z2791 23)⟩,Z4574⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5187 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1325,(R Z6888 u7 7),Z1325,Z1325⟩,⟨(R u43 Z2243 43),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z2994⟩,⟨⟨(R u65 Z434 65),Z5649,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1516 93),Z6992,(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R Z2485 u128 128),(R (R Z7587 u64 64) u128 128),(R Z2485 u128 128),(R Z2485 u128 128)⟩,(R (R (R (R Z3234 u31 31) u47 47) u64 64) u191 191)⟩,⟨⟨(R u84 Z923 84),Z5864,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u43 Z1789 43),(R Z7119 u7 7),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R Z2653 u20 20),Z7713,(R Z2653 u20 20),(R Z2653 u20 20)⟩,(R Z4138 u78 78)⟩,⟨⟨Z1128,Z6520,Z1128,Z1128⟩,⟨(R u38 (R u8 Z2053 8) 38),(R (R Z7282 u64 64) u128 128),(R u38 (R u8 Z2053 8) 38),(R u38 (R u8 Z2053 8) 38)⟩,(R Z2838 u87 87),Z4692⟩⟩,⟨⟨⟨(R u84 (R u76 Z175 76) 84),Z5466,(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨Z1348,(R Z6917 u16 16),Z1348,Z1348⟩,⟨(R u45 Z2299 45),(R (R Z7422 u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3067⟩,⟨⟨(R u107 (R u76 Z542 76) 107),Z5774,(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨(R Z1544 u29 29),Z7016,(R Z1544 u29 29),(R Z1544 u29 29)⟩,⟨(R u113 Z2511 113),(R (R Z7626 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3326⟩,⟨⟨(R u84 Z1026 84),Z6080,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1874,(R Z7161 u7 7),Z1874,Z1874⟩,⟨Z2681,(R (R Z7753 u64 64) u128 128),Z2681,Z2681⟩,(R Z4182 u78 78)⟩,⟨⟨Z1144,(R (R Z6600 u64 64) u128 128),Z1144,Z1144⟩,⟨Z2083,(R Z7308 u16 16),Z2083,Z2083⟩,(R (R Z2866 u64 64) u184 184),(R Z5092 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5151 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1240 84),Z6702,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2198,(R Z7336 u16 16),Z2198,Z2198⟩,(R u113 Z2924 113)⟩,⟨⟨(R u38 (R u8 Z251 8) 38),Z5502,(R u38 (R u8 Z251 8) 38),(R u38 (R u8 Z251 8) 38)⟩,⟨(R (R Z1439 u12 12) u20 20),Z6942,(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨(R u109 Z2328 109),Z7459,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u76 Z616 76),Z5807,(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1654,(R (R (R Z7060 u7 7) u16 16) u31 31),Z1654,Z1654⟩,⟨(R u113 Z2549 113),Z7658,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3559⟩,⟨⟨(R u93 Z1088 93),Z6226,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u38 Z1962 38),Z7198,(R u38 Z1962 38),(R u38 Z1962 38)⟩,⟨Z2769,(R (R (R Z7807 u31 31) u64 64) u128 128),Z2769,Z2769⟩,Z4460⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5175 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1313,(R Z6775 u16 16),Z1313,Z1313⟩,⟨(R u107 Z2229 107),(R Z7357 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z2982⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u87 87),Z5624,(R (R (R Z351 u72 72) u79 79) u87 87),(R (R (R Z351 u72 72) u79 79) u87 87)⟩,⟨(R u93 Z1499 93),Z6972,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R (R Z7545 u31 31) u64 64) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3191⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5848,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1731,(R (R Z7099 u7 7) u31 31),Z1731,Z1731⟩,⟨(R u113 Z2605 113),Z7683,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3774⟩,⟨⟨Z1109,Z6390,Z1109,Z1109⟩,⟨Z2032,Z7244,Z2032,Z2032⟩,⟨(R u23 Z2807 23),(R (R Z7839 u64 64) u128 128),(R u23 Z2807 23),(R u23 Z2807 23)⟩,Z4582⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5191 u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1335,(R Z6895 u7 7),Z1335,Z1335⟩,⟨(R u43 Z2248 43),(R Z7392 u16 16),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z2998⟩,⟨⟨Z455,Z5755,Z455,Z455⟩,⟨Z1530,Z6999,Z1530,Z1530⟩,⟨(R u49 Z2492 49),Z7599,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3250⟩,⟨⟨(R u84 Z972 84),Z5868,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u107 Z1819 107),(R Z7135 u7 7),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2662,Z7724,Z2662,Z2662⟩,(R Z4154 u78 78)⟩,⟨⟨Z1132,(R Z6538 u31 31),Z1132,Z1132⟩,⟨(R u8 Z2059 8),(R (R Z7292 u64 64) u128 128),(R u8 Z2059 8),(R u8 Z2059 8)⟩,Z2843,Z4701⟩⟩,⟨⟨⟨(R u76 Z182 76),Z5470,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1353,(R Z6921 u16 16),Z1353,Z1353⟩,⟨(R u45 Z2310 45),Z7430,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R (R Z3077 u64 64) u188 188)⟩,⟨⟨(R u76 Z594 76),Z5778,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u93 Z1550 93),Z7023,(R u93 Z1550 93),(R u93 Z1550 93)⟩,⟨(R u113 Z2515 113),(R (R Z7632 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3357⟩,⟨⟨(R u84 Z1030 84),(R Z6102 u7 7),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1882,(R Z7173 u16 16),Z1882,Z1882⟩,⟨(R u113 Z2708 113),Z7760,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z4320⟩,⟨⟨(R u23 Z1149 23),(R (R (R Z6626 u31 31) u64 64) u128 128),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R (R Z2098 u72 72) u102 102),(R Z7316 u16 16),(R (R Z2098 u72 72) u102 102),(R (R Z2098 u72 72) u102 102)⟩,Z2872,(R Z5097 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5155 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1254,Z6725,Z1254,Z1254⟩,⟨Z2202,(R Z7340 u16 16),Z2202,Z2202⟩,Z2946⟩,⟨⟨(R u38 (R u8 Z263 8) 38),Z5507,(R u38 (R u8 Z263 8) 38),(R u38 (R u8 Z263 8) 38)⟩,⟨(R u84 Z1454 84),(R (R Z6958 u64 64) u128 128),(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u45 Z2333 45),Z7475,(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5811,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1662,(R (R Z7065 u7 7) u16 16),Z1662,Z1662⟩,⟨(R u113 Z2553 113),(R (R (R Z7666 u31 31) u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3599⟩,⟨⟨Z1097,(R (R (R Z6292 u16 16) u64 64) u128 128),Z1097,Z1097⟩,⟨(R (R u38 Z1967 38) u166 166),Z7215,(R (R u38 Z1967 38) u166 166),(R (R u38 Z1967 38) u166 166)⟩,⟨Z2778,(R (R (R Z7817 u31 31) u64 64) u128 128),Z2778,Z2778⟩,Z4468⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5179 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1317,Z6823,Z1317,Z1317⟩,⟨(R u107 Z2234 107),(R Z7364 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z2986⟩,⟨⟨(R u8 Z369 8),Z5641,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u93 Z1504 93),Z6978,(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R (R (R (R Z2458 u16 16) u47 47) u64 64) u176 176),(R (R Z7560 u64 64) u128 128),(R (R (R (R Z2458 u16 16) u47 47) u64 64) u176 176),(R (R (R (R Z2458 u16 16) u47 47) u64 64) u176 176)⟩,(R Z3205 u128 128)⟩,⟨⟨(R Z904 u20 20),Z5855,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1772,(R (R (R Z7106 u7 7) u64 64) u128 128),Z1772,Z1772⟩,⟨(R u113 Z2616 113),Z7688,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3823⟩,⟨⟨Z1113,Z6458,Z1113,Z1113⟩,⟨Z2044,Z7251,Z2044,Z2044⟩,⟨Z2819,(R (R Z7845 u64 64) u128 128),Z2819,Z2819⟩,Z4616⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5436,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1339,Z6904,Z1339,Z1339⟩,⟨(R u107 Z2271 107),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u43 (R u27 Z3018 27) 43)⟩,⟨⟨Z478,Z5759,Z478,Z478⟩,⟨Z1534,Z7003,Z1534,Z1534⟩,⟨(R u49 Z2500 49),Z7613,(R u49 Z2500 49),(R u49 Z2500 49)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u84 Z1018 84),Z5872,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1833,(R (R Z7145 u7 7) u31 31),Z1833,Z1833⟩,⟨(R u84 Z2667 84),(R (R Z7731 u64 64) u128 128),(R u84 Z2667 84),(R u84 Z2667 84)⟩,(R Z4166 u78 78)⟩,⟨⟨Z1136,Z6558,Z1136,Z1136⟩,⟨(R u38 Z2063 38),(R Z7297 u16 16),(R u38 Z2063 38),(R u38 Z2063 38)⟩,Z2850,Z4708⟩⟩,⟨⟨⟨(R (R Z218 u7 7) u133 133),Z5478,(R (R Z218 u7 7) u133 133),(R (R Z218 u7 7) u133 133)⟩,⟨Z1357,(R Z6925 u16 16),Z1357,Z1357⟩,⟨(R u109 Z2314 109),Z7435,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3093⟩,⟨⟨(R u76 Z603 76),Z5782,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1558,Z7032,Z1558,Z1558⟩,⟨(R u113 Z2519 113),Z7639,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3418⟩,⟨⟨(R u84 Z1034 84),(R Z6145 u7 7),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1887,(R Z7177 u16 16),Z1887,Z1887⟩,⟨(R u113 Z2718 113),(R (R Z7768 u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z4332⟩,⟨⟨Z1201,Z6642,Z1201,Z1201⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z7321 u16 16),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,Z2879,(R Z5101 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5160 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1299 93),(R (R Z6740 u7 7) u31 31),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2206,(R Z7347 u16 16),Z2206,Z2206⟩,Z2965⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z5612,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R u76 Z1458 76),Z6962,(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u45 (R u38 Z2337 38) 45),(R (R Z7485 u64 64) u128 128),(R u45 (R u38 Z2337 38) 45),(R u45 (R u38 Z2337 38) 45)⟩,Z3167⟩,⟨⟨(R (R Z694 u16 16) u142 142),Z5816,(R (R Z694 u16 16) u142 142),(R (R Z694 u16 16) u142 142)⟩,⟨(R Z1673 u128 128),(R Z7073 u7 7),(R Z1673 u128 128),(R Z1673 u128 128)⟩,⟨(R u113 Z2557 113),Z7673,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3632⟩,⟨⟨Z1101,Z6328,Z1101,Z1101⟩,⟨(R (R Z2017 u47 47) u167 167),Z7228,(R (R Z2017 u47 47) u167 167),(R (R Z2017 u47 47) u167 167)⟩,⟨(R Z2784 u102 102),(R (R Z7829 u64 64) u128 128),(R Z2784 u102 102),(R Z2784 u102 102)⟩,Z4566⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5183 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1321,(R (R Z6873 u64 64) u128 128),Z1321,Z1321⟩,⟨(R u107 Z2239 107),(R (R (R (R Z7376 u16 16) u31 31) u64 64) u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z2990⟩,⟨⟨(R (R (R u8 (R Z377 u7 7) 8) u16 16) u136 136),Z5645,(R (R (R u8 (R Z377 u7 7) 8) u16 16) u136 136),(R (R (R u8 (R Z377 u7 7) 8) u16 16) u136 136)⟩,⟨(R u93 Z1510 93),Z6987,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨Z2479,Z7574,Z2479,Z2479⟩,Z3209⟩,⟨⟨Z908,Z5859,Z908,Z908⟩,⟨(R Z1780 u102 102),(R (R Z7110 u7 7) u31 31),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2645,(R (R Z7696 u64 64) u128 128),Z2645,Z2645⟩,Z3866⟩,⟨⟨Z1124,(R (R Z6492 u64 64) u128 128),Z1124,Z1124⟩,⟨Z2049,Z7261,Z2049,Z2049⟩,⟨Z2834,(R (R Z7851 u64 64) u128 128),Z2834,Z2834⟩,Z4680⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5440,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1343,Z6908,Z1343,Z1343⟩,⟨(R u107 (R u76 Z2275 76) 107),Z7413,(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u76 Z499 76),Z5770,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1538,(R Z7009 u31 31),Z1538,Z1538⟩,⟨(R u113 Z2507 113),(R (R Z7622 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3319⟩,⟨⟨(R u84 Z1022 84),(R Z6070 u31 31),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1853,(R Z7152 u7 7),Z1853,Z1853⟩,⟨(R u84 Z2672 84),Z7739,(R u84 Z2672 84),(R u84 Z2672 84)⟩,(R Z4174 u78 78)⟩,⟨⟨Z1140,Z6574,Z1140,Z1140⟩,⟨(R u8 Z2068 8),(R Z7303 u16 16),(R u8 Z2068 8),(R u8 Z2068 8)⟩,Z2859,Z4724⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5492,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R (R u27 (R Z1383 u11 11) 27) u31 31) u155 155),(R (R (R Z6931 u16 16) u64 64) u128 128),(R (R (R u27 (R Z1383 u11 11) 27) u31 31) u155 155),(R (R (R u27 (R Z1383 u11 11) 27) u31 31) u155 155)⟩,⟨(R u109 Z2320 109),(R (R Z7443 u64 64) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3101 u128 128)⟩,⟨⟨(R u76 Z607 76),Z5786,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u93 Z1602 93),(R Z7044 u7 7),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u49 Z2524 49),(R Z7644 u31 31),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3493⟩,⟨⟨(R u84 Z1038 84),Z6174,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u45 (R u38 Z1892 38) 45),(R Z7186 u16 16),(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,⟨Z2731,Z7782,Z2731,Z2731⟩,Z4356⟩,⟨⟨(R u23 (R u8 Z1209 8) 23),Z6658,(R u23 (R u8 Z1209 8) 23),(R u23 (R u8 Z1209 8) 23)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7327 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R Z2888 u128 128),(R Z5121 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5126 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u8 Z1217 8),Z6690,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R Z2178 u170 170),(R Z7333 u16 16),(R Z2178 u170 170),(R Z2178 u170 170)⟩,Z2893⟩,⟨⟨(R u65 Z239 65),Z5499,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u27 Z1417 27),Z6937,(R u27 Z1417 27),(R u27 Z1417 27)⟩,⟨(R u109 Z2325 109),(R (R Z7452 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u76 Z613 76),Z5800,(R u76 Z613 76),(R u76 Z613 76)⟩,⟨(R (R (R (R Z1648 u16 16) u31 31) u64 64) u160 160),(R (R Z7055 u7 7) u16 16),(R (R (R (R Z1648 u16 16) u31 31) u64 64) u160 160),(R (R (R (R Z1648 u16 16) u31 31) u64 64) u160 160)⟩,⟨(R u49 Z2529 49),Z7653,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3522⟩,⟨⟨(R Z1067 u29 29),Z6218,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨(R u38 Z1955 38),Z7192,(R u38 Z1955 38),(R u38 Z1955 38)⟩,⟨(R u38 Z2754 38),(R (R Z7795 u64 64) u128 128),(R u38 Z2754 38),(R u38 Z2754 38)⟩,Z4448⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5172 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1310,(R Z6767 u16 16),Z1310,Z1310⟩,⟨(R u107 Z2226 107),(R Z7353 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z2976⟩,⟨⟨(R (R Z348 u72 72) u79 79),Z5621,(R (R Z348 u72 72) u79 79),(R (R Z348 u72 72) u79 79)⟩,⟨(R u93 Z1496 93),Z6969,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2361 109),(R (R Z7521 u64 64) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R (R Z3182 u64 64) u190 190)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5845,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7092 u7 7),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2602 113),Z7679,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3756⟩,⟨⟨Z1106,Z6362,Z1106,Z1106⟩,⟨Z2026,Z7238,Z2026,Z2026⟩,⟨Z2795,(R (R Z7836 u64 64) u128 128),Z2795,Z2795⟩,Z4576⟩⟩,⟨⟨⟨Z87,(R Z5188 u78 78),Z87,Z87⟩,⟨Z1326,(R Z6889 u7 7),Z1326,Z1326⟩,⟨(R u43 Z2244 43),(R Z7388 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z2995⟩,⟨⟨(R u65 Z437 65),Z5650,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u93 Z1517 93),Z6994,(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R Z2486 u128 128),Z7592,(R Z2486 u128 128),(R Z2486 u128 128)⟩,(R (R (R (R Z3235 u31 31) u47 47) u64 64) u191 191)⟩,⟨⟨(R u84 Z924 84),Z5865,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u43 Z1793 43),(R Z7125 u7 7),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R Z2654 u20 20),(R (R Z7717 u64 64) u128 128),(R Z2654 u20 20),(R Z2654 u20 20)⟩,(R Z4140 u78 78)⟩,⟨⟨Z1129,(R (R Z6530 u64 64) u128 128),Z1129,Z1129⟩,⟨Z2055,Z7288,Z2055,Z2055⟩,(R Z2839 u87 87),Z4696⟩⟩,⟨⟨⟨(R u76 Z176 76),Z5467,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1350,(R Z6918 u16 16),Z1350,Z1350⟩,⟨(R u45 Z2300 45),Z7423,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R (R Z3073 u64 64) u188 188)⟩,⟨⟨(R u107 (R u76 Z547 76) 107),Z5775,(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨(R u93 Z1546 93),Z7018,(R u93 Z1546 93),(R u93 Z1546 93)⟩,⟨(R u113 Z2512 113),Z7628,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3328⟩,⟨⟨(R u84 Z1027 84),Z6086,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1875,(R (R (R Z7162 u7 7) u64 64) u128 128),Z1875,Z1875⟩,⟨(R u49 Z2682 49),Z7754,(R u49 Z2682 49),(R u49 Z2682 49)⟩,(R Z4184 u78 78)⟩,⟨⟨Z1145,(R Z6602 u31 31),Z1145,Z1145⟩,⟨Z2092,(R Z7309 u16 16),Z2092,Z2092⟩,Z2867,(R Z5093 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5152 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1242,(R (R Z6706 u64 64) u128 128),Z1242,Z1242⟩,⟨Z2199,(R Z7337 u16 16),Z2199,Z2199⟩,(R u113 Z2928 113)⟩,⟨⟨(R u8 Z258 8),Z5503,(R u8 Z258 8),(R u8 Z258 8)⟩,⟨(R u84 Z1450 84),Z6944,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2330 45),(R (R Z7460 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u76 Z617 76),Z5808,(R u76 Z617 76),(R u76 Z617 76)⟩,⟨Z1656,(R (R Z7061 u7 7) u16 16),Z1656,Z1656⟩,⟨(R u113 Z2550 113),(R (R Z7659 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3560⟩,⟨⟨(R Z1091 u87 87),(R (R Z6230 u64 64) u128 128),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R (R u38 Z1964 38) u166 166),Z7200,(R (R u38 Z1964 38) u166 166),(R (R u38 Z1964 38) u166 166)⟩,⟨Z2771,(R (R (R Z7811 u31 31) u64 64) u128 128),Z2771,Z2771⟩,Z4462⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5176 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1314,(R (R (R Z6778 u16 16) u64 64) u128 128),Z1314,Z1314⟩,⟨(R u107 Z2230 107),(R Z7360 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z2983⟩,⟨⟨(R (R Z352 u79 79) u87 87),Z5636,(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,⟨(R u93 Z1500 93),Z6973,(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7547,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3201⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5850,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u38 Z1742 38),(R Z7101 u7 7),(R u38 Z1742 38),(R u38 Z1742 38)⟩,⟨(R u113 Z2612 113),(R (R Z7684 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3794⟩,⟨⟨Z1110,Z6394,Z1110,Z1110⟩,⟨Z2038,Z7246,Z2038,Z2038⟩,⟨Z2815,(R (R Z7841 u64 64) u128 128),Z2815,Z2815⟩,Z4584⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5192 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1336,(R Z6897 u7 7),Z1336,Z1336⟩,⟨(R u43 Z2250 43),(R Z7393 u16 16),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z2999⟩,⟨⟨Z459,Z5756,Z459,Z459⟩,⟨Z1531,(R (R Z7000 u64 64) u128 128),Z1531,Z1531⟩,⟨(R u49 Z2495 49),Z7601,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3255⟩,⟨⟨(R (R Z988 u87 87) u91 91),Z5869,(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨(R u107 Z1827 107),(R (R (R Z7136 u7 7) u64 64) u128 128),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u84 Z2663 84),(R (R Z7726 u64 64) u128 128),(R u84 Z2663 84),(R u84 Z2663 84)⟩,(R Z4156 u78 78)⟩,⟨⟨Z1133,Z6542,Z1133,Z1133⟩,⟨(R u38 Z2060 38),(R Z7294 u16 16),(R u38 Z2060 38),(R u38 Z2060 38)⟩,Z2844,Z4702⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),Z5471,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨Z1354,(R Z6922 u16 16),Z1354,Z1354⟩,⟨(R u45 Z2311 45),Z7432,(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R (R Z3078 u64 64) u188 188)⟩,⟨⟨(R u76 Z596 76),Z5779,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u93 Z1552 93),(R (R Z7026 u64 64) u128 128),(R u93 Z1552 93),(R u93 Z1552 93)⟩,⟨(R u113 Z2516 113),Z7633,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3359⟩,⟨⟨(R u84 Z1031 84),(R (R Z6108 u7 7) u16 16),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1884,(R Z7174 u16 16),Z1884,Z1884⟩,⟨(R u113 Z2712 113),Z7764,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z4329⟩,⟨⟨(R u23 Z1152 23),Z6630,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R (R Z2099 u72 72) u102 102),(R Z7318 u16 16),(R (R Z2099 u72 72) u102 102),(R (R Z2099 u72 72) u102 102)⟩,Z2873,(R Z5098 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5156 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1279 u29 29),(R (R Z6730 u64 64) u128 128),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨Z2203,(R Z7341 u16 16),Z2203,Z2203⟩,Z2958⟩,⟨⟨(R u38 Z267 38),Z5608,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u76 Z1455 76),Z6959,(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u45 (R u38 Z2334 38) 45),(R (R Z7478 u64 64) u128 128),(R u45 (R u38 Z2334 38) 45),(R u45 (R u38 Z2334 38) 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5812,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1663,(R (R Z7066 u7 7) u16 16),Z1663,Z1663⟩,⟨(R u113 Z2554 113),Z7667,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3601⟩,⟨⟨Z1098,Z6294,Z1098,Z1098⟩,⟨(R (R u38 Z1968 38) u166 166),Z7223,(R (R u38 Z1968 38) u166 166),(R (R u38 Z1968 38) u166 166)⟩,⟨(R Z2781 u102 102),Z7819,(R Z2781 u102 102),(R Z2781 u102 102)⟩,Z4554⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5180 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1318,(R (R Z6855 u64 64) u128 128),Z1318,Z1318⟩,⟨(R u107 Z2236 107),(R Z7366 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z2987⟩,⟨⟨(R u8 Z372 8),Z5642,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u93 Z1506 93),Z6980,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R (R (R (R Z2459 u16 16) u47 47) u64 64) u176 176),Z7567,(R (R (R (R Z2459 u16 16) u47 47) u64 64) u176 176),(R (R (R (R Z2459 u16 16) u47 47) u64 64) u176 176)⟩,(R Z3206 u128 128)⟩,⟨⟨(R Z905 u20 20),Z5856,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1777,(R Z7107 u7 7),Z1777,Z1777⟩,⟨(R u113 Z2617 113),Z7691,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3843⟩,⟨⟨Z1114,Z6470,Z1114,Z1114⟩,⟨Z2046,Z7253,Z2046,Z2046⟩,⟨Z2821,(R (R Z7847 u64 64) u128 128),Z2821,Z2821⟩,Z4620⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5437,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1340,Z6905,Z1340,Z1340⟩,⟨(R u107 (R u76 Z2272 76) 107),(R (R Z7410 u64 64) u128 128),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,(R u107 Z3028 107)⟩,⟨⟨(R Z483 u12 12),Z5760,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1535,Z7005,Z1535,Z1535⟩,⟨(R u49 Z2502 49),(R (R Z7617 u64 64) u128 128),(R u49 Z2502 49),(R u49 Z2502 49)⟩,(R Z3262 u128 128)⟩,⟨⟨(R u84 Z1019 84),(R Z6030 u7 7),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1837,(R (R Z7146 u7 7) u31 31),Z1837,Z1837⟩,⟨(R u84 Z2669 84),(R (R Z7732 u64 64) u128 128),(R u84 Z2669 84),(R u84 Z2669 84)⟩,(R Z4168 u78 78)⟩,⟨⟨Z1137,Z6562,Z1137,Z1137⟩,⟨(R u38 (R u8 Z2064 8) 38),(R Z7298 u16 16),(R u38 (R u8 Z2064 8) 38),(R u38 (R u8 Z2064 8) 38)⟩,Z2852,Z4712⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5479,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1358,(R Z6926 u16 16),Z1358,Z1358⟩,⟨(R u109 Z2315 109),Z7438,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3094⟩,⟨⟨(R u76 Z604 76),Z5783,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1560,(R (R Z7033 u64 64) u128 128),Z1560,Z1560⟩,⟨(R u113 Z2520 113),Z7641,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3488⟩,⟨⟨(R u84 Z1035 84),(R Z6154 u7 7),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1888,(R Z7178 u16 16),Z1888,Z1888⟩,⟨(R u113 Z2719 113),(R (R (R Z7775 u31 31) u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z4349⟩,⟨⟨(R u23 Z1203 23),Z6646,(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7322 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2882,(R Z5117 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5161 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1304 u91 91),(R Z6742 u7 7),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u43 Z2212 43),(R Z7348 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2968⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),Z5613,(R (R (R Z297 u72 72) u78 78) u102 102),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨(R u84 (R u76 Z1459 76) 84),(R Z6963 u31 31),(R u84 (R u76 Z1459 76) 84),(R u84 (R u76 Z1459 76) 84)⟩,⟨(R u45 (R u38 Z2338 38) 45),(R (R Z7487 u64 64) u128 128),(R u45 (R u38 Z2338 38) 45),(R u45 (R u38 Z2338 38) 45)⟩,Z3176⟩,⟨⟨(R (R Z695 u16 16) u142 142),Z5838,(R (R Z695 u16 16) u142 142),(R (R Z695 u16 16) u142 142)⟩,⟨(R Z1674 u128 128),(R Z7078 u7 7),(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R u113 Z2558 113),Z7674,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3633⟩,⟨⟨Z1102,Z6334,Z1102,Z1102⟩,⟨(R (R (R Z2018 u7 7) u47 47) u167 167),Z7229,(R (R (R Z2018 u7 7) u47 47) u167 167),(R (R (R Z2018 u7 7) u47 47) u167 167)⟩,⟨(R Z2785 u102 102),(R (R Z7831 u64 64) u128 128),(R Z2785 u102 102),(R Z2785 u102 102)⟩,Z4568⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5184 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1322,(R (R Z6880 u64 64) u128 128),Z1322,Z1322⟩,⟨(R u107 Z2240 107),(R Z7377 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z2991⟩,⟨⟨(R (R (R u8 (R Z378 u7 7) 8) u16 16) u136 136),Z5646,(R (R (R u8 (R Z378 u7 7) 8) u16 16) u136 136),(R (R (R u8 (R Z378 u7 7) 8) u16 16) u136 136)⟩,⟨(R u93 Z1513 93),Z6988,(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R Z2482 u128 128),(R (R Z7577 u64 64) u128 128),(R Z2482 u128 128),(R Z2482 u128 128)⟩,(R Z3210 u128 128)⟩,⟨⟨(R u84 Z920 84),Z5860,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1781,(R Z7112 u7 7),Z1781,Z1781⟩,⟨(R Z2650 u20 20),Z7703,(R Z2650 u20 20),(R Z2650 u20 20)⟩,Z3868⟩,⟨⟨Z1125,Z6506,Z1125,Z1125⟩,⟨(R u38 Z2050 38),Z7263,(R u38 Z2050 38),(R u38 Z2050 38)⟩,⟨(R Z2835 u87 87),(R (R Z7852 u64 64) u128 128),(R Z2835 u87 87),(R Z2835 u87 87)⟩,Z4684⟩⟩,⟨⟨⟨Z139,Z5441,Z139,Z139⟩,⟨Z1344,Z6913,Z1344,Z1344⟩,⟨(R u107 Z2276 107),Z7414,(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u76 Z500 76),Z5771,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1539,(R Z7010 u31 31),Z1539,Z1539⟩,⟨(R u113 Z2508 113),Z7623,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3321⟩,⟨⟨(R u84 Z1023 84),(R Z6072 u31 31),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R Z1858 u164 164),(R (R (R Z7157 u7 7) u64 64) u128 128),(R Z1858 u164 164),(R Z1858 u164 164)⟩,⟨(R u84 Z2673 84),(R (R Z7740 u64 64) u128 128),(R u84 Z2673 84),(R u84 Z2673 84)⟩,(R Z4176 u78 78)⟩,⟨⟨Z1141,Z6586,Z1141,Z1141⟩,⟨(R u8 Z2069 8),(R Z7305 u16 16),(R u8 Z2069 8),(R u8 Z2069 8)⟩,(R Z2863 u184 184),Z4728⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5494,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R (R u27 (R Z1385 u11 11) 27) u31 31) u155 155),Z6933,(R (R (R u27 (R Z1385 u11 11) 27) u31 31) u155 155),(R (R (R u27 (R Z1385 u11 11) 27) u31 31) u155 155)⟩,⟨(R u109 Z2321 109),Z7444,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3102⟩,⟨⟨(R u76 Z608 76),Z5787,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R (R (R Z1623 u79 79) u87 87) u91 91),(R (R Z7045 u7 7) u31 31),(R (R (R Z1623 u79 79) u87 87) u91 91),(R (R (R Z1623 u79 79) u87 87) u91 91)⟩,⟨(R u49 Z2525 49),Z7647,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3495⟩,⟨⟨(R u84 Z1039 84),Z6178,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u109 Z1930 109),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2734,(R (R Z7786 u64 64) u128 128),Z2734,Z2734⟩,Z4359⟩,⟨⟨(R u23 Z1210 23),(R (R Z6670 u64 64) u128 128),(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨Z2155,(R Z7328 u16 16),Z2155,Z2155⟩,Z2889,(R Z5122 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z5148 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u8 Z1221 8),(R (R Z6698 u64 64) u128 128),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2195,(R Z7334 u16 16),Z2195,Z2195⟩,(R u49 Z2902 49)⟩,⟨⟨Z244,Z5500,Z244,Z244⟩,⟨(R u27 Z1420 27),(R Z6938 u31 31),(R u27 Z1420 27),(R u27 Z1420 27)⟩,⟨(R u109 Z2326 109),Z7455,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u109 Z3134 109)⟩,⟨⟨(R u76 Z614 76),Z5802,(R u76 Z614 76),(R u76 Z614 76)⟩,⟨(R (R (R (R Z1649 u16 16) u31 31) u64 64) u160 160),(R (R Z7056 u7 7) u16 16),(R (R (R (R Z1649 u16 16) u31 31) u64 64) u160 160),(R (R (R (R Z1649 u16 16) u31 31) u64 64) u160 160)⟩,⟨(R u49 Z2531 49),Z7654,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3553⟩,⟨⟨(R u93 Z1076 93),Z6220,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u38 Z1956 38),Z7193,(R u38 Z1956 38),(R u38 Z1956 38)⟩,⟨Z2762,(R (R Z7796 u64 64) u128 128),Z2762,Z2762⟩,Z4450⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5173 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1311,(R (R Z6771 u16 16) u31 31),Z1311,Z1311⟩,⟨(R u107 Z2227 107),(R (R Z7354 u16 16) u31 31),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z2978⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z5622,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R u93 Z1497 93),(R (R Z6970 u64 64) u128 128),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2381 u78 78) u102 102),(R (R Z7530 u64 64) u128 128),(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,(R (R Z3184 u64 64) u190 190)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5846,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7095 u7 7),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2603 113),(R (R Z7681 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3765⟩,⟨⟨Z1107,Z6366,Z1107,Z1107⟩,⟨Z2028,Z7239,Z2028,Z2028⟩,⟨(R u23 Z2796 23),Z7837,(R u23 Z2796 23),(R u23 Z2796 23)⟩,Z4578⟩⟩,⟨⟨⟨Z88,(R Z5189 u78 78),Z88,Z88⟩,⟨Z1327,(R Z6892 u7 7),Z1327,Z1327⟩,⟨(R u43 Z2245 43),(R Z7389 u16 16),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z2996⟩,⟨⟨(R u65 Z440 65),Z5652,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1518 93),Z6996,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u49 Z2490 49),Z7593,(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R (R (R (R Z3236 u31 31) u47 47) u64 64) u191 191)⟩,⟨⟨Z934,Z5866,Z934,Z934⟩,⟨(R u107 Z1815 107),(R (R (R Z7127 u7 7) u64 64) u128 128),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2659,Z7718,Z2659,Z2659⟩,(R Z4150 u78 78)⟩,⟨⟨Z1130,(R (R Z6532 u64 64) u128 128),Z1130,Z1130⟩,⟨(R u8 Z2056 8),(R (R Z7289 u64 64) u128 128),(R u8 Z2056 8),(R u8 Z2056 8)⟩,Z2840,Z4698⟩⟩,⟨⟨⟨(R u84 Z177 84),Z5468,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1351,(R Z6919 u16 16),Z1351,Z1351⟩,⟨(R u45 Z2306 45),Z7424,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R (R Z3074 u64 64) u188 188)⟩,⟨⟨(R u76 Z592 76),Z5776,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u93 Z1547 93),(R (R Z7021 u64 64) u128 128),(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u113 Z2513 113),(R (R Z7629 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3351⟩,⟨⟨(R u84 Z1028 84),(R (R Z6098 u64 64) u128 128),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1876,(R (R (R Z7169 u7 7) u64 64) u128 128),Z1876,Z1876⟩,⟨(R u49 Z2688 49),Z7757,(R u49 Z2688 49),(R u49 Z2688 49)⟩,(R Z4188 u78 78)⟩,⟨⟨Z1146,(R Z6606 u31 31),Z1146,Z1146⟩,⟨(R Z2096 u102 102),(R Z7310 u16 16),(R Z2096 u102 102),(R Z2096 u102 102)⟩,Z2869,(R Z5095 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5153 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1245 84),(R Z6713 u7 7),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z2200,(R Z7338 u16 16),Z2200,Z2200⟩,(R u113 Z2934 113)⟩,⟨⟨(R u8 Z261 8),Z5504,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u76 Z1451 76),(R (R Z6945 u64 64) u128 128),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u45 (R u38 Z2331 38) 45),(R (R (R Z7467 u31 31) u64 64) u128 128),(R u45 (R u38 Z2331 38) 45),(R u45 (R u38 Z2331 38) 45)⟩,(R u109 Z3143 109)⟩,⟨⟨Z618,Z5809,Z618,Z618⟩,⟨Z1657,(R (R Z7062 u7 7) u16 16),Z1657,Z1657⟩,⟨(R u113 Z2551 113),(R Z7661 u31 31),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3561⟩,⟨⟨Z1095,(R (R Z6232 u64 64) u128 128),Z1095,Z1095⟩,⟨(R (R u38 Z1965 38) u166 166),(R (R Z7201 u64 64) u128 128),(R (R u38 Z1965 38) u166 166),(R (R u38 Z1965 38) u166 166)⟩,⟨Z2773,(R (R (R Z7814 u31 31) u64 64) u128 128),Z2773,Z2773⟩,Z4464⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5177 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1315,(R (R Z6817 u64 64) u128 128),Z1315,Z1315⟩,⟨(R u107 Z2232 107),(R (R (R Z7361 u16 16) u64 64) u128 128),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z2984⟩,⟨⟨(R u8 Z365 8),Z5638,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u93 Z1501 93),(R Z6974 u31 31),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨Z2435,(R (R Z7556 u64 64) u128 128),Z2435,Z2435⟩,Z3202⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5853,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1755,(R Z7103 u7 7),Z1755,Z1755⟩,⟨(R u113 Z2613 113),(R (R Z7686 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3799⟩,⟨⟨Z1111,(R (R Z6398 u64 64) u128 128),Z1111,Z1111⟩,⟨Z2041,(R (R Z7247 u64 64) u128 128),Z2041,Z2041⟩,⟨Z2816,(R (R Z7842 u64 64) u128 128),Z2816,Z2816⟩,Z4588⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5433,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1337,(R Z6898 u7 7),Z1337,Z1337⟩,⟨(R u107 Z2269 107),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u43 Z3005 43)⟩,⟨⟨Z466,Z5757,Z466,Z466⟩,⟨Z1532,(R Z7001 u31 31),Z1532,Z1532⟩,⟨(R u49 Z2496 49),(R (R Z7604 u64 64) u128 128),(R u49 Z2496 49),(R u49 Z2496 49)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u84 Z1016 84),Z5870,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u107 Z1828 107),(R Z7141 u7 7),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u84 Z2664 84),Z7728,(R u84 Z2664 84),(R u84 Z2664 84)⟩,(R Z4162 u78 78)⟩,⟨⟨Z1134,Z6546,Z1134,Z1134⟩,⟨(R u38 Z2061 38),(R Z7295 u16 16),(R u38 Z2061 38),(R u38 Z2061 38)⟩,Z2846,Z4703⟩⟩,⟨⟨⟨Z194,Z5472,Z194,Z194⟩,⟨Z1355,(R Z6923 u16 16),Z1355,Z1355⟩,⟨(R (R (R u45 Z2312 45) u47 47) u173 173),(R (R Z7433 u64 64) u128 128),(R (R (R u45 Z2312 45) u47 47) u173 173),(R (R (R u45 Z2312 45) u47 47) u173 173)⟩,Z3080⟩,⟨⟨(R u76 Z597 76),Z5780,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u93 Z1554 93),Z7027,(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u113 Z2517 113),Z7634,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3412⟩,⟨⟨(R u84 Z1032 84),(R Z6110 u7 7),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1885,(R Z7175 u16 16),Z1885,Z1885⟩,⟨(R u113 Z2713 113),(R (R Z7765 u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z4330⟩,⟨⟨(R u23 Z1155 23),Z6634,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R (R Z2101 u72 72) u102 102),(R (R (R Z7319 u16 16) u64 64) u128 128),(R (R Z2101 u72 72) u102 102),(R (R Z2101 u72 72) u102 102)⟩,Z2876,(R Z5099 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5158 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1286 93),(R (R Z6732 u7 7) u16 16),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2204,(R (R (R Z7342 u16 16) u64 64) u128 128),Z2204,Z2204⟩,Z2959⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z5610,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u84 (R u76 Z1456 76) 84),Z6960,(R u84 (R u76 Z1456 76) 84),(R u84 (R u76 Z1456 76) 84)⟩,⟨(R u45 Z2335 45),(R (R Z7482 u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z688,Z5814,Z688,Z688⟩,⟨Z1665,(R (R (R (R Z7067 u7 7) u16 16) u64 64) u128 128),Z1665,Z1665⟩,⟨(R u113 Z2555 113),Z7669,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3602⟩,⟨⟨Z1099,Z6310,Z1099,Z1099⟩,⟨(R (R u38 Z1969 38) u166 166),(R (R Z7226 u64 64) u128 128),(R (R u38 Z1969 38) u166 166),(R (R u38 Z1969 38) u166 166)⟩,⟨Z2782,(R (R Z7822 u64 64) u128 128),Z2782,Z2782⟩,Z4556⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5181 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1319,(R (R Z6868 u64 64) u128 128),Z1319,Z1319⟩,⟨(R u107 Z2237 107),(R Z7368 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z2988⟩,⟨⟨(R (R (R u8 (R Z374 u7 7) 8) u16 16) u136 136),Z5643,(R (R (R u8 (R Z374 u7 7) 8) u16 16) u136 136),(R (R (R u8 (R Z374 u7 7) 8) u16 16) u136 136)⟩,⟨(R u93 Z1507 93),(R (R Z6981 u64 64) u128 128),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R (R (R (R Z2460 u16 16) u47 47) u64 64) u176 176),Z7568,(R (R (R (R Z2460 u16 16) u47 47) u64 64) u176 176),(R (R (R (R Z2460 u16 16) u47 47) u64 64) u176 176)⟩,(R Z3207 u128 128)⟩,⟨⟨(R Z906 u20 20),Z5857,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1778 u102 102),(R Z7108 u7 7),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨Z2626,Z7693,Z2626,Z2626⟩,Z3848⟩,⟨⟨Z1115,Z6478,Z1115,Z1115⟩,⟨Z2047,Z7255,Z2047,Z2047⟩,⟨Z2827,(R (R Z7848 u64 64) u128 128),Z2827,Z2827⟩,Z4674⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5438,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1341,Z6906,Z1341,Z1341⟩,⟨(R u107 Z2273 107),Z7411,(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u107 Z3031 107)⟩,⟨⟨(R u76 Z488 76),Z5768,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1536,Z7007,Z1536,Z1536⟩,⟨(R u49 Z2505 49),Z7618,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3263⟩,⟨⟨(R u84 Z1020 84),Z6054,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1840,(R (R Z7149 u7 7) u31 31),Z1840,Z1840⟩,⟨(R u84 Z2670 84),Z7734,(R u84 Z2670 84),(R u84 Z2670 84)⟩,(R Z4170 u78 78)⟩,⟨⟨Z1138,(R (R Z6566 u64 64) u128 128),Z1138,Z1138⟩,⟨(R u38 (R u8 Z2065 8) 38),(R Z7300 u16 16),(R u38 (R u8 Z2065 8) 38),(R u38 (R u8 Z2065 8) 38)⟩,Z2853,Z4716⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5489,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1359,(R Z6927 u16 16),Z1359,Z1359⟩,⟨(R u109 Z2316 109),Z7440,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3099 u128 128)⟩,⟨⟨(R u76 Z605 76),Z5784,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1563,(R (R Z7035 u64 64) u128 128),Z1563,Z1563⟩,⟨(R u113 Z2521 113),(R (R Z7642 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3489⟩,⟨⟨(R u84 Z1036 84),(R (R (R Z6166 u7 7) u64 64) u128 128),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1889,(R Z7179 u16 16),Z1889,Z1889⟩,⟨(R u113 Z2720 113),Z7778,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z4351⟩,⟨⟨(R u23 (R u8 Z1204 8) 23),(R (R Z6650 u64 64) u128 128),(R u23 (R u8 Z1204 8) 23),(R u23 (R u8 Z1204 8) 23)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7323 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2885,(R Z5118 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5162 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1307,(R (R (R Z6747 u7 7) u64 64) u128 128),Z1307,Z1307⟩,⟨(R u43 Z2213 43),(R Z7349 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2971⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z5614,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R u93 Z1493 93),Z6965,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2339 45),(R (R Z7488 u64 64) u128 128),(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R (R Z3179 u64 64) u190 190)⟩,⟨⟨(R u76 Z822 76),Z5839,(R u76 Z822 76),(R u76 Z822 76)⟩,⟨(R Z1676 u128 128),(R (R (R Z7081 u7 7) u64 64) u128 128),(R Z1676 u128 128),(R Z1676 u128 128)⟩,⟨(R u49 Z2576 49),Z7675,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3637⟩,⟨⟨Z1103,Z6338,Z1103,Z1103⟩,⟨(R (R (R Z2020 u7 7) u47 47) u167 167),Z7234,(R (R (R Z2020 u7 7) u47 47) u167 167),(R (R (R Z2020 u7 7) u47 47) u167 167)⟩,⟨(R Z2786 u102 102),(R (R Z7832 u64 64) u128 128),(R Z2786 u102 102),(R Z2786 u102 102)⟩,Z4570⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5185 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1323,(R (R Z6882 u64 64) u128 128),Z1323,Z1323⟩,⟨(R u107 Z2241 107),(R Z7379 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z2992⟩,⟨⟨(R u1 Z414 1),Z5647,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1514 93),Z6990,(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨Z2483,Z7583,Z2483,Z2483⟩,Z3211⟩,⟨⟨(R u84 Z921 84),Z5862,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R Z1782 u102 102),(R Z7115 u7 7),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R Z2651 u20 20),(R (R Z7704 u64 64) u128 128),(R Z2651 u20 20),(R Z2651 u20 20)⟩,(R Z4130 u78 78)⟩,⟨⟨Z1126,Z6510,Z1126,Z1126⟩,⟨(R u38 Z2051 38),(R (R Z7264 u64 64) u128 128),(R u38 Z2051 38),(R u38 Z2051 38)⟩,(R Z2836 u87 87),Z4686⟩⟩,⟨⟨⟨Z141,Z5442,Z141,Z141⟩,⟨Z1346,Z6915,Z1346,Z1346⟩,⟨(R u107 (R u76 Z2277 76) 107),Z7417,(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,(R Z3047 u91 91)⟩,⟨⟨(R u76 Z501 76),Z5772,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R Z1540 u29 29),(R Z7012 u31 31),(R Z1540 u29 29),(R Z1540 u29 29)⟩,⟨(R u113 Z2509 113),Z7624,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3324⟩,⟨⟨(R u84 Z1024 84),Z6074,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1864,(R Z7158 u7 7),Z1864,Z1864⟩,⟨(R u84 Z2674 84),(R (R (R Z7747 u31 31) u64 64) u128 128),(R u84 Z2674 84),(R u84 Z2674 84)⟩,(R Z4178 u78 78)⟩,⟨⟨Z1142,Z6590,Z1142,Z1142⟩,⟨Z2080,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2080,Z2080⟩,(R (R Z2864 u64 64) u184 184),Z4732⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5495,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R (R u27 (R Z1386 u11 11) 27) u31 31) u155 155),Z6934,(R (R (R u27 (R Z1386 u11 11) 27) u31 31) u155 155),(R (R (R u27 (R Z1386 u11 11) 27) u31 31) u155 155)⟩,⟨(R u109 Z2322 109),Z7447,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3103 u128 128)⟩,⟨⟨(R u76 Z609 76),Z5788,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1625,(R (R (R Z7052 u7 7) u64 64) u128 128),Z1625,Z1625⟩,⟨(R u49 Z2526 49),Z7648,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3496⟩,⟨⟨(R u84 Z1040 84),Z6194,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u109 Z1931 109),Z7189,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u38 Z2748 38),(R (R Z7790 u64 64) u128 128),(R u38 Z2748 38),(R u38 Z2748 38)⟩,Z4364⟩,⟨⟨(R u23 (R u8 Z1211 8) 23),Z6674,(R u23 (R u8 Z1211 8) 23),(R u23 (R u8 Z1211 8) 23)⟩,⟨Z2175,(R Z7330 u16 16),Z2175,Z2175⟩,(R Z2890 u128 128),(R Z5123 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26779 ok26779)
