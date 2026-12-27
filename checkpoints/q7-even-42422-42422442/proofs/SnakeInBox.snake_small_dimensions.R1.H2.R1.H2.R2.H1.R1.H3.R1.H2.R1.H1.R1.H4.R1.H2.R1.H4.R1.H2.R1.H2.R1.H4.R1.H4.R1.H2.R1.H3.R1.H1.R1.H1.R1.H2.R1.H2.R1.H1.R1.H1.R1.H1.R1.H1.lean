import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s39301 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326221) (lf 1044957720505810986) (lf 57349)) (node (lf 10671579283) (lf 13826023502) (lf 114361960628286) (lf 10671579283)) (node (lf 12953567392) (lf 1008893184392282140) (lf 12953567392) (lf 12953567392)) (node (lf 106994141370981130044981282) (lf 105565599039546) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 79791760605864921497911300) (lf 3408193) (lf 8560036922513145774088) (lf 79791760605864921497911300)) (node (lf 8412490009117514285188) (lf 131954281570368) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1663051) (lf 1144037459110920220) (lf 1663051) (lf 1663051)) (node (lf 15638241449) (lf 9371873829932193398836) (lf 15638241449) (lf 15638241449))) (node (node (lf 918828891648401546) (lf 3449251) (lf 1098966279941685268) (lf 918828891648401546)) (node (lf 26941055131661) (lf 98965710602256) (lf 26941055131661) (lf 26941055131661)) (node (lf 8781650092016033906830) (lf 1080973872335487006) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1144046262788341966) (lf 8265069192104676802624) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 12013756563) (lf 107215269134364) (lf 114360215797796) (lf 12013756563)) (node (lf 134152566751380) (lf 7379454317788934766616) (lf 134152566751380) (lf 134152566751380)) (node (lf 581655) (lf 1080980470076440616) (lf 581655) (lf 581655)) (node (lf 17114833147) (lf 122606285062156) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 1597579) (lf 3391773) (lf 122608297689144) (lf 1597579)) (node (lf 88521357615247) (lf 100067639058484) (lf 134156391448686) (lf 88521357615247)) (node (lf 112713432342661) (lf 810742494416699420) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315726437) (lf 112163608428616) (lf 7315726437) (lf 7315726437))) (node (node (lf 110511187435657) (lf 3244363) (lf 130851011411976) (lf 110511187435657)) (node (lf 1035927981061849222) (lf 1135023667417153620) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 59928820162629) (lf 94568603549726) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726059) (lf 900825490804768832) (lf 15906726059) (lf 15906726059))) (node (node (lf 113810124972175) (lf 107213658325027) (lf 129752305074196) (lf 113810124972175)) (node (lf 129753983303820) (lf 864791193677463568) (lf 129753983303820) (lf 129753983303820)) (node (lf 123709085573321) (lf 1144046257351671838) (lf 123709085573321) (lf 123709085573321)) (node (lf 16443662515) (lf 9298167929425630068808) (lf 16443662515) (lf 16443662515))) (node (node (lf 117108257235077) (lf 810734798842003486) (lf 127554489745446) (lf 117108257235077)) (node (lf 35737953443865) (lf 112160387203096) (lf 35737953443865) (lf 35737953443865)) (node (lf 6510288921) (lf 139649520484396) (lf 6510288921) (lf 6510288921)) (node (lf 16980599021) (lf 1004396185324437524) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 11074084997) (lf 3211559) (lf 15973736558) (lf 11074084997)) (node (lf 106113677861009) (lf 105565330628672) (lf 106113677861009) (lf 106113677861009)) (node (lf 15503794375) (lf 15033171996) (lf 15503794375) (lf 15503794375)) (node (lf 15906676901) (lf 16107864148) (lf 15906676901) (lf 15906676901))) (node (node (lf 10403029131) (lf 3440993) (lf 936825693676109836) (lf 10403029131)) (node (lf 57728185999397) (lf 6198790635077291409424) (lf 57728185999397) (lf 57728185999397)) (node (lf 130306960662733) (lf 123155906297886) (lf 130306960662733) (lf 130306960662733)) (node (lf 130307900154029) (lf 1144052856032051324) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 26939175837705) (lf 711652306357305368) (lf 10737877040) (lf 26939175837705)) (node (lf 102816619602099) (lf 9371954874934276915216) (lf 102816619602099) (lf 102816619602099)) (node (lf 8855446076609906966672) (lf 8264952085320225423400) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16980549875) (lf 9298167936022699835476) (lf 16980549875) (lf 16980549875))) (node (node (lf 10268893319) (lf 1144021518340046878) (lf 11945787440) (lf 10268893319)) (node (lf 102816351084699) (lf 1144014371111813144) (lf 102816351084699) (lf 102816351084699)) (node (lf 1728667) (lf 1080973873275011116) (lf 1728667) (lf 1728667)) (node (lf 17114833089) (lf 14966587448) (lf 17114833089) (lf 17114833089)))) (node (node (node (lf 13355786375) (lf 3195187) (lf 639585917098639368) (lf 13355786375)) (node (lf 1351717) (lf 139650191876222) (lf 1351717) (lf 1351717)) (node (lf 99135754527527676485877768) (lf 1008908577555300380) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 9076870068535266164902) (lf 8264979113515059462196) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 80999653353768227677749252) (lf 3342697) (lf 9529851918) (lf 80999653353768227677749252)) (node (lf 1400875) (lf 819742003263946768) (lf 1400875) (lf 1400875)) (node (lf 61028197523471) (lf 927841589400289310) (lf 61028197523471) (lf 61028197523471)) (node (lf 69826438324303) (lf 9298113878533520130106) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 114909770817677) (lf 131954482806808) (lf 747687701318516772) (lf 114909770817677)) (node (lf 64325255864371) (lf 1143997876691763224) (lf 64325255864371) (lf 64325255864371)) (node (lf 121510330671253) (lf 7600923341861002149928) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023655) (lf 116007603929096) (lf 2023655) (lf 2023655))) (node (node (lf 88520954929301) (lf 12080930868) (lf 1044949469739221040) (lf 88520954929301)) (node (lf 105015911309471) (lf 1080977170467766296) (lf 105015911309471) (lf 105015911309471)) (node (lf 1843423) (lf 112162266251316) (lf 1843423) (lf 1843423)) (node (lf 3227907) (lf 1004407181514620964) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293455) (lf 14965735472) (lf 77978150488493595035746308)) (node (lf 12550627467) (lf 15033720928) (lf 114362363281476) (lf 12550627467)) (node (lf 1614019) (lf 11274616860) (lf 1614019) (lf 1614019)) (node (lf 1876163) (lf 123157785346106) (lf 1876163) (lf 1876163))) (node (node (lf 84122371432583) (lf 3522881) (lf 9127198728) (lf 84122371432583)) (node (lf 1324080283297005574) (lf 1144019866924638272) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 13893214411) (lf 92369580261406) (lf 13893214411) (lf 13893214411)) (node (lf 15638012073) (lf 9298167918430513791028) (lf 15638012073) (lf 15638012073))) (node (node (lf 43431850270727) (lf 3391869) (lf 765693304271880212) (lf 43431850270727)) (node (lf 59926403964941) (lf 109960827043856) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535523155985) (lf 9298077834343338311710) (lf 44535523155985) (lf 44535523155985)) (node (lf 132507192107217) (lf 9371900858127027437632) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 46731190509587) (lf 116561319460892) (lf 93469628776486) (lf 46731190509587)) (node (lf 105015642841255) (lf 9297915701458217795608) (lf 105015642841255) (lf 105015642841255)) (node (lf 1728663) (lf 9371954888128416448552) (lf 1728663) (lf 1728663)) (node (lf 17114816755) (lf 950373879980359692) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 872488965) (lf 3522845) (lf 130856044576824) (lf 872488965)) (node (lf 105014032031887) (lf 918841538447507508) (lf 105014032031887) (lf 105014032031887)) (node (lf 117111747289221) (lf 927836086473162780) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852630117) (lf 138551887888456) (lf 7852630117) (lf 7852630117))) (node (node (lf 7379382255801213173892) (lf 3359055) (lf 7674485122781442850828) (lf 7379382255801213173892)) (node (lf 22542605918217) (lf 1135030259721961507) (lf 22542605918217) (lf 22542605918217)) (node (lf 12249124497688531386436) (lf 7822194193255813709854) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16846250155) (lf 1144019870683217984) (lf 16846250155) (lf 16846250155))) (node (node (lf 7600770206283894702214) (lf 13087408144) (lf 90170691289124) (lf 7600770206283894702214)) (node (lf 26941055115281) (lf 9297996761853464100880) (lf 26941055115281) (lf 26941055115281)) (node (lf 132505178595473) (lf 12215189544) (lf 132505178595473) (lf 132505178595473)) (node (lf 9224480056519836713138) (lf 1080977173957427276) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 954846693886673028) (lf 100066161877022) (lf 9002812842170206535722) (lf 954846693886673028)) (node (lf 1531963) (lf 138548666662936) (lf 1531963) (lf 1531963)) (node (lf 1007643) (lf 7527082324569524437036) (lf 1007643) (lf 1007643)) (node (lf 2089087) (lf 950363984912433172) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13221601413) (lf 3326247) (lf 1044951124778221630) (lf 13221601413)) (node (lf 1008894837821472912) (lf 112162401181772) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 15503777927) (lf 100067638149148) (lf 15503777927) (lf 15503777927)) (node (lf 1892455) (lf 138553498501216) (lf 1892455) (lf 1892455))) (node (node (lf 11476787339) (lf 3539297) (lf 114358605185036) (lf 11476787339)) (node (lf 57727649128457) (lf 1080947483116503056) (lf 57727649128457) (lf 57727649128457)) (node (lf 121509793800333) (lf 819754098831556638) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057627309) (lf 9298023806540972556346) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10035389073414974177288) (lf 10201096216) (lf 97867272749106) (lf 10035389073414974177288)) (node (lf 133603213615283) (lf 711652306021744664) (lf 133603213615283) (lf 133603213615283)) (node (lf 1745107) (lf 954863187835650088) (lf 1745107) (lf 1745107)) (node (lf 16980549813) (lf 9372081013107238862932) (lf 16980549813) (lf 16980549813))) (node (node (lf 10671546503) (lf 100066833752104) (lf 127550328602672) (lf 10671546503)) (node (lf 1126004372998078618) (lf 9297996766251510611992) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9224371956932425629850) (lf 8265069181109560524844) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17114734817) (lf 122608298491966) (lf 17114734817) (lf 17114734817)))) (node (node (node (lf 11208417415) (lf 3424565) (lf 87970057420808) (lf 11208417415)) (node (lf 88255274414891845003001860) (lf 1008908577555300387) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 110514274869385) (lf 918839882200645660) (lf 110514274869385) (lf 110514274869385)) (node (lf 1621353597059530792) (lf 7379562419573154644020) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 81000834017453136196747268) (lf 3309933) (lf 114358739402766) (lf 81000834017453136196747268)) (node (lf 10994736881380117200906) (lf 6862945479326081286160) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 100949364644900102929432590) (lf 1144014371514466334) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1648386740300103758) (lf 1135039059975962682) (lf 1648386740300103758) (lf 1648386740300103758))) (node (node (lf 936828446616682632) (lf 92369915805724) (lf 8560036937906308562980) (lf 936828446616682632)) (node (lf 31339638464533) (lf 819742003800817688) (lf 31339638464533) (lf 31339638464533)) (node (lf 990909030104334484) (lf 7527172394363048755240) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 17114783975) (lf 122604673761288) (lf 17114783975) (lf 17114783975))) (node (node (lf 720660063086346376) (lf 1491011) (lf 127555295051826) (lf 720660063086346376)) (node (lf 1144019871287689398) (lf 9298113859841822457880) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 1843297) (lf 138550545711156) (lf 1843297) (lf 1843297)) (node (lf 3326211) (lf 116009617260582) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1335429) (lf 3522833) (lf 122608297689136) (lf 1335429)) (node (lf 156132597514252) (lf 1966147) (lf 127557308317776) (lf 156132597514252)) (node (lf 46734412161093) (lf 864783491727163420) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892547) (lf 109964048269376) (lf 1892547) (lf 1892547))) (node (node (lf 110511187370119) (lf 3227973) (lf 97865662087176) (lf 110511187370119)) (node (lf 100616656707719) (lf 1135017070347386952) (lf 100616656707719) (lf 100616656707719)) (node (lf 13893197963) (lf 7084306415907579953182) (lf 13893197963) (lf 13893197963)) (node (lf 7315742795) (lf 9372080995515052818484) (lf 7315742795) (lf 7315742795))) (node (node (lf 9961376916589078724614) (lf 3539325) (lf 9932505108) (lf 9961376916589078724614)) (node (lf 59926403915789) (lf 16107307024) (lf 59926403915789) (lf 59926403915789)) (node (lf 53331750395977) (lf 8265096195010743402526) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175177961) (lf 1135039060378615872) (lf 16175177961) (lf 16175177961))) (node (node (lf 46731190509573) (lf 16107724828) (lf 1044926379994775590) (lf 46731190509573)) (node (lf 1107989974220161190) (lf 7822194189957278826520) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2023623) (lf 12215222316) (lf 2023623) (lf 2023623)) (node (lf 16846250171) (lf 14161133582) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1409392645) (lf 3522847) (lf 14966882372) (lf 1409392645)) (node (lf 8191210140627843104910) (lf 1008913530995081268) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8412634141899923931268) (lf 12080021532) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564517) (lf 16107798604) (lf 7852564517) (lf 7852564517))) (node (node (lf 7379454317793767399556) (lf 3391829) (lf 87970325856268) (lf 7379454317793767399556)) (node (lf 57727649128487) (lf 1144037463741677664) (lf 57727649128487) (lf 57727649128487)) (node (lf 130306155323595) (lf 98966650126366) (lf 130306155323595) (lf 130306155323595)) (node (lf 68726792429645) (lf 1135019268498227276) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 927828394254614662) (lf 100065222352912) (lf 1044925284241702948) (lf 927828394254614662)) (node (lf 1369129474381414440) (lf 9371810759746200797200) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 132506252353741) (lf 113260972589096) (lf 132506252353741) (lf 132506252353741)) (node (lf 64329148440629) (lf 1144046260438679628) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 1237015) (lf 918841536971112478) (lf 1062942977796014122) (lf 1237015)) (node (lf 11585104751532957909018) (lf 8264952076524132401176) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1810635) (lf 9371756731943835041836) (lf 1810635) (lf 1810635)) (node (lf 14093884494345342271550) (lf 122606553661476) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 7231862348606289805445) (lf 3309867) (lf 1062977070374420584) (lf 7231862348606289805445)) (node (lf 303139) (lf 123157516910627) (lf 303139) (lf 303139)) (node (lf 44535120437257) (lf 102266795671580) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040927463) (lf 139654889193596) (lf 16040927463) (lf 16040927463))) (node (node (lf 7453250302387237781643) (lf 3260771) (lf 134149814779916) (lf 7453250302387237781643)) (node (lf 128104447402121) (lf 774698303697944592) (lf 128104447402121) (lf 128104447402121)) (node (lf 8117504253868195217548) (lf 8264952079822667284510) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127393965) (lf 9298059835337991585850) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 79724190736521) (lf 878307490654584856) (lf 134151156957240) (lf 79724190736521)) (node (lf 133603213598867) (lf 100065758904344) (lf 133603213598867) (lf 133603213598867)) (node (lf 1744981) (lf 7084387486198430908456) (lf 1744981) (lf 1744981)) (node (lf 139104664461525) (lf 1004380791356112904) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1253401) (lf 918841537642201128) (lf 13153894448) (lf 1253401)) (node (lf 1564735) (lf 7822284261949826400280) (lf 1564735) (lf 1564735)) (node (lf 16980353237) (lf 1080980470344876076) (lf 16980353237) (lf 16980353237)) (node (lf 16980517057) (lf 129756533358700) (lf 16980517057) (lf 16980517057)))) (node (node (node (lf 13745036271623) (lf 3277113) (lf 1062937482117349384) (lf 13745036271623)) (node (lf 125905692598437) (lf 1135009371618508858) (lf 125905692598437) (lf 125905692598437)) (node (lf 114912455598217) (lf 1135012667535654940) (lf 114912455598217) (lf 114912455598217)) (node (lf 132506789404841) (lf 9298023803242437673012) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 112711552835723) (lf 3285391) (lf 7674728318260832927758) (lf 112711552835723)) (node (lf 129205167022219) (lf 9297915697060171284496) (lf 129205167022219) (lf 129205167022219)) (node (lf 131405666967695) (lf 1080966175753977886) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203907735783) (lf 7600959383852160712768) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1204243) (lf 548892) (lf 936838887815643172) (lf 1204243)) (node (lf 11363716797751741530132) (lf 7822131139562495524888) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 729159) (lf 7600977385056530694184) (lf 729159) (lf 729159)) (node (lf 2023657) (lf 1004407179635572744) (lf 2023657) (lf 2023657))) (node (node (lf 87971199090824) (lf 13087752250) (lf 12751192120) (lf 87971199090824)) (node (lf 1144019321196298398) (lf 9371954879332323426328) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 193520556818512) (lf 13423263816) (lf 193520556818512) (lf 193520556818512)) (node (lf 3211529) (lf 1044951123167608870) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1335431) (lf 3408153) (lf 14161428530) (lf 1335431)) (node (lf 10551960982613777399830) (lf 16913031292) (lf 130857453863016) (lf 10551960982613777399830)) (node (lf 97926681115941660810297348) (lf 1008898681950502940) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925283) (lf 123158187999296) (lf 1925283) (lf 1925283))) (node (node (lf 110510650499205) (lf 3375433) (lf 107761266884616) (lf 110510650499205)) (node (lf 819747502366670982) (lf 1008922871206674467) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 44535388921869) (lf 7822176178857304195102) (lf 44535388921869) (lf 44535388921869)) (node (lf 7181262891) (lf 927843790034157626) (lf 7181262891) (lf 7181262891))) (node (node (lf 87420906365067) (lf 3441023) (lf 1044916484390191124) (lf 87420906365067)) (node (lf 130303739076749) (lf 8264952072126085890064) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912858317001) (lf 1080987066475216926) (lf 114912858317001) (lf 114912858317001)) (node (lf 1085498367919587536) (lf 1080977173688991816) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 99516071190675) (lf 774706000279396382) (lf 936839987327336486) (lf 99516071190675)) (node (lf 9076653868811560468630) (lf 12215058456) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288981) (lf 116559775957036) (lf 6510288981) (lf 6510288981)) (node (lf 208915598884980) (lf 1044957718626762766) (lf 208915598884980) (lf 208915598884980)))) (node (node (node (lf 4630683653) (lf 3260709) (lf 15571083368) (lf 4630683653)) (node (lf 106113677910169) (lf 102266796531770) (lf 106113677910169) (lf 106113677910169)) (node (lf 5302198343) (lf 13422362652) (lf 5302198343) (lf 5302198343)) (node (lf 15638241477) (lf 16107814990) (lf 15638241477) (lf 15638241477))) (node (node (lf 5033271307) (lf 3391835) (lf 90169349013516) (lf 5033271307)) (node (lf 31339370061861) (lf 1144052852273938467) (lf 31339370061861) (lf 31339370061861)) (node (lf 130305886871693) (lf 109961766567966) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507057873101) (lf 1008922876978135124) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 44531361898509) (lf 1008913528579162128) (lf 1044926383753330726) (lf 44531361898509)) (node (lf 1466419) (lf 1080977169930895376) (lf 1466419) (lf 1466419)) (node (lf 132505178546321) (lf 139649252048936) (lf 132505178546321) (lf 132505178546321)) (node (lf 64328208916533) (lf 9371954909019137376334) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 2080563219) (lf 1008913529518686238) (lf 114360618450986) (lf 2080563219)) (node (lf 105015911276715) (lf 864791194214334488) (lf 105015911276715) (lf 105015911276715)) (node (lf 2056415) (lf 1080966176693501996) (lf 2056415) (lf 2056415)) (node (lf 17114718399) (lf 14161281072) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 2617368583) (lf 3244337) (lf 720652915320127496) (lf 2617368583)) (node (lf 1351843) (lf 138550679928867) (lf 1351843) (lf 1351843)) (node (lf 99135754527527676485877828) (lf 138550679928860) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16577847527) (lf 1008906384169500724) (lf 16577847527) (lf 16577847527))) (node (node (lf 24740957921293) (lf 3211625) (lf 10738581518) (lf 24740957921293)) (node (lf 1044928033423917192) (lf 1134986279256293392) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8707854109071898083468) (lf 837769596852715550) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9298240007368015970476) (lf 9371864826031473524794) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 114908697059465) (lf 1008889885857701912) (lf 15570567272) (lf 114908697059465)) (node (lf 8929061901273685835922) (lf 927825091356753944) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12544182333624451366932) (lf 9297996775047603634216) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 8523800691) (lf 1004392885984198664) (lf 8523800691) (lf 8523800691))) (node (node (lf 10330573011789929414664) (lf 1144021519011135528) (lf 15972810800) (lf 10330573011789929414664)) (node (lf 69823216705567) (lf 9298059816646293913624) (lf 69823216705567) (lf 69823216705567)) (node (lf 794719) (lf 1144046258291195948) (lf 794719) (lf 794719)) (node (lf 1144052859925168320) (lf 122606552743972) (lf 1144052859925168320) (lf 1144052859925168320)))) (node (node (node (lf 40133852274697) (lf 3506491) (lf 8560027915313891016712) (lf 40133852274697)) (node (lf 125906229502117) (lf 918839882200645667) (lf 125906229502117) (lf 125906229502117)) (node (lf 936859236700815496) (lf 1008919572671741980) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16175145189) (lf 7822338320538517733428) (lf 16175145189) (lf 16175145189))) (node (node (lf 112711552835717) (lf 3228021) (lf 801728704534691860) (lf 112711552835717)) (node (lf 8633913990596238000266) (lf 8264916043329066860560) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8781650092566125297862) (lf 8265006123018195828766) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203773452495) (lf 9371846814931498893376) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10134659219) (lf 12215148572) (lf 936838887815708708) (lf 10134659219)) (node (lf 134702322573461) (lf 9371657641756916432920) (lf 134702322573461) (lf 134702322573461)) (node (lf 974931) (lf 9371864816135868874792) (lf 974931) (lf 974931)) (node (lf 8523849851) (lf 1062972116733624328) (lf 8523849851) (lf 8523849851))) (node (node (lf 1946378251) (lf 13087801408) (lf 15838576696) (lf 1946378251)) (node (lf 175926223028272) (lf 756691601501437980) (lf 175926223028272) (lf 175926223028272)) (node (lf 876645) (lf 15033876576) (lf 876645) (lf 876645)) (node (lf 3178765) (lf 14161362986) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 90117) (lf 3162383) (lf 1099000916034355242) (lf 90117)) (node (lf 10671579275) (lf 14227767331) (lf 127556100358206) (lf 10671579275)) (node (lf 1597507) (lf 131951998779420) (lf 1597507) (lf 1597507)) (node (lf 1892581) (lf 109963645616186) (lf 1892581) (lf 1892581))) (node (node (lf 79791760605869319544422404) (lf 3440961) (lf 765686707202113544) (lf 79791760605869319544422404)) (node (lf 8412526037914533249156) (lf 1135014321366990912) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5302231115) (lf 138554572242972) (lf 5302231115) (lf 5302231115)) (node (lf 16175145161) (lf 8265096207105371308084) (lf 16175145161) (lf 16175145161))) (node (node (lf 918828891447050372) (lf 3187075) (lf 90169885884436) (lf 918828891447050372)) (node (lf 59926672416811) (lf 12214992912) (lf 59926672416811) (lf 59926672416811)) (node (lf 1712209) (lf 9298059819944828796958) (lf 1712209) (lf 1712209)) (node (lf 1144045712696983758) (lf 8265096213702441074752) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 7748434236364146507923) (lf 109964249595932) (lf 127554355527716) (lf 7748434236364146507923)) (node (lf 1098977826827436180) (lf 7600815246673852039192) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 974871) (lf 9371900844932887904296) (lf 974871) (lf 974871)) (node (lf 16980599027) (lf 14161117196) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 1335443) (lf 3440925) (lf 122609505796152) (lf 1335443)) (node (lf 105014166282395) (lf 100067638272052) (lf 105014166282395) (lf 105014166282395)) (node (lf 125908377215173) (lf 100067101212700) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852597349) (lf 116561655005256) (lf 7852597349) (lf 7852597349))) (node (node (lf 110512261177481) (lf 3342667) (lf 720654015100207116) (lf 110512261177481)) (node (lf 1384489) (lf 1144030864524427348) (lf 1384489) (lf 1384489)) (node (lf 44535388872717) (lf 6641602572536254922782) (lf 44535388872717) (lf 44535388872717)) (node (lf 16846282987) (lf 918839889314283584) (lf 16846282987) (lf 16846282987))) (node (node (lf 113810124955787) (lf 1597475) (lf 134150351650836) (lf 113810124955787)) (node (lf 1062944631225090188) (lf 1008906381753581584) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 132505178595529) (lf 9372080983420424912926) (lf 132505178595529) (lf 132505178595529)) (node (lf 16846348531) (lf 9371954905720602493000) (lf 16846348531) (lf 16846348531))) (node (node (lf 117110136316053) (lf 878300893987373086) (lf 129753513033766) (lf 117110136316053)) (node (lf 11511056563710483300376) (lf 116558433779736) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 5973286937) (lf 819754099771080748) (lf 5973286937) (lf 5973286937)) (node (lf 16980549869) (lf 116008409235476) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 13221568645) (lf 3227943) (lf 16376291444) (lf 13221568645)) (node (lf 123705863905425) (lf 107215270101056) (lf 123705863905425) (lf 123705863905425)) (node (lf 13490512007) (lf 1966108) (lf 13490512007) (lf 13490512007)) (node (lf 16443547845) (lf 138552693194836) (lf 16443547845) (lf 16443547845))) (node (node (lf 11476770955) (lf 3473761) (lf 9395699724) (lf 11476770955)) (node (lf 57727112224777) (lf 83572547584016) (lf 57727112224777) (lf 57727112224777)) (node (lf 121510062301325) (lf 16107421726) (lf 121510062301325) (lf 121510062301325)) (node (lf 132507057823949) (lf 7527136375461634375738) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 44531361882121) (lf 711652308504789016) (lf 1310768) (lf 44531361882121)) (node (lf 100617462112403) (lf 1135039057157390352) (lf 100617462112403) (lf 100617462112403)) (node (lf 8855446076609906933904) (lf 9371756729744811786280) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16443662549) (lf 9371954912317672259668) (lf 16443662549) (lf 16443662549))) (node (node (lf 12282175639) (lf 11274616867) (lf 458800) (lf 12282175639)) (node (lf 138001260109995) (lf 7822257240352062128152) (lf 138001260109995) (lf 138001260109995)) (node (lf 2056395) (lf 7822338316140471222316) (lf 2056395) (lf 2056395)) (node (lf 2089201) (lf 1310803) (lf 2089201) (lf 2089201)))) (node (node (node (lf 10134610055) (lf 3227955) (lf 78074452492296) (lf 10134610055)) (node (lf 88253503491431971867082756) (lf 139651064447102) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 99135754527527676485861384) (lf 131953878056988) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1908841) (lf 1080966177230372916) (lf 1908841) (lf 1908841))) (node (node (lf 81000833945388945089052676) (lf 3178861) (lf 936826793187737614) (lf 81000833945388945089052676)) (node (lf 10994520700901422022666) (lf 7379409277394614468624) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 100949364644900102929465414) (lf 954863187164561438) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 69826438291535) (lf 9371900854828492554298) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 114909770817673) (lf 1135014318682636312) (lf 747687701855387684) (lf 114909770817673)) (node (lf 29140480991253) (lf 6198817661073102192664) (lf 29140480991253) (lf 29140480991253)) (node (lf 134705007206549) (lf 8265006128515753967656) (lf 134705007206549) (lf 134705007206549)) (node (lf 2023607) (lf 122604673695752) (lf 2023607) (lf 2023607))) (node (node (lf 84122774184073) (lf 13087703092) (lf 11945836594) (lf 84122774184073)) (node (lf 140200551866551) (lf 9371873814539030609944) (lf 140200551866551) (lf 140200551866551)) (node (lf 1827023) (lf 116560312827956) (lf 1827023) (lf 1827023)) (node (lf 3252619) (lf 1044957720103157796) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1106053) (lf 3326223) (lf 679984) (lf 1106053)) (node (lf 837756402512576650) (lf 15033983072) (lf 127556503011396) (lf 837756402512576650)) (node (lf 1630403) (lf 810740295393411100) (lf 1630403) (lf 1630403)) (node (lf 1876131) (lf 16107651130) (lf 1876131) (lf 1876131))) (node (node (lf 92918464454791) (lf 3547567) (lf 882780298319101960) (lf 92918464454791)) (node (lf 1324114368224616482) (lf 1144021520621748288) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 15772262603) (lf 6641584558137745408030) (lf 15772262603) (lf 15772262603)) (node (lf 8855486620552901755048) (lf 9371954894725486215220) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 43432789811215) (lf 3416479) (lf 93468420816916) (lf 43432789811215)) (node (lf 26941055082509) (lf 113259361976336) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750412361) (lf 9371864810638310735902) (lf 53331750412361) (lf 53331750412361)) (node (lf 16175194345) (lf 1080987068756918336) (lf 16175194345) (lf 16175194345))) (node (node (lf 29139004497941) (lf 123156241842204) (lf 91263223595046) (lf 29139004497941)) (node (lf 135801968418983) (lf 9371702677753190219800) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827015) (lf 1135039058768003112) (lf 1827015) (lf 1827015)) (node (lf 17114816747) (lf 116009215311886) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 1409359877) (lf 3359007) (lf 14161526846) (lf 1409359877)) (node (lf 105014031999119) (lf 954870335466537012) (lf 105014031999119) (lf 105014031999119)) (node (lf 125908377182341) (lf 1008900880973791260) (lf 125908377182341) (lf 125908377182341)) (node (lf 7315693637) (lf 139651399532616) (lf 7315693637) (lf 7315693637))) (node (node (lf 7379454313395251101828) (lf 3408207) (lf 81373255860236) (lf 7379454313395251101828)) (node (lf 57727112241189) (lf 1135030259721961539) (lf 57727112241189) (lf 57727112241189)) (node (lf 12248998395249496195084) (lf 8264916051025648255006) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 15772246187) (lf 1135017069474971720) (lf 15772246187) (lf 15772246187))) (node (node (lf 927820697673220230) (lf 878300893047848976) (lf 801730904363253796) (lf 927820697673220230)) (node (lf 35737416605713) (lf 9371783738148436525072) (lf 35737416605713) (lf 35737416605713)) (node (lf 123709085556937) (lf 102265856147496) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007157) (lf 9371873843126332932172) (lf 2007157) (lf 2007157))) (node (node (lf 954862087250813074) (lf 107214598815774) (lf 11408965674) (lf 954862087250813074)) (node (lf 34638576115755) (lf 139648178307096) (lf 34638576115755) (lf 34638576115755)) (node (lf 12765696389844098957338) (lf 7822230229749414133804) (lf 12765696389844098957338) (lf 12765696389844098957338)) (node (lf 14093884496544902529118) (lf 950373880517230612) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 11074183301) (lf 3162411) (lf 1071972722542493758) (lf 11074183301)) (node (lf 1008911880453079192) (lf 112163273752652) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 8486430125394151096454) (lf 864790088797028380) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449944167) (lf 139653010145376) (lf 7449944167) (lf 7449944167))) (node (node (lf 13624270987) (lf 3162467) (lf 127552744914956) (lf 13624270987)) (node (lf 57728185999369) (lf 9297843639466133225488) (lf 57728185999369) (lf 57728185999369)) (node (lf 130305886822541) (lf 6862999530218191224862) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127590605) (lf 9371810782835944980538) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10035389090457605750796) (lf 13087473688) (lf 11946688562) (lf 10035389090457605750796)) (node (lf 102816619585683) (lf 756688302966538264) (lf 102816619585683) (lf 102816619585683)) (node (lf 1728707) (lf 1008906383364194344) (lf 1728707) (lf 1728707)) (node (lf 16443547861) (lf 9372081019704308629600) (lf 16443547861) (lf 16443547861))) (node (node (lf 12282224791) (lf 107214598897704) (lf 129749620293680) (lf 12282224791)) (node (lf 1126004372998013082) (lf 9371783742546483036184) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15101305045) (lf 9298086849239174463532) (lf 15101305045) (lf 15101305045)) (node (lf 2072817) (lf 116011631378500) (lf 2072817) (lf 2072817)))) (node (node (node (lf 13356032135) (lf 3178809) (lf 87970057486344) (lf 13356032135)) (node (lf 88255274414894044026257412) (lf 1008908577555374138) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 114912455614601) (lf 954868679756480540) (lf 114912455614601) (lf 114912455614601)) (node (lf 1621353596925313064) (lf 7527136372163099492404) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 81000834017453136398098436) (lf 3342701) (lf 127552879132686) (lf 81000834017453136398098436)) (node (lf 102815948431499) (lf 7527028265980833103888) (lf 102815948431499) (lf 102815948431499)) (node (lf 100949364644899552838074382) (lf 7379535385880762466334) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1648386740300070990) (lf 1144046259230720058) (lf 1648386740300070990) (lf 1648386740300070990))) (node (node (lf 936836693155233932) (lf 107213658325020) (lf 93469494558756) (lf 936836693155233932)) (node (lf 64325255864357) (lf 6862900447727854010392) (lf 64325255864357) (lf 64325255864357)) (node (lf 1098999269653364884) (lf 7600959370658021179432) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17114783927) (lf 9127485448) (lf 17114783927) (lf 17114783927))) (node (node (lf 87971199107220) (lf 1597622) (lf 129754318340146) (lf 87971199107220)) (node (lf 9371810785588751548574) (lf 9371900836136794882072) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1585320401457315920) (lf 139650057355316) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3350935) (lf 122606687027238) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597573) (lf 3227925) (lf 116012436029488) (lf 1597573)) (node (lf 156132597465100) (lf 1966275) (lf 129756331606096) (lf 156132597465100)) (node (lf 55530505183301) (lf 900812289282998300) (lf 55530505183301) (lf 55530505183301)) (node (lf 1892515) (lf 112163071557696) (lf 1892515) (lf 1892515))) (node (node (lf 110512261111943) (lf 3260741) (lf 9127264264) (lf 110512261111943)) (node (lf 127005875314855) (lf 1144024269602144328) (lf 127005875314855) (lf 127005875314855)) (node (lf 15772246155) (lf 7379454321087469649950) (lf 15772246155) (lf 15772246155)) (node (lf 7315742763) (lf 864793395250855994) (lf 7315742763) (lf 7315742763))) (node (node (lf 9961593089371192508422) (lf 3359103) (lf 97866467393556) (lf 9961593089371192508422)) (node (lf 95119232770189) (lf 138548129792016) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388905489) (lf 1080980469405351966) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507057856721) (lf 9372081002112122585152) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 46732801187861) (lf 138551552344092) (lf 1062940778772693030) (lf 46732801187861)) (node (lf 1107989974220161174) (lf 8264916047727113371672) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1630359) (lf 102266124582956) (lf 1630359) (lf 1630359)) (node (lf 9372081034555501134010) (lf 14966439950) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 2483134469) (lf 3178789) (lf 14161674320) (lf 2483134469)) (node (lf 8191210140627843072142) (lf 1135014320561684532) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8412670170696942895236) (lf 1490972) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6778560549) (lf 138552156323916) (lf 6778560549) (lf 6778560549))) (node (node (lf 1138699) (lf 3424597) (lf 10738565132) (lf 1138699)) (node (lf 31338833174537) (lf 138554572824700) (lf 31338833174537) (lf 31338833174537)) (node (lf 114912724082829) (lf 12215107614) (lf 114912724082829) (lf 114912724082829)) (node (lf 68726792429613) (lf 1144026467752984652) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1187857) (lf 878307490117713936) (lf 1098968479770247204) (lf 1187857)) (node (lf 1369121227708629008) (lf 9371846788543219826704) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 123709085556881) (lf 123156577386536) (lf 123709085556881) (lf 123709085556881)) (node (lf 68727329300565) (lf 9372081008709192351820) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1677910035) (lf 954849988058570782) (lf 1098971775351849002) (lf 1677910035)) (node (lf 11585104751532957843482) (lf 9297969744653746339864) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 2056413) (lf 900819992575541292) (lf 2056413) (lf 2056413)) (node (lf 17114816759) (lf 116009618112550) (lf 17114816759) (lf 17114816759)))) (node (node (node (lf 1105927) (lf 3326251) (lf 1071986468652433516) (lf 1105927)) (node (lf 319523) (lf 123157517459552) (lf 319523) (lf 319523)) (node (lf 57730333745221) (lf 105565330604060) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577798375) (lf 837769598329110580) (lf 16577798375) (lf 16577798375))) (node (node (lf 1155085) (lf 3309923) (lf 666610813934665742) (lf 1155085)) (node (lf 128104447385737) (lf 9663905808) (lf 128104447385737) (lf 128104447385737)) (node (lf 8707800064226900869260) (lf 1080962877219045406) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9298240007368016167116) (lf 9371846811632964010042) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 88520417992845) (lf 900827138058944536) (lf 12751994942) (lf 88520417992845)) (node (lf 8929061901273753084066) (lf 837753097467166744) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 64327403610133) (lf 7600896320263237877800) (lf 64327403610133) (lf 64327403610133)) (node (lf 139104664330421) (lf 950340894362599432) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 31337759285257) (lf 1008898681950502947) (lf 13959299120) (lf 31337759285257)) (node (lf 35738356244511) (lf 8265006119719660945432) (lf 35738356244511) (lf 35738356244511)) (node (lf 16980353229) (lf 9371900847131911159852) (lf 16980353229) (lf 16980353229)) (node (lf 1974497) (lf 130856850292846) (lf 1974497) (lf 1974497)))) (node (node (node (lf 22541666164743) (lf 3359035) (lf 6125057697579801018376) (lf 22541666164743)) (node (lf 99517145063557) (lf 1135014320964337722) (lf 99517145063557) (lf 99517145063557)) (node (lf 128106595131529) (lf 1144019866924613660) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257865) (lf 7822320306140008218676) (lf 15638257865) (lf 15638257865))) (node (node (lf 95117487743109) (lf 3342703) (lf 8560226076996030562318) (lf 95117487743109)) (node (lf 837764100167843978) (lf 9371702673355143708688) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 113813078204559) (lf 9297996769550045495326) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507192058063) (lf 7822320312737077985344) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1543675923) (lf 1597468) (lf 1044925280483147812) (lf 1543675923)) (node (lf 11363716796102272647188) (lf 8264852997332330070040) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 974937) (lf 7822338313941447966760) (lf 974937) (lf 974937)) (node (lf 2007273) (lf 1004410478170505224) (lf 2007273) (lf 2007273))) (node (node (lf 1269787) (lf 12885426211) (lf 13153894456) (lf 1269787)) (node (lf 1581121) (lf 1135039057694261272) (lf 1581121) (lf 1581121)) (node (lf 15101206689) (lf 13691699276) (lf 15101206689) (lf 15101206689)) (node (lf 3227913) (lf 1044957720237375526) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1597575) (lf 3424537) (lf 14966734898) (lf 1597575)) (node (lf 10551960982613777399822) (lf 17046986878) (lf 134155988795496) (lf 10551960982613777399822)) (node (lf 97926681115943859833552900) (lf 131952669949980) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990851) (lf 16107700288) (lf 1990851) (lf 1990851))) (node (node (lf 92919001325701) (lf 3424585) (lf 114358336749576) (lf 92919001325701)) (node (lf 1035927981128999074) (lf 1008922871206674499) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 59928551710789) (lf 8264898036627138740254) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040960235) (lf 1008908583326974010) (lf 16040960235) (lf 16040960235))) (node (node (lf 113809185431691) (lf 3506559) (lf 104463537258516) (lf 113809185431691)) (node (lf 95119165653132) (lf 9297969740255699828752) (lf 95119165653132) (lf 95119165653132)) (node (lf 123709085573325) (lf 9298167906335885885470) (lf 123709085573325) (lf 123709085573325)) (node (lf 7852679219) (lf 1080980472223924296) (lf 7852679219) (lf 7852679219))) (node (node (lf 117108257235091) (lf 10940039198) (lf 1044926379994841126) (lf 117108257235091)) (node (lf 35737953542185) (lf 102264782405656) (lf 35737953542185) (lf 35737953542185)) (node (lf 5973385289) (lf 123156845821996) (lf 5973385289) (lf 5973385289)) (node (lf 208915598884972) (lf 116009215361044) (lf 208915598884972) (lf 208915598884972)))) (node (node (node (lf 4630814725) (lf 3309861) (lf 15839420524) (lf 4630814725)) (node (lf 123705863954585) (lf 107214867447866) (lf 123705863954585) (lf 123705863954585)) (node (lf 6912811079) (lf 13690830876) (lf 6912811079) (lf 6912811079)) (node (lf 15638241445) (lf 138552290541646) (lf 15638241445) (lf 15638241445))) (node (node (lf 2885804043) (lf 3318163) (lf 91268860657676) (lf 2885804043)) (node (lf 26940786647049) (lf 1144052852273938499) (lf 26940786647049) (lf 26940786647049)) (node (lf 121510062301381) (lf 112160789856286) (lf 121510062301381) (lf 121510062301381)) (node (lf 132507057873069) (lf 1144030865799495764) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 26939175854089) (lf 1144003925214478352) (lf 93469226172458) (lf 26939175854089)) (node (lf 11289668610479358230546) (lf 9371873810140984098832) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 8855446076609906966728) (lf 819754099502645288) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 13724936101522781798452) (lf 1144046260572897358) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 2080563207) (lf 131954482855966) (lf 127554758180906) (lf 2080563207)) (node (lf 105015911276699) (lf 900819991233363992) (lf 105015911276699) (lf 105015911276699)) (node (lf 1826971) (lf 9371783753541599313964) (lf 1826971) (lf 1826971)) (node (lf 9408965512754617893054) (lf 14966587440) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 9597689991) (lf 3309873) (lf 630578717843881992) (lf 9597689991)) (node (lf 1368227) (lf 138550680248444) (lf 1368227) (lf 1368227)) (node (lf 99135164195684672269221896) (lf 139650191573020) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040911047) (lf 1135007173736103988) (lf 16040911047) (lf 16040911047))) (node (node (lf 42333143965709) (lf 3228009) (lf 855771899660582926) (lf 42333143965709)) (node (lf 1044928033423917192) (lf 6198817656675055681552) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1695823) (lf 864791194616987678) (lf 1695823) (lf 1695823)) (node (lf 9298226494919463764140) (lf 1080977172749467706) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 114909770817679) (lf 1008913529116033048) (lf 15839002732) (lf 114909770817679)) (node (lf 1482805) (lf 954846689523630104) (lf 1482805) (lf 1482805)) (node (lf 12544308436063486623764) (lf 9371783751342576058408) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 8523800679) (lf 950350789967396872) (lf 8523800679) (lf 8523800679))) (node (node (lf 10330573028832560988180) (lf 11544059948) (lf 16375513136) (lf 10330573028832560988180)) (node (lf 106115691405495) (lf 9371846792941266337816) (lf 106115691405495) (lf 106115691405495)) (node (lf 778319) (lf 12215287860) (lf 778319) (lf 778319)) (node (lf 3162371) (lf 122606552809508) (lf 3162371) (lf 3162371)))) (node (node (node (lf 40134926016521) (lf 3522875) (lf 747672308155727880) (lf 40134926016521)) (node (lf 125905692565637) (lf 954870336271843392) (lf 125905692565637) (lf 125905692565637)) (node (lf 1044945627757707400) (lf 1008922871206674460) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132506789388489) (lf 8265060178308352278580) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 774698310208405636) (lf 3277173) (lf 87970862792724) (lf 774698310208405636)) (node (lf 1053944578863022218) (lf 1080958478232944656) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8191291231262545068174) (lf 9298023791147809767454) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1144046262788374758) (lf 7600977398250670227520) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 10403094675) (lf 12214362140) (lf 1044925280483213348) (lf 10403094675)) (node (lf 134702322458773) (lf 92369177608216) (lf 134702322458773) (lf 134702322458773)) (node (lf 679959) (lf 8265069178910537269288) (lf 679959) (lf 679959)) (node (lf 8389615723) (lf 1071972718918615048) (lf 8389615723) (lf 8389615723))) (node (node (lf 3959660571) (lf 13423370312) (lf 16375513144) (lf 3959660571)) (node (lf 1441187619047669808) (lf 10603446300) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 942181) (lf 1966262) (lf 942181) (lf 942181)) (node (lf 3195149) (lf 14966669354) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 90119) (lf 3211535) (lf 122607492284464) (lf 90119)) (node (lf 12550660251) (lf 14227767363) (lf 129755123646526) (lf 12550660251)) (node (lf 565315) (lf 1134993975837704220) (lf 565315) (lf 565315)) (node (lf 1925349) (lf 112162668904506) (lf 1925349) (lf 1925349))) (node (node (lf 79791760605869320014209030) (lf 3473729) (lf 93467615510536) (lf 79791760605869320014209030)) (node (lf 8412526040113556504708) (lf 1144019866924613667) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7181295691) (lf 139654083887132) (lf 7181295691) (lf 7181295691)) (node (lf 16175145129) (lf 1080980470881746996) (lf 16175145129) (lf 16175145129))) (node (node (lf 918828891648401540) (lf 3219847) (lf 747678905762365460) (lf 918828891648401540)) (node (lf 24741897609229) (lf 102264245534736) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535523156041) (lf 9371846796239801221150) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507192107241) (lf 1080980471687053376) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1220629) (lf 116559171977244) (lf 129753378816036) (lf 1220629)) (node (lf 1098977826827436180) (lf 7822176175558769311768) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1728711) (lf 1080987067146305576) (lf 1728711) (lf 1728711)) (node (lf 16980599019) (lf 14966423564) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1597587) (lf 3473693) (lf 127558314950712) (lf 1597587)) (node (lf 88521357582479) (lf 107214598996020) (lf 88521357582479) (lf 88521357582479)) (node (lf 117111478853765) (lf 837764092583575580) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047258181) (lf 123158724870216) (lf 7047258181) (lf 7047258181))) (node (node (lf 110512261243017) (lf 3391821) (lf 639588116121894924) (lf 110512261243017)) (node (lf 26940786663461) (lf 1144030866671910996) (lf 26940786663461) (lf 26940786663461)) (node (lf 59928820162573) (lf 819749700784979998) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943819) (lf 1008911881861857344) (lf 16040943819) (lf 16040943819))) (node (node (lf 113810124955783) (lf 13087719459) (lf 747687708834709540) (lf 113810124955783)) (node (lf 129753983254668) (lf 1144014370574942224) (lf 129753983254668) (lf 129753983254668)) (node (lf 114912858284177) (lf 94569274638376) (lf 114912858284177) (lf 114912858284177)) (node (lf 16577880243) (lf 1144046260170244168) (lf 16577880243) (lf 16577880243))) (node (node (lf 117110136283269) (lf 100066161614878) (lf 11408900138) (lf 117110136283269)) (node (lf 1405154423310975000) (lf 123155503644696) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1007691) (lf 6862999537914772619308) (lf 1007691) (lf 1007691)) (node (lf 16980484317) (lf 116008409301012) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 10000375941) (lf 3260711) (lf 16376389748) (lf 10000375941)) (node (lf 123708011454609) (lf 109963377926216) (lf 123708011454609) (lf 123708011454609)) (node (lf 15503843527) (lf 16912449564) (lf 15503843527) (lf 15503843527)) (node (lf 16443547813) (lf 139652204838996) (lf 16443547813) (lf 16443547813))) (node (node (lf 13624254603) (lf 3490145) (lf 104463000387596) (lf 13624254603)) (node (lf 31339370061833) (lf 819738704729014288) (lf 31339370061833) (lf 31339370061833)) (node (lf 130306155323533) (lf 138549069316126) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507057823917) (lf 7822284280641524072506) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 44533509398541) (lf 878288798956634136) (lf 114359947362352) (lf 44533509398541)) (node (lf 133602945179827) (lf 1144046256412147728) (lf 133602945179827) (lf 133602945179827)) (node (lf 8855446076609772716176) (lf 864791195288076328) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16443662517) (lf 1135039061720793172) (lf 16443662517) (lf 16443662517))) (node (node (lf 10671546515) (lf 11274838056) (lf 107756703383600) (lf 10671546515)) (node (lf 855786745484361882) (lf 8264979098121896673304) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1663131) (lf 1080976072298299436) (lf 1663131) (lf 1663131)) (node (lf 2089185) (lf 1728672) (lf 2089185) (lf 2089185)))) (node (node (node (lf 11208351879) (lf 3309875) (lf 7674485120582419595272) (lf 11208351879)) (node (lf 88255274414894044227608610) (lf 918841538850160698) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 114912455614661) (lf 1135009369000722460) (lf 114912455614661) (lf 114912455614661)) (node (lf 1621353597059760168) (lf 9297996781644673400884) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 81000834017446539126980612) (lf 3195245) (lf 9529917454) (lf 81000834017446539126980612)) (node (lf 10994736881380184383522) (lf 1080950781651435536) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 100948774286038799349235726) (lf 1008906382693105694) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1648386740300103782) (lf 9298167921729048674362) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 720655664502898824) (lf 1144021517937393688) (lf 91270471270436) (lf 720655664502898824)) (node (lf 64324987412517) (lf 86871619387416) (lf 64324987412517) (lf 64324987412517)) (node (lf 134704470204565) (lf 1080969474959999016) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114783987) (lf 950357387037261832) (lf 17114783987) (lf 17114783987))) (node (node (lf 88520954929289) (lf 1490979) (lf 104465550524466) (lf 88520954929289)) (node (lf 140200551866527) (lf 8265096191712208519192) (lf 140200551866527) (lf 140200551866527)) (node (lf 2089183) (lf 123157382692916) (lf 2089183) (lf 2089183)) (node (lf 3293443) (lf 1062965521542905892) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1138821) (lf 3457297) (lf 1728560) (lf 1138821)) (node (lf 1279038238836817932) (lf 1966115) (lf 129755526299716) (lf 1279038238836817932)) (node (lf 1663171) (lf 100066832744476) (lf 1663171) (lf 1663171)) (node (lf 1925351) (lf 138550948364346) (lf 1925351) (lf 1925351))) (node (node (lf 110510650499207) (lf 3178821) (lf 936823494652854280) (lf 110510650499207)) (node (lf 10847144904496058220550) (lf 918844288233209928) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13758980235) (lf 819747501761691678) (lf 13758980235) (lf 13758980235)) (node (lf 1925227) (lf 1135039059573309492) (lf 1925227) (lf 1925227))) (node (node (lf 43432789794827) (lf 3441021) (lf 9002776801278559600660) (lf 43432789794827)) (node (lf 59926672416805) (lf 116557896908816) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535523123217) (lf 1080977170870419486) (lf 44535523123217) (lf 44535523123217)) (node (lf 132507192074449) (lf 9298167925027583557696) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 46731190542357) (lf 123158389325852) (lf 11140464678) (lf 46731190542357)) (node (lf 135802505322663) (lf 94568200896536) (lf 135802505322663) (lf 135802505322663)) (node (lf 2023647) (lf 9372080988917983051816) (lf 2023647) (lf 2023647)) (node (lf 17114816699) (lf 122606285078542) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 2483101701) (lf 3408159) (lf 14966833214) (lf 2483101701)) (node (lf 8191075032088930599054) (lf 1008905279020367907) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8412670172896167502018) (lf 131952938418204) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315693605) (lf 116561923440716) (lf 7315693605) (lf 7315693605))) (node (node (lf 7379454317793297612932) (lf 3457359) (lf 738678309214519308) (lf 7379454317793297612932)) (node (lf 31339370061863) (lf 1135030264486920288) (lf 31339370061863) (lf 31339370061863)) (node (lf 12249124497688531386380) (lf 1080958479172468766) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 9224444023324234301610) (lf 1144024268729729096) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 927828394321764490) (lf 100065222090768) (lf 90170691354660) (lf 927828394321764490)) (node (lf 35737416572945) (lf 7379562399781945344016) (lf 35737416572945) (lf 35737416572945)) (node (lf 132505178579145) (lf 105564391079976) (lf 132505178579145) (lf 132505178579145)) (node (lf 68727329415253) (lf 1080987069562224716) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 954862087049461892) (lf 878307491057238046) (lf 882798990016839722) (lf 954862087049461892)) (node (lf 11584834533905444192282) (lf 819754098428903448) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1827037) (lf 8264952087519248678956) (lf 1827037) (lf 1827037)) (node (lf 14093884496544902398014) (lf 1062965520469164052) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 13221666949) (lf 3195179) (lf 1071979319612260414) (lf 13221666949)) (node (lf 1008911880453079184) (lf 116560447692884) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1646665) (lf 1008905279020367900) (lf 1646665) (lf 1646665)) (node (lf 7047274535) (lf 16913399932) (lf 7047274535) (lf 7047274535))) (node (node (lf 11476885643) (lf 3195235) (lf 129751768203276) (lf 11476885643)) (node (lf 92919941079177) (lf 9371630615761105649680) (lf 92919941079177) (lf 92919941079177)) (node (lf 130306960629901) (lf 7379508364282998194206) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104127590573) (lf 8265042167208377647162) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10035389090457605750792) (lf 878300893584719896) (lf 1310776) (lf 10035389090457605750792)) (node (lf 133603213631667) (lf 10200776728) (lf 133603213631667) (lf 133603213631667)) (node (lf 1990867) (lf 1135007172930797608) (lf 1990867) (lf 1990867)) (node (lf 16443547829) (lf 1144052859924365436) (lf 16443547829) (lf 16443547829))) (node (node (lf 12282159239) (lf 864783498371137576) (lf 134148203675696) (lf 12282159239)) (node (lf 1126002723126591642) (lf 7527136356769936703512) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101305037) (lf 9371873825534146887724) (lf 15101305037) (lf 15101305037)) (node (lf 2072801) (lf 116012436684880) (lf 2072801) (lf 2072801)))) (node (node (node (lf 7305658333200028598407) (lf 3211577) (lf 10738532360) (lf 7305658333200028598407)) (node (lf 99517413531813) (lf 131953878056995) (lf 99517413531813) (lf 99517413531813)) (node (lf 128106595147913) (lf 1008911876090232860) (lf 128106595147913) (lf 128106595147913)) (node (lf 16175145191) (lf 7822284277342989189172) (lf 16175145191) (lf 16175145191))) (node (node (lf 95117487743115) (lf 3162479) (lf 129751902421006) (lf 95117487743115)) (node (lf 129205167038635) (lf 7600815242275805528080) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912858300559) (lf 7822257243650597011486) (lf 114912858300559) (lf 114912858300559)) (node (lf 140203907735787) (lf 9372080998813587701818) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 936836693155233928) (lf 286748) (lf 90163711967268) (lf 936836693155233928)) (node (lf 64325255864341) (lf 7379409281792660979736) (lf 64325255864341) (lf 64325255864341)) (node (lf 1098995421161226388) (lf 8265042157312772997160) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577781943) (lf 14161084424) (lf 16577781943) (lf 16577781943))) (node (node (lf 84122707067016) (lf 12482723875) (lf 130853829984306) (lf 84122707067016)) (node (lf 1144019871287689374) (lf 1080987066072563736) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1585320401457315920) (lf 12483739706) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3547567) (lf 14161330214) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138823) (lf 3277077) (lf 127558314950704) (lf 1138823)) (node (lf 1302559) (lf 16912449571) (lf 134154378182736) (lf 1302559)) (node (lf 42336097181701) (lf 927833887449874460) (lf 42336097181701) (lf 42336097181701)) (node (lf 1990891) (lf 113262583201856) (lf 1990891) (lf 1990891))) (node (node (lf 84122371432581) (lf 3293509) (lf 1044909887320424456) (lf 84122371432581)) (node (lf 127004935774343) (lf 927853686511222860) (lf 127004935774343) (lf 127004935774343)) (node (lf 8634004080183119200394) (lf 7527028273677414498334) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449960523) (lf 900822192269885498) (lf 7449960523) (lf 7449960523))) (node (node (lf 9961593097067841052682) (lf 3383707) (lf 9932570644) (lf 9961593097067841052682)) (node (lf 130303739125925) (lf 139647641436176) (lf 130303739125925) (lf 130303739125925)) (node (lf 53331750395921) (lf 9298113863140357341214) (lf 53331750395921) (lf 53331750395921)) (node (lf 16175177937) (lf 1080976074177347656) (lf 16175177937) (lf 16175177937))) (node (node (lf 83417800140907063963435012) (lf 139651063988252) (lf 97867675353126) (lf 83417800140907063963435012)) (node (lf 1107986125593821334) (lf 1080958478769815576) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 2023575) (lf 105564659515436) (lf 2023575) (lf 2023575)) (node (lf 2072701) (lf 1004407180038225934) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4630618117) (lf 3195173) (lf 14966980688) (lf 4630618117)) (node (lf 8191210140077751713934) (lf 1144021519816441908) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8412670172895966150788) (lf 12482723868) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906709733) (lf 139651667968076) (lf 15906709733) (lf 15906709733))) (node (node (lf 1006739467) (lf 3490133) (lf 936836692819181580) (lf 1006739467)) (node (lf 57728185999399) (lf 139654084190334) (lf 57728185999399) (lf 57728185999399)) (node (lf 130305886871749) (lf 102265185058846) (lf 130305886871749) (lf 130305886871749)) (node (lf 68726792233005) (lf 1135020368009855054) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9346855575561) (lf 1008885487810928656) (lf 91270202982438) (lf 9346855575561)) (node (lf 1369129474381381648) (lf 1080976070419251216) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 132505178579089) (lf 16107503656) (lf 132505178579089) (lf 132505178579089)) (node (lf 68727329300533) (lf 1080980472626577486) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 2080579607) (lf 954849988058832926) (lf 104465013653546) (lf 2080579607)) (node (lf 11585104749883086422042) (lf 9371756720948718764056) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1810587) (lf 918834391085056044) (lf 1810587) (lf 1810587)) (node (lf 17114816751) (lf 122606687879206) (lf 17114816751) (lf 17114816751)))) (node (node (node (lf 1006706695) (lf 3178801) (lf 1099008066416705644) (lf 1006706695)) (node (lf 352291) (lf 123157516910659) (lf 352291) (lf 352291)) (node (lf 57729259970569) (lf 116560447045660) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257863) (lf 864791196093382708) (lf 15638257863) (lf 15638257863))) (node (node (lf 15944059559947) (lf 3342691) (lf 81373390077966) (lf 15944059559947)) (node (lf 92919873962120) (lf 900799095143366672) (lf 92919873962120) (lf 92919873962120)) (node (lf 8707854109071898132620) (lf 9297969747952281223198) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9298240007368016167084) (lf 1080976073237823546) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 114908697059469) (lf 954870333587488792) (lf 13154648132) (lf 114908697059469)) (node (lf 8929043885775664726162) (lf 864774695634042904) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327135043605) (lf 8264979106917989695528) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298262528114529304756) (lf 116009215262728) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 48932092846089) (lf 1008898681950724136) (lf 15570108464) (lf 48932092846089)) (node (lf 69823350956091) (lf 8265042148516679974936) (lf 69823350956091) (lf 69823350956091)) (node (lf 1135030266232471756) (lf 1080987067414741036) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 1974465) (lf 134154579869812) (lf 1974465) (lf 1974465)))) (node (node (node (lf 40133852209157) (lf 3391803) (lf 738665108900970504) (lf 40133852209157)) (node (lf 125906229469349) (lf 1144016568389681187) (lf 125906229469349) (lf 125906229469349)) (node (lf 128107132035209) (lf 918844280247222300) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638257833) (lf 8265042163909842763828) (lf 15638257833) (lf 15638257833))) (node (node (lf 112709673787525) (lf 3482023) (lf 738678309751390228) (lf 112709673787525)) (node (lf 1053944578930204834) (lf 7379472327789397770256) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 131405532717199) (lf 9371783745845017919518) (lf 131405532717199) (lf 131405532717199)) (node (lf 140203907735759) (lf 8265042170506912530496) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 3422724115) (lf 107214463729692) (lf 97867541135396) (lf 3422724115)) (node (lf 99517816152213) (lf 1080950782188306456) (lf 99517816152213) (lf 99517816152213)) (node (lf 729111) (lf 8265060171711282511912) (lf 729111) (lf 729111)) (node (lf 16510779624) (lf 1044957718224109576) (lf 16510779624) (lf 16510779624))) (node (node (lf 2080612379) (lf 12886237248) (lf 13959299128) (lf 2080612379)) (node (lf 35738356228145) (lf 1144046256949018648) (lf 35738356228145) (lf 35738356228145)) (node (lf 1013431976714698912) (lf 13825917006) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3293449) (lf 1062972118746890278) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204363) (lf 3522841) (lf 1728568) (lf 1204363)) (node (lf 10551960982613777367054) (lf 17047249022) (lf 130857722298476) (lf 10551960982613777367054)) (node (lf 117111747322053) (lf 1144006672784883740) (lf 117111747322053) (lf 117111747322053)) (node (lf 8929278100447367282850) (lf 138551351017536) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 110511187370117) (lf 3457353) (lf 127552476479496) (lf 110511187370117)) (node (lf 1035920284480454790) (lf 1008922877850550356) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 42336231399437) (lf 9297915704756752678942) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846266603) (lf 1135009372893577274) (lf 16846266603) (lf 16846266603))) (node (node (lf 87420906365063) (lf 3539327) (lf 107762072190996) (lf 87420906365063)) (node (lf 129753983303844) (lf 9371756716550672252944) (lf 129753983303844) (lf 129753983303844)) (node (lf 132505178595533) (lf 9371954882630858309662) (lf 132505178595533) (lf 132505178595533)) (node (lf 8255332403) (lf 9371900862525073948744) (lf 8255332403) (lf 8255332403))) (node (node (lf 117110136283283) (lf 13087522846) (lf 107763280150566) (lf 117110136283283)) (node (lf 35737953542169) (lf 105563317338136) (lf 35737953542169) (lf 35737953542169)) (node (lf 5973385241) (lf 16107536428) (lf 5973385241) (lf 5973385241)) (node (lf 208915598835820) (lf 950349691261059092) (lf 208915598835820) (lf 208915598835820)))) (node (node (node (lf 9463472261) (lf 3326245) (lf 15839518828) (lf 9463472261)) (node (lf 106113677910161) (lf 105565330604067) (lf 106113677910161) (lf 106113677910161)) (node (lf 4899528711) (lf 13825064988) (lf 4899528711) (lf 4899528711)) (node (lf 16443613413) (lf 139651802185806) (lf 16443613413) (lf 16443613413))) (node (node (lf 5033517067) (lf 3375457) (lf 93467883945996) (lf 5033517067)) (node (lf 57727649128485) (lf 1144052856904466556) (lf 57727649128485) (lf 57727649128485)) (node (lf 130306155323589) (lf 113260301500446) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127639757) (lf 1135030263614505056) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 44531361898505) (lf 1144021517400522768) (lf 11409817642) (lf 44531361898505)) (node (lf 11289920815357093109794) (lf 1080987065535692816) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 8265082710607389065360) (lf 6862999535715749363752) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 13724904574675183108148) (lf 9372081009808703979598) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10268893331) (lf 1134996726899245086) (lf 129753781469226) (lf 10268893331)) (node (lf 105015911211163) (lf 1008906382290452504) (lf 105015911211163) (lf 105015911211163)) (node (lf 1728715) (lf 7600959372857044434988) (lf 1728715) (lf 1728715)) (node (lf 2089213) (lf 122607493185586) (lf 2089213) (lf 2089213)))) (node (node (node (lf 10134560903) (lf 3326257) (lf 76974940848136) (lf 10134560903)) (node (lf 1400995) (lf 138550679928899) (lf 1400995) (lf 1400995)) (node (lf 99135754491495030974873608) (lf 900822184887795740) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 16040911015) (lf 1144014372990861364) (lf 16040911015) (lf 16040911015))) (node (node (lf 42334217707533) (lf 3260777) (lf 936836692953399310) (lf 42334217707533)) (node (lf 127554691580040) (lf 6346391609265000529936) (lf 127554691580040) (lf 127554691580040)) (node (lf 61028331806735) (lf 900819991636017182) (lf 61028331806735) (lf 61028331806735)) (node (lf 9298240007367613317292) (lf 8265096210403906191418) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 88520417976457) (lf 131951596167192) (lf 15973220462) (lf 88520417976457)) (node (lf 31339638579237) (lf 1008889885857382424) (lf 31339638579237) (lf 31339638579237)) (node (lf 12544308434414017740820) (lf 7379562412976084877352) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2023667) (lf 1004393985495842824) (lf 2023667) (lf 2023667))) (node (node (lf 10330573028832560988168) (lf 810742501865848876) (lf 936856480001851440) (lf 10330573028832560988168)) (node (lf 106115691405471) (lf 1080976070956122136) (lf 106115691405471) (lf 106115691405471)) (node (lf 1040479) (lf 102266661453876) (lf 1040479) (lf 1040479)) (node (lf 3187075) (lf 14161313828) (lf 3187075) (lf 3187075)))) (node (node (node (lf 40134926082057) (lf 3350935) (lf 747672308692598792) (lf 40134926082057)) (node (lf 6641602578041397330052) (lf 1008911880586788928) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1044949476249747592) (lf 1144030862041055260) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 132506789388457) (lf 1080976072835170356) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 918813498284261508) (lf 3342709) (lf 10738630676) (lf 918813498284261508)) (node (lf 1417261) (lf 9297933711458680799248) (lf 1417261) (lf 1417261)) (node (lf 8781650092566125297806) (lf 7600959365160463040542) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1080995317913796814) (lf 9298077853035035983936) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 12013707411) (lf 13087719452) (lf 104464611000356) (lf 12013707411)) (node (lf 99517749035156) (lf 6641584554839210524696) (lf 99517749035156) (lf 99517749035156)) (node (lf 778263) (lf 1080977171541508136) (lf 778263) (lf 778263)) (node (lf 8389615675) (lf 950340894631034892) (lf 8389615675) (lf 8389615675))) (node (node (lf 2080595987) (lf 13691543628) (lf 936856480001851448) (lf 2080595987)) (node (lf 175926222979120) (lf 900806791724777500) (lf 175926222979120) (lf 175926222979120)) (node (lf 876647) (lf 16912924796) (lf 876647) (lf 876647)) (node (lf 3244301) (lf 1004407181917274154) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 155655) (lf 3244303) (lf 14160429104) (lf 155655)) (node (lf 12550627475) (lf 14228676692) (lf 134153170223166) (lf 12550627475)) (node (lf 614467) (lf 1144001175226662940) (lf 614467) (lf 614467)) (node (lf 1990885) (lf 116560715481146) (lf 1990885) (lf 1990885))) (node (node (lf 79791760605869320014209028) (lf 3506497) (lf 74770549178376) (lf 79791760605869320014209028)) (node (lf 1368103) (lf 1144019869408149568) (lf 1368103) (lf 1368103)) (node (lf 99740291179273090748661770) (lf 1144052852273938460) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132506789159081) (lf 9371900851529957670964) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1171471) (lf 3375485) (lf 6567806583544469602324) (lf 1171471)) (node (lf 59926403964965) (lf 105562780467216) (lf 59926403964965) (lf 59926403964965)) (node (lf 53331750412365) (lf 1080976071358775326) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175194349) (lf 9298113881832055013440) (lf 16175194349) (lf 16175194349))) (node (node (lf 15944596496403) (lf 116553870237724) (lf 134151425392676) (lf 15944596496403)) (node (lf 134152566636692) (lf 8264898033328603856920) (lf 134152566636692) (lf 134152566636692)) (node (lf 2023635) (lf 9298167911833444024360) (lf 2023635) (lf 2023635)) (node (lf 16980598971) (lf 1004407179904008204) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 7158066364012550996100) (lf 3490077) (lf 129756532932664) (lf 7158066364012550996100)) (node (lf 105014166282383) (lf 878307492533633076) (lf 105014166282383) (lf 105014166282383)) (node (lf 125908377247941) (lf 900814488306286620) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047258149) (lf 16107765832) (lf 7047258149) (lf 7047258149))) (node (node (lf 6198790635083801870468) (lf 3457357) (lf 78074720927756) (lf 6198790635083801870468)) (node (lf 31338833174565) (lf 131956429316192) (lf 31338833174565) (lf 31338833174565)) (node (lf 59928551661581) (lf 7600833264370896437278) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943787) (lf 1135012671428460608) (lf 16040943787) (lf 16040943787))) (node (node (lf 711647915559436422) (lf 9664225296) (lf 765702107344224292) (lf 711647915559436422)) (node (lf 35737416605737) (lf 1080966174814453776) (lf 35737416605737) (lf 35737416605737)) (node (lf 123709085573265) (lf 98967321215016) (lf 123709085573265) (lf 123709085573265)) (node (lf 16846315699) (lf 9372081006510169096264) (lf 16846315699) (lf 16846315699))) (node (node (lf 810731505810817156) (lf 100066498166814) (lf 801734195918815274) (lf 810731505810817156)) (node (lf 11511056563710483300376) (lf 16107372568) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 614427) (lf 7379508371979579588652) (lf 614427) (lf 614427)) (node (lf 1139548161054703836) (lf 14161182740) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 11074117765) (lf 3309863) (lf 1004417078864248894) (lf 11074117765)) (node (lf 864779649745617040) (lf 109964250497096) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 13893165191) (lf 17046683676) (lf 13893165191) (lf 13893165191)) (node (lf 15369543845) (lf 16107962464) (lf 15369543845) (lf 15369543845))) (node (node (lf 10403045515) (lf 3514795) (lf 107761535320076) (lf 10403045515)) (node (lf 57728186064937) (lf 8264825971336519286800) (lf 57728186064937) (lf 57728186064937)) (node (lf 130306960629957) (lf 139648580960286) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104396091597) (lf 8265006138411358617658) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 44533509398537) (lf 878296495538143256) (lf 129753110380592) (lf 44533509398537)) (node (lf 102816485367955) (lf 9372080975723843518480) (lf 102816485367955) (lf 102816485367955)) (node (lf 696403) (lf 927841590071377960) (lf 696403) (lf 696403)) (node (lf 16980549845) (lf 1144046260975550548) (lf 16980549845) (lf 16980549845))) (node (node (lf 12282159251) (lf 13087604776) (lf 114354578456624) (lf 12282159251)) (node (lf 1126004372998078634) (lf 1080966175351324696) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 2056347) (lf 9371864818334892130348) (lf 2056347) (lf 2056347)) (node (lf 2089153) (lf 1826976) (lf 2089153) (lf 2089153)))) (node (node (node (lf 13355835527) (lf 3326259) (lf 720657313366704136) (lf 13355835527)) (node (lf 88255274378863047984037892) (lf 954870335869190202) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128106595147973) (lf 1144016568389681180) (lf 128106595147973) (lf 128106595147973)) (node (lf 13282128667113555558440) (lf 9371783757939645825076) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 81000834017453136398098442) (lf 3244397) (lf 107761669537806) (lf 81000834017453136398098442)) (node (lf 10994736873683535806474) (lf 92368640737296) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 100949364644900102929465358) (lf 1135007172259708958) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1648378493627318350) (lf 9371954898024021098554) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 7674566190327676371080) (lf 107212987154460) (lf 7674593222366639472676) (lf 7674566190327676371080)) (node (lf 64324987412501) (lf 6641539518842936737816) (lf 64324987412501) (lf 64324987412501)) (node (lf 1098999269653364932) (lf 9371810772940340330536) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577880247) (lf 116007603994632) (lf 16577880247) (lf 16577880247))) (node (node (lf 88520954912905) (lf 1491107) (lf 107764085456946) (lf 88520954912905)) (node (lf 140200551833759) (lf 1080980469002698776) (lf 140200551833759) (lf 140200551833759)) (node (lf 1826975) (lf 16107601972) (lf 1826975) (lf 1826975)) (node (lf 3318163) (lf 122606686961702) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204357) (lf 3490065) (lf 1826864) (lf 1204357)) (node (lf 156132597514260) (lf 1966243) (lf 130855037943876) (lf 156132597514260)) (node (lf 1613893) (lf 837761893560287260) (lf 1613893) (lf 1613893)) (node (lf 1990887) (lf 139650460008506) (lf 1990887) (lf 1990887))) (node (node (lf 92919001325703) (lf 3195205) (lf 1044909887320358920) (lf 92919001325703)) (node (lf 10847144904496058220550) (lf 927851487487967304) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15772278987) (lf 6862945487022662680606) (lf 15772278987) (lf 15772278987)) (node (lf 7449976939) (lf 1144046258828066868) (lf 7449976939) (lf 7449976939))) (node (node (lf 43432789794823) (lf 3506557) (lf 81367618945044) (lf 43432789794823)) (node (lf 59926672416781) (lf 123154966773776) (lf 59926672416781) (lf 59926672416781)) (node (lf 53331750412305) (lf 9298086841542593069086) (lf 53331750412305) (lf 53331750412305)) (node (lf 16175194321) (lf 9371954901322555981888) (lf 16175194321) (lf 16175194321))) (node (node (lf 46732801155093) (lf 16107462684) (lf 936839987327270950) (lf 46732801155093)) (node (lf 855784546461073558) (lf 6641602569237720039448) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1826967) (lf 98967589650476) (lf 1826967) (lf 1826967)) (node (lf 16846315707) (lf 122605076348942) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 4630585349) (lf 3490079) (lf 14161576004) (lf 4630585349)) (node (lf 8191210140627843104918) (lf 1008905279020490804) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 7822338331541218279556) (lf 1144008871808172060) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852564549) (lf 123158993305676) (lf 7852564549) (lf 7852564549))) (node (node (lf 7379454317793767399558) (lf 3375445) (lf 765699906978791436) (lf 7379454317793767399558)) (node (lf 26940786663433) (lf 1144037461594194016) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912724082885) (lf 9371720695450234617886) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941613) (lf 1008918478931624012) (lf 1941613) (lf 1941613))) (node (node (lf 927828394321764486) (lf 100066498052112) (lf 11007164452) (lf 927828394321764486)) (node (lf 11215908654132547092496) (lf 9298023783451228373008) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 114912724066449) (lf 109962437656616) (lf 114912724066449) (lf 114912724066449)) (node (lf 68727329415221) (lf 9371954907919625748556) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 954862087250813060) (lf 900827138461597726) (lf 936842186350592042) (lf 954862087250813060)) (node (lf 11585104751532957909034) (lf 7084360455804573614104) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1810643) (lf 1080962878158569516) (lf 1810643) (lf 1810643)) (node (lf 14093884496544365527102) (lf 1062972117538930708) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 13221798021) (lf 3244331) (lf 1062972120760156228) (lf 13221798021)) (node (lf 1008911880453030032) (lf 116561320263764) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 57729796874309) (lf 1144013269854748700) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449927719) (lf 17047617662) (lf 7449927719) (lf 7449927719))) (node (node (lf 13624500363) (lf 3228003) (lf 130851279847436) (lf 13624500363)) (node (lf 128104447402149) (lf 756683904920027152) (lf 128104447402149) (lf 128104447402149)) (node (lf 8707854109071898132676) (lf 7822230222052832739358) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 130307497500845) (lf 1080973874214535226) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10035389090457605734408) (lf 107214598766616) (lf 127554087092280) (lf 10035389090457605734408)) (node (lf 133602945163411) (lf 810731499300290584) (lf 133602945163411) (lf 133602945163411)) (node (lf 1728659) (lf 1144014372185554984) (lf 1728659) (lf 1728659)) (node (lf 16443416757) (lf 1826899) (lf 16443416757) (lf 16443416757))) (node (node (lf 6715326495144419672198) (lf 900827139132686376) (lf 12751192112) (lf 6715326495144419672198)) (node (lf 9224227823600260169882) (lf 7600923333064909127704) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14832804045) (lf 8265096202707324796972) (lf 14832804045) (lf 14832804045)) (node (lf 2072769) (lf 122609506451536) (lf 2072769) (lf 2072769)))) (node (node (node (lf 1122313) (lf 3227961) (lf 936836692550746120) (lf 1122313)) (node (lf 95119098552453) (lf 131953878130746) (lf 95119098552453) (lf 95119098552453)) (node (lf 128107132035269) (lf 131954280759324) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789404873) (lf 8265006135112823734324) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 112709673787531) (lf 3211631) (lf 134149948997646) (lf 112709673787531)) (node (lf 129204227498123) (lf 8264898028930557345808) (lf 129204227498123) (lf 129204227498123)) (node (lf 114912858267791) (lf 8264979101420431556638) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507192090831) (lf 7527172407557188288576) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 936836693155217544) (lf 1335324) (lf 11006246948) (lf 936836693155217544)) (node (lf 64324987297813) (lf 7526983234382605828120) (lf 64324987297813) (lf 64324987297813)) (node (lf 729171) (lf 9371846801737359360040) (lf 729171) (lf 729171)) (node (lf 2023669) (lf 14966390792) (lf 2023669) (lf 2023669))) (node (node (lf 87971199107208) (lf 12482797626) (lf 134152364916786) (lf 87971199107208)) (node (lf 1144019871287656606) (lf 9298167903037351002136) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 193520556818520) (lf 12886392896) (lf 193520556818520) (lf 193520556818520)) (node (lf 3178761) (lf 14966636582) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1204359) (lf 3293461) (lf 134155384815664) (lf 1204359)) (node (lf 10551960965571011592206) (lf 16912769148) (lf 129757942218856) (lf 10551960965571011592206)) (node (lf 97926681079912863791333380) (lf 954855485616750620) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925315) (lf 116561118134336) (lf 1925315) (lf 1925315))) (node (node (lf 92918464454789) (lf 3342661) (lf 104462731952136) (lf 92918464454789)) (node (lf 127005875298439) (lf 1008918479804039244) (lf 127005875298439) (lf 127005875298439)) (node (lf 1679437) (lf 7600815249972386922526) (lf 1679437) (lf 1679437)) (node (lf 7449960491) (lf 918836590779400250) (lf 7449960491) (lf 7449960491))) (node (node (lf 9961593097067841052678) (lf 3408255) (lf 936830091722686484) (lf 9961593097067841052678)) (node (lf 130303739125901) (lf 7084360451406527102992) (lf 130303739125901) (lf 130303739125901)) (node (lf 53331750363153) (lf 9371900839435329765406) (lf 53331750363153) (lf 53331750363153)) (node (lf 16175145169) (lf 7822347338732888768584) (lf 16175145169) (lf 16175145169))) (node (node (lf 83418980840614172431630340) (lf 756691601501478942) (lf 11140530214) (lf 83418980840614172431630340)) (node (lf 1107989974220062870) (lf 98966247473176) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1108007568218308758) (lf 112161729380396) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 1711436586065756268) (lf 1004417075643023374) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 2483200005) (lf 3227941) (lf 15570985064) (lf 2483200005)) (node (lf 88521357598865) (lf 102266795671587) (lf 88521357598865) (lf 88521357598865)) (node (lf 1630279) (lf 12885426204) (lf 1630279) (lf 1630279)) (node (lf 16443580645) (lf 116562057658446) (lf 16443580645) (lf 16443580645))) (node (node (lf 2885787659) (lf 3359067) (lf 1062937482385784844) (lf 2885787659)) (node (lf 57727112241161) (lf 139654084452478) (lf 57727112241161) (lf 57727112241161)) (node (lf 112713566560397) (lf 105563719991326) (lf 112713566560397) (lf 112713566560397)) (node (lf 13429720636300764741676) (lf 1144027567264612430) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 26939175854093) (lf 1008885487811190800) (lf 11141382182) (lf 26939175854093)) (node (lf 11215908654132547092496) (lf 9371864802941729341456) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 123709085524113) (lf 138549740404776) (lf 123709085524113) (lf 123709085524113)) (node (lf 68727329169461) (lf 1080987069696442446) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1677910023) (lf 954870333990141982) (lf 107763548586026) (lf 1677910023)) (node (lf 94905178124557991190806554) (lf 837769596450062360) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1827019) (lf 131953610555436) (lf 1827019) (lf 1827019)) (node (lf 17114816703) (lf 122606956314666) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 2617319431) (lf 3211569) (lf 5239505895649074839560) (lf 2617319431)) (node (lf 417827) (lf 123158390030432) (lf 417827) (lf 417827)) (node (lf 57729796874249) (lf 123157516910620) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257831) (lf 918834391621926964) (lf 15638257831) (lf 15638257831))) (node (node (lf 15944059559941) (lf 3178857) (lf 87970460073998) (lf 15944059559941)) (node (lf 127554691580068) (lf 1008885487810871312) (lf 127554691580068) (lf 127554691580068)) (node (lf 8707854107422429315212) (lf 9371756724247253647390) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8855504637150434525356) (lf 9298077849736501100602) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 88520417992841) (lf 1008889885857439768) (lf 13959954512) (lf 88520417992841)) (node (lf 8929061900174174208146) (lf 918817891967795224) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 12544308436063486623812) (lf 1080966176425066536) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2023543) (lf 122606285029384) (lf 2023543) (lf 2023543))) (node (node (lf 10330428896601853558792) (lf 131952670957608) (lf 15838576688) (lf 10330428896601853558792)) (node (lf 69823350956063) (lf 1080973871932833816) (lf 69823350956063) (lf 69823350956063)) (node (lf 1826911) (lf 1135039059036438572) (lf 1826911) (lf 1826911)) (node (lf 1843393) (lf 1004393987374891044) (lf 1843393) (lf 1843393)))) (node (node (node (lf 22541666230281) (lf 3440955) (lf 90169080578056) (lf 22541666230281)) (node (lf 99517413499013) (lf 1144016568389754938) (lf 99517413499013) (lf 99517413499013)) (node (lf 1044949476249747652) (lf 927851479636181020) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 128108608430249) (lf 9371846808334429126708) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 112711552868493) (lf 3178869) (lf 87970862727188) (lf 112711552868493)) (node (lf 1053936882281627786) (lf 7600833256674315042832) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 131405532684431) (lf 7822284265248361283614) (lf 131405532684431) (lf 131405532684431)) (node (lf 140203773485263) (lf 9298059838636526469184) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 3422773267) (lf 12214099996) (lf 11006312484) (lf 3422773267)) (node (lf 134702322573477) (lf 9297870665461944008728) (lf 134702322573477) (lf 134702322573477)) (node (lf 680007) (lf 1080976072029863976) (lf 680007) (lf 680007)) (node (lf 2056315) (lf 1062965519663857672) (lf 2056315) (lf 2056315))) (node (node (lf 1946378259) (lf 12885450816) (lf 15570108472) (lf 1946378259)) (node (lf 175926223028280) (lf 9372080980121890029592) (lf 175926223028280) (lf 175926223028280)) (node (lf 843877) (lf 14228570196) (lf 843877) (lf 843877)) (node (lf 3326217) (lf 1071972720931880998) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1335435) (lf 3375389) (lf 1826872) (lf 1335435)) (node (lf 88521357615255) (lf 100067638149155) (lf 134156257230956) (lf 88521357615255)) (node (lf 125907840344261) (lf 11543085084) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876069) (lf 139650862661696) (lf 1876069) (lf 1876069))) (node (node (lf 92919001391241) (lf 3162443) (lf 129751499767816) (lf 92919001391241)) (node (lf 8486322021408760414342) (lf 131955624009812) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 59928551710733) (lf 9371702681051725103134) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906726091) (lf 1144016572148334650) (lf 15906726091) (lf 15906726091))) (node (node (lf 113809185431687) (lf 107212987195422) (lf 114359142055956) (lf 113809185431687)) (node (lf 1062944631225090188) (lf 837769595913191440) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912858316945) (lf 1135039058096914462) (lf 114912858316945) (lf 114912858316945)) (node (lf 16846332147) (lf 1080987069293789256) (lf 16846332147) (lf 16846332147))) (node (node (lf 99516071190661) (lf 810734797835231262) (lf 114360350015526) (lf 99516071190661)) (node (lf 31339638497305) (lf 109961363914776) (lf 31339638497305) (lf 31339638497305)) (node (lf 6510288969) (lf 138550008840236) (lf 6510288969) (lf 6510288969)) (node (lf 16980599029) (lf 950350790772703252) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 10000343173) (lf 3162407) (lf 15973638254) (lf 10000343173)) (node (lf 123705863954577) (lf 105565331415104) (lf 123705863954577) (lf 123705863954577)) (node (lf 13893181639) (lf 14227767324) (lf 13893181639) (lf 13893181639)) (node (lf 15906676933) (lf 123159530176596) (lf 15906676933) (lf 15906676933))) (node (node (lf 9597722763) (lf 3408225) (lf 9395634188) (lf 9597722763)) (node (lf 31338833158153) (lf 5829855753602429288464) (lf 31338833158153) (lf 31338833158153)) (node (lf 114912724033677) (lf 116558836432926) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127639725) (lf 1144037462869262432) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 44533509398543) (lf 107212584484888) (lf 1062942981286101034) (lf 44533509398543)) (node (lf 11289920812058490978322) (lf 9298167898639304491024) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 8855378520966094717072) (lf 7084360464600666636328) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 13724936101521842143284) (lf 1080987070099095636) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 10671562903) (lf 1135014319085289502) (lf 134151828045866) (lf 10671562903)) (node (lf 138001528610987) (lf 1135007171857055768) (lf 138001528610987) (lf 138001528610987)) (node (lf 2056403) (lf 8265042159511796252716) (lf 2056403) (lf 2056403)) (node (lf 17114833137) (lf 14161281080) (lf 17114833137) (lf 17114833137)))) (node (node (node (lf 11208302727) (lf 3162419) (lf 720654014831771656) (lf 11208302727)) (node (lf 1466531) (lf 138551552819324) (lf 1466531) (lf 1466531)) (node (lf 99135754527523827993837576) (lf 954865381221548060) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15503777959) (lf 7822257255745224917044) (lf 15503777959) (lf 15503777959))) (node (node (lf 42334217805837) (lf 3309929) (lf 93468018163726) (lf 42334217805837)) (node (lf 127554691563656) (lf 86871082516496) (lf 127554691563656) (lf 127554691563656)) (node (lf 61028197556239) (lf 918834390145531934) (lf 61028197556239) (lf 61028197556239)) (node (lf 1957999) (lf 1080980471284400186) (lf 1957999) (lf 1957999))) (node (node (lf 114908697043081) (lf 131951596429336) (lf 16375873652) (lf 114908697043081)) (node (lf 31339638579221) (lf 131951596109848) (lf 31339638579221) (lf 31339638579221)) (node (lf 134705007206597) (lf 7527136365566029725736) (lf 134705007206597) (lf 134705007206597)) (node (lf 2089207) (lf 1004396184519131144) (lf 2089207) (lf 2089207))) (node (node (lf 10330573028832560971784) (lf 878300894926897196) (lf 1044942872669356080) (lf 10330573028832560971784)) (node (lf 106115691372703) (lf 9371864807339775852568) (lf 106115691372703) (lf 106115691372703)) (node (lf 778271) (lf 105565196386356) (lf 778271) (lf 778271)) (node (lf 3195139) (lf 14966620196) (lf 3195139) (lf 3195139)))) (node (node (node (lf 79790579942186610048679940) (lf 3375425) (lf 91268592222216) (lf 79790579942186610048679940)) (node (lf 8412526040113757855906) (lf 1008913531800387648) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1044949476249731208) (lf 1135030259721961500) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15638241481) (lf 9371864822732938641460) (lf 15638241481) (lf 15638241481))) (node (node (lf 7527046280383705464964) (lf 3252619) (lf 936836693356052500) (lf 7527046280383705464964)) (node (lf 26941055131685) (lf 9371720687753653223440) (lf 26941055131685) (lf 26941055131685)) (node (lf 8781650092566125265038) (lf 8265042151815214858270) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1144046262788374734) (lf 7822347334334842257472) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 12013723795) (lf 107214866432028) (lf 107763145932836) (lf 12013723795)) (node (lf 134152566751396) (lf 819747501359038488) (lf 134152566751396) (lf 134152566751396)) (node (lf 974919) (lf 9371873823335123632168) (lf 974919) (lf 974919)) (node (lf 8523833403) (lf 116009215295500) (lf 8523833403) (lf 8523833403))) (node (node (lf 3959676955) (lf 13691805772) (lf 107764890763326) (lf 3959676955)) (node (lf 12953575585) (lf 954849988058529820) (lf 12953575585) (lf 12953575585)) (node (lf 942187) (lf 17047142526) (lf 942187) (lf 942187)) (node (lf 3293453) (lf 1004410480452206634) (lf 3293453) (lf 3293453)))))))
set_option maxRecDepth 524288 in
private def p39301 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23fc47c53a18bba4e829c5d38b10554d563c587890c3915b62a4856c905f20bc9aa83f8a75f17943c683e50f754eae2a493aaa75b10dc2cb53ab8b9e15aa9d4c5490ad54e9e20e8566a74b15242b353a3918e231298ec69b0e0a4c729d0c5a1270217ba9cfc1fb041d4e76107882110314e6e0fa81b5266208629ccc1b526c502c62218596815f02bc00580b0a72f15d42f753958e8a1d3430e5393831a4d362a3934ca7230d041e2538f8efa1e629c6c34107914e1e2ee9386a717245445e534f8bba4d3a9c4c5e707be072c11753878bde22f448a934f9056244c9a749098bba24229c2c203023208b29c1d22d27030fdc9bfc8c526ab231c44348b1a6aa22c29bec8bd26f7245448953798ec6072c9bbc34107254dd610285e7245e0f240e281cb06a94dce45e922ca6e30f840e5922ea6a30f5c9a8536f8b4217ba9b6c7ad1226245443f83f6a6d70f5c2ef8909a6664d5c4848573121622fc2f75369887e11f29b3d24f0f314d964858908a6c7177c1e981ff04314d8648688b30ab54d7e45f922ca6bb22d4463890f0f314d6e3cc924f245922ce48088b2a6b3151c2cc855b24b248b29abc5dd0ef24ccc3d6890926ab242c48b53539162242c40c53518bba1de49998909121620b448b934f8432160c3d6534d8ab64d2e45989011046083a9a4c239268f06fc0f5524fa49e24229a2c1c303d54d0e2a4874b24b618729a0c72b0f314cfe463882ea67b494410748219216208299dc3f710564ce648a887ea66f070c99ac76b07254cce3bc8798a663083c997c82b265b245440f532b837e48ba36ec5e10db94ca6101822e84cf00ec13353278b9e10742b4532581864a0a41fc081107e240c3f752e584b6197c972525d8ec24972991c6150c3206041ab5321808a040a98fc0c301f54c7631a86d6a6370cbc947d28f10694c163279304820b03342e44101820200340825319837e07b226cc65d0d4e136415053178d420bd298ac75f0ee94c3e12f930e909b1a5c986428d80b20944426828d0bee17f413292fd26192136128883f1082240c4828833109a09942fc930ca62734a469383411a554c460318596a61f05f41bc928c90db20d4482886ca61b02ec173530b8b9615aa984c763260f1a243ba530584a20a9c145530381920bda980c405094e106a97fc5c9245212dc08152fd909620ca44ac8bb11294bee95b8832a5f312e426685c8a5ef110423e52f5808a069a979c4c90b914bc6329861ca5df110c01352ed880a155420c52eb84be183430a82a1002e0d62974c25f002a0074150860f06b14b9e026856503594b96035829ea4bb197c2cb48fd809a49723f5c7eb11f9236e47f88daa5c71a6c36a52e18412081c01347fb920a1fea96fc84f0fc649f296ec6150df51f6e3ed8008a5b7019417b860d05414b6609b832ea5af081c1e452d584a60cf23efc7df00114b4e32086d4845708ac09352d18d521722967c8f911fe239a966d2ab066910d620484cb08694b2e202862f0aaa106a42fc4c7096a172240ec90310bd1fb63f6881ca593170c26a52c790c623fc42752c58c02238c48188caa587102421a52c180d6165a47dc6510d15224e44988f111f54afe94788e48fbb1a4c12a87dca57b019414e52bb8ff64a3e48288568fbb02dc25387dca50f096494347dd8d6e238c3ee928ea57313dc2cb48eb8fd623aa95bc903107d4ad612c804f0c8e0a0a951c8e30d6d210e951883e8fc71f8c42152b390a6235630087eb11a94ac6205806709ee196c22552af8da64ab634e869f0b914aae41f890310a90a5e30e8027052e1874013876d255307341cb52a7803a0bac1ab52a590aa0cca951c7dd2543235c332529f87ea0cc294ec8412537241442652998d420bda435c85f120621aa3fcc84b0ff14a5e204804f0c8e10c240bc409009e191c21947e7832e1f9c40b484b9206212a430c90510c1001e12b8007067d136600a82f689a713642d884d2a52b123426a529391d21ffe45d87fea5231ff4448c8ff11214a3e42582e6a51b1c841ab528b84b2013c3238280a513239c41bc8ff106d4a1e322872106ae003c14248cf8fc6233c300528581924a0e35382f6a5031adc425890311c549fe32586648dbb172c2fa46d98db2181436e527d84aa0164146412f922a20aa096c12d002a04ba93dc0570c9a0a3293cc0cf0b9149de06585c8a4eb032435082faa4e7197434d8702913b23d444e52718bc249be2a48596a487178c921526d88ce165a935c6a70df949a635482f6a4cf0f34932c7910f1e1872931d231046a49861018026a4bf110422182a0a4bb10242b286430869496e35286a30b91496645f866b921622c2334c66b0bee19a292bc20301a1495645989011045494e10685ed24a32084927c90b117d493624184aaa497124428047b38bca165c3d985c8a4930f846fc5247834607b22bec5830afa1eb2922c5e3087e122428c84faa48710fc27f52418f0e1e9a91fc78d0e4e0d5a91ed07b210e0ad484747018d4e0bea37fc7010c1a1bfa91dc5df03fe1dfc10d92398f5a48de41788c7123548d63b6861c878f07ec1d843c5878e171c1e252338c961a5c3735231838a080411a46cb8d7a1b2c30e46cd8d7e1b3430e522f840a08ba916c5d90b3217ba915c515095517ae2d085eaa453030406285c8a44f05f41aa522584a2099a911c04501f9) (ReplayFast.packedGroup 6 0x99a472c25d25b5238612e931691a7094c98648cd8c564c0226cc25d09b1231e00f92a691170adc93d421b8bbe086a144c25305110cfe12b833e867b095c19e433b84ae0cea145c25305150b9e12a82e685c7095417142e584aa0b92174c25505d1105e20284168833101420c441b880a106a132c25104c909ae128826a89cb176c272455b8a8e156a2abc5470aad15762a3855c8be317642f847ad8bba1eb210bc5df042d08762ef821c8f5f17743d747ab8bba1eaa275c5db09d513a62ed84e889c7176c27144e78bb6139a134c25104d1098e128826290f7222c43d480f918e203a413c8c7104d1f8647f87e0902723fc40947f391fe1fca437c8ff10dd228e48288a28fbf24143ef488f920a223a41ac9051069229e48288e4914b23d4453480d91ea2032434c90110d1227e485889e90fb242c45245ab922a16aa439c91510e51fa643e87e8919721f447948bb90fa238244bc87d112d202645d88088feb22ec3fa487191e221c240ac8f1102918064818600890f240c24347db92061f6a45cc90311d9200e48188028c03232c30048b791a61802451c8cd0c0116ae45b85aa913f22e42d54487913e121a450c8a1090d1fa6451848680131fa400447e18fc20022147c253051d08662ef8218a8cf16842f6c5d90bd94e9e2e793a6a8cb06fc11747b18bba1ec22b3c5d10acd4ef62f093bca653179c994532b8bce4caa965c0392595213612a884ca607097498152bd84b64af2992c25d264949d612e9274a51b097c946528786ee4a1a92fc25b24bd518e32e926aa4d30974934524b8bc6492a91fc25f247d1c0612e8700850b0964142428384b20a0a216c409085910ce20484328e53153439441838a9e060a13fc25904fd0a0612c828084fb096413e429f84b60a7a150c25b05410bce12e82f28beb17842fa429d84b60a7214dc25b05350a6612d82988ad315242b44495881a1252217c409085d10c6204843089f7178c27d444b8816112a17dc25d05f50bd612e82f485f3097417c42f784ba0bda27ec5e309f913e62f184f889ff178c27f45018bc614023ddc5e50f750d5e12f835686b3097c1ac435584be0d521a9c25f06a5489e12f9226a8c3070c0f742338bce08ca116c5e7045948be2f3922e845f179c11742318bce08c29f7c3e127dd48c62f39230a8bf1a0c3ba42358bce08d2a2ec4410b2d516e10b85a709c9516621f852508f9515e2d085eb8bb207749db85eaa8ab122426a47518a5e11e22b3c5490ea2159aa29c5e3087e165aa28c7a90ef21f643cc8683289f1cac3ba544d8cc6118aa25c36d06de45daa24c8751059511e0f581ef03364f7a9c2c5e7270911b62368596a88b0f840e58392a6c31cdc9b054438bc2173429585f4a8831cdc9a653618a8e4d82a1fc8b5121d50f631d868aa877070c0f653618f32064c9b0536f8bb24dbaa1cc119023a009a9ecc1bf27b117be2ec85eea86f08ec9b854358bc208ec99554338bbe06d410c5431831a4e7aa17cb95031a37429a7c50b283d495612c934e8f0b06149d447838f0a1e0c30e489b9202226a2acc547031a4e7c92a8558a85b4edc0eb4829911620a2489c9150bba244c3d6486391fe218aa15c77f285307ec1ec9387a70e15d42b99238a84f03d401354258a8e1562a11c0db042150864108880a83f10e4230541d830a4f0aa0dc25906fd4d360c9934ca833104422c54178326083aa05c37f28160e02a0ac367041d1f9600488bb0fc94ffe1f193fea82707d49e0c5df27814f5e3a993d6a8230e6c1fb528384ba4a0a0edc1b503b5503e0c2820ea81b151c0c2855aa817012c14054098b2607a245ac8c7116920464458810a80f0e841cd8b8e9153245445452998f0e4e320efc25d2531075e0ef857503ad50162d4820ea807076ca00c81b11054f0e2a493c2a74f15249d353278a924c9a9ffc341266d159e21185668ad715242e887530ad54a163b59285275d4ff60c281f3041d4f0e3a393c2a7af15242e893d6a7f706fc2f38237045a07bc0f5811927f548f68c882cb24794fee0cc93de918b2314463888707f94fe62919242a7ef0634107533b8bbe4cea9fac54927ad4fce9b28880a50b1e341f18205250a4fba91cc5dd24714db62ee936ca7e306940ce8026a7df179c0e5820504694fb60fd93cca7d7036c10653e9891217229bec5c509ad0e462ec877926f90e3e1c7859507214f9e41388c7121d48e691c8218a7cb16cc2da83c8a6e3179c9b85339a6720fe29f1c3e326ed4f8605081eea7bf0254044802690eb242c43a53dd807a03fa3b2c7650ed21872444c88b111122b647a88aca7b701e40ee537d8f5a4df42f75285a50a0f2a9ecc5e707ca48ba9ebc1a30ad54f561a08380a7a70db40ec53d18a9a17229e7c52909fd4f360c5820e91a321c430088f111a14f2e03c81d8a69f18ec13f532d83ea1de41ec820f265a4d3a9e4c20f265a244a9e2c5e727894e262f383df2712016c11953898bce0f7c9c493290402009a9e3c59f0a2e17b29e2c3dd245d4f0e2e8856aa72f0ce41c9482b90fe221c48a88c7105623149cb8218a617152498553c1a6de06d446482191063222c41853bfa29a457c1b5912ea77b173429985f4a77716849b793b983b64ede460881b9202206a9dac7610eba18729d9c915269d4cee99d8218a763221c46388c50bdd4ce699c891291f3)) (q (ReplayFast.packedGroup 6 0x19743dd55f7a6f61eaaaf9d3a52be64ea2afad3a9274a05f4af9c04d034d57c62d985b5079557be29c868708f957b629c9296abd74974150451381b6144c0a455e9a462579c11a88ff0b8a111c27d55e78b26072427d95e58922009aaf1c4ff09fa164c2e28234abc301140248568a8735744a1c9261aba208cc11881c924c1577e04b808b004d568602395a0abbb02fc09555db8cce576645d883cabaf170c26755d5840a08c2ae9c447023e13eaadbc0a32b6d5126a2483b0aba308040e2822eab9f1cdc9ac46f98df2105aa43c201290d573633380812b971fd446f55c9917e4dbaae3c2010b9157162788540ab8700f407e44e78a0e120c27355c18e4e0d52a50c1c9294156fe0fa9432a6bb4d742ad55bd8f161eeaaddc6b50f3556e618d9275064956de34395b58a7211faad7d5af2b6e56d48d255b785fe0c2c85e55b5860a42faad7d16f2b5e45aaad9c2ff061a46f2ad8c30723ad56be18090b8ab5b05e40e755ab809656a63228284ab4f32cc1ec8decab4b013496146558caa194c2cb55a3ab0a17b2ad0c64106320a12acfc121045956762089424a87f50fc999559b8e4a489aaccc3c924d20f12acbc00d05ed0b8e05d82e2ab2b0c5c0ef559385da1872ac8d29b10ad563e0fd8210ab1b428c82f814121ad562e48183f69b330294a304b9397263662ac4c18b1209561e35b833911c60ed442582e6972736543eb8b92ab0b244c45e5583904e21e29afc82126bd06be2e986c7099d06ae0d7800f035523d628a80db11e956060c6890489d322b427455718d0611da6ecc657054136be410939e972736543e78d951726307cac095831bb20ffc0c68dae916f1b8c45b4dd78a6a05a26d7c7d51baa375c9168779117e4d84410866b1b5e4e7c2ad8db90e5655c2ac0d5811b29560e3ea8b94ab031f546db4dd98faa1f1c6ec557f869a0d043aa557d8b56207aabdc04701f555e624e85aaaaef032401348a1919e2282472c0c911c955d63bc9360a5a71a849695573831a07d499e936eaae31d8c1a08775071e0e041bf804b0c760b3c140556fa73e55b6928936eaad7147427e5569881a1722ab3c1b10725559637a84f8aac71cdc9c755618912135aaafc6510c6e1872aaec6ab019e0bda94cc2052531556e0ff83d90efe4e1aaacc6412aaf011c14255558c7a554e34d861caaa30d04aa7c78d079155369488416aa97042c10b4dcf9122105a5c9cb93172216846e74b938b3a16645c946f9912e20f237bc6f90dee1872aa4c63f0861551e1018123045955160fa8218aa87112c2cb55418e6e064c891487b876221ec488553f87a248baa9ed5292a7749442f75539a74617baa9bc0bf01f554d63c687baaa67164423e5531887e13e2a97d385288d54b604781c103d154ae45f949990424d94a4c45a58b4a12b2a94c1f5041d549e04781c103d9549624185aaaa471d7439455218b2a07aaa8fc5c509a95476024951b8c8610caa8cc10b043551d621c9474a75b4eb423054a58b32144420894a4aa2f047c01354a9a952156aa8ac4330c7e1352a6ec43929b953aea7587a6a547180495155138d2216aaa88c09f03e1543e04f81eeaa1b07cc11a550b869a1ca2a84c59303d900263f48008aa0f1a0430e55058c8e4b0aa81c59503dd22b645688c2aa0306fc0f754ff8a0e51d2a7ec75d06a553ee46b88b90dc953e61f3822ea9ef103c25554f5809210c2a79d30d05bd53c605f80fea9df226c22d54ed87ce0e4aa75c5c309ad53a62f9824ea9cf010c05454e58e96108c9d254e38ed60f9c3dd48a5820e08d2412c8a51049538634486810861537e02d80a8a9bb042c48a54db802e069a058c06301615036395940ca9b31de43d554d7808600f426954d5808a03ea9a9d35303ad534e245861ca9a31d9c1a28728a99f16a43d654cd8c3a532e24786ef09f153261e185c8a98f081411a54c5807e02a2a61c01d034d524e0e39492a507032494147858e561e1227ad25b09ea1252a60c43f09f552fe24684d0a97b10e427254bb8cca228c46c54b98c7a1b52a5bc48b0b9152d605f8102a4c7073493154b38d5e1c62a58c1b503ea085aa57c5ef03ea22f40978216a95b4cbc10b54ab81461a24a2c54a98cd6529e45f85eea94b509433594a3917e17b2a50c1c5004d527e3bc87aca93b08cca4dc22d040a0fa2a4cd4050f3151b6344946d08f5525e4868798a92b198c3ba54938686060aa48c6430861523e98d9224a91b120c272548b8b4e1392a44c627244949662f692590ab5521e0e28182a90b1974150548387a208d2a40d297070d51fe3f288b6a8fb18e421852a985224aa2a3dc0c3020551e60278647050951de09788bd0bd951d624184e2a8e70dd41678394a8e320849e6546f86820e3aa36c5910ee951ae9d293a9034a10c2a34c775081e198c22c545ba74a013421853bba7760392a28c48909f512c625885c8a79f1a2423f53c783fa50ca9ddc7e10ff94ec63b18774a73710fc23b538980b6018427d5343830a4eaa98bc0ad007e010c2b6530d807e010c2b45301839a4b6e0308596a54f109c9d2527b830a15b2931c1c7004d494e3ca9450a4771d0c9a149158bb6516a485c1cb271124162ec93ba920717649d849018bbe4e6a415c5d9105523fe2f3926291eb176492947dd86121f72479c3d9247523c62f193ce91db17649e342678c66) (q (ReplayFast.packedGroup 6 0x18c47bc4ff3906a215c1994f9981760b9a7afc5e50bce0fb27aec5b90bca17842d6927d0fb13d462f185e720a90a362f185e72c7a3d448008f75051a41547cc428dac7a178c2f2828d24e63fca7a8c5e30bca189c132883510ae41447af96991ea20a349398f5cad33178c2f38333026604b2828c5e30bce5a6482a9050ad33178c2f084c50e12057c2a050518c4e099441a88572d360cca30fc5e30bce016c09843a785fa0e9c8078f8506b6187c82896989ef318b47bc569b9f2604fc81a569985fa0e9c8078f8506b6187c19883f30bc2179c1268fc6ad2f0fd480f55db8d2e0b9a828c1330665400e313864b2bb609927ffc64b0ccd3e8609980fc8c3f094417e885910aa20dc425826704c60994001802d006e187c2fc86270c6218b47bc831705ce3ffc7d0900309961594ad24f799ef24142b4ac0592ce12b3e2f285e7159e0fba82ac1510259413e02f80269f5f0ffc7dd4d519aa2323c1eb8d5a9ef33de47d79055209e1594b29569380b20a3ab48c3ff1f615a2eb448d2aace3193c147563d8bc6179438286fe959f2b3c1f655a78bce569a829c6972d153e5e0ae82de9af31b0430e43a7874e3f7a6a3c0590c9a0a3a578c5e30bca21be353886e95d7179469c4ae981921c021d3c3a706263e121d3c3a71f0914f60fa820c875707b412543a7a01e3f1c1d383ab0a7a414a567c5bb0b725a4229ec26d1af259c42dd85b90bc2179cb1e853d01ee093456787cf03ea2bc43bc955b270e2ba41e883ca8a7b178c2dd85b90b1a17846a38aeb1f2e14f42a086830eea0ddcaad83cd15d13e5e2f185e7025a3e5ab1ec5e315da054c7c94d478b1605740b081531f2e142c2838d691a8e35da6bcc5e30bca35fc579816101ee054cb1e8d78ace3178c2f38c9715b6058407b8153192a58f62838f96a0a70eac1d38fc704da178c2c585e11af62bbc0ae816101ee054c6ba8f970a0a35b46c28d478d0611f21d5c3a71ff63f1c13685e10bce04cc8298d47075659c4b1e8d84ace307fc1ec821b025e22f409985e30bc2179c47996711afa58f63ea824c875707fc2f185e50bc2163c6c48d7f0a1e353cb1e88bd119204bc408821b042e05241d581b500de406c5c5837503d958f62f285e11b1235246c185ed0b422e2c6a9c74f2c7935262cc85ec9a8f09b42dd85b90bca351c6ad83cd0682353a6a3c26d0b7616e42f08d471aaa0f341a08d4a9a8f0c6413685bb0b72351c1e883cb1a55351e2f185bb0b7235242c1821d025e22f4b388d531a8e5a461a083ccace315cc28785ec9a93178c6a48d530a1e59c46ac87792b0a17c2b38c5b90b5a49f63a487a69a9316ec2dc85ad079a0d041ba83770f4e4ea46a683910b323522829c5e704da32221d3cfc704da0e9c0ae8ae71feb178c2f38c89021634c21d3cffb01760c647e382fd0bc61794b4883f3074e04ccb38832f0d1a17f4349869710b2414c3f1927d1fea21be32e8702874f3f1c7fd969107e602ec18c826d05fa0d6c2f085e715ce04ec7b48f790d260b9c427886f049207441d356918bc2179c126831904da09e42f085e702c203dcb48824a8057128401556918b16163c0f681a32b4a11e481e8f6f206a40c422884a11ad15a3e3f98858ad1b016c0944aeb8bc617845778aed0a0e2baab44c5e50bc2179cb44568b817659c6b38832ead1334e46448d3328563022b43c65d25795a160198262ad07178c2f39681819259fe0328130a02b40548129009057a3f6ab3ec369230d4056b3e901505823f62b3ec2b9058e3f8aad6c1e32b59038e01a84172522038ab3cc02d24494a26316967925121adab3dc0b72ce559e60199224acef4a5c218804305bd59d62389296ace71a5c1999671ab220b9ab36c0592cd959be19992bb01c959b6326966b86664aac14756698bee17f435b402b8056114496580810fef225c3fb5667816e0b9ab32c2432779598e21c850b09c959863908354abfb00f40a895fc9e333c6478a850b1e513c6628385111e31597e34d86d2acbb01740f1962eacb717443a393a4acb31bcc22284f8acaf173c244851d0d86109c26756558dbe1402b29c4730c72010c219563d83464eacb1e856caca3167c28585ecac9f05ec0638026ac9b167c2f6564b8a521c62b24c0650ed1591e0e583df047a08cab22c095034207a2b21d0bf22de0c448eb564185ea0bec0618324ac7f1a043ba563d8ec6070cb1dc77503da58e6021863908e610c2b1bc6a10c820c5436b560d8626011c081507b82ba058c2685079a0f645ec8b482b320f141ee83d82a7057e420283dd0950552466a839d07b057a0ac41649072a0f7583416182ab20f55836b069074ac6b46ec8c182ff23a958ce8c190cb06164752b18cb1101b638c2b17c03f015958b61c3962b82fa0d62183d62b2c3242f418390b8ac330c24b0c562ba19a461418291bcac530aac1325627801a00740d456258016005c0d456238442031c0935621898a1502b0fc641050149662cc9258ac3b2044464561ba302432418591d2ac330c448b55617808e09f2b0ac8210425584e9288210a9472084a5156118d4e0bd2b07c0a50a85583615b9160ac1755b49f65609a452578407d49dfa74a06b2495c9df12ea036449556078c8209fab02c0450359580e09296018246009aaffc0492bfb02fc07e55fb818603f2afcc04b009e15a23b4c2a10ed2) (ReplayFast.packedGroup 6 0x3d7c1e696831de60fba7c7d68d02ee3d646928f8f159d0b9634b82e4ad4b195c14d568587de0f2280dcf8520363f7a96ac2bd06163492822c71502d10cf619e902ca0370c2c80750178fe6213a802c5e10bce40941264fe78bca17847edc6850fb13d7631d96a49d273f1c7e4810707e605dc1ad858d0bca163c2f38f5d1fb609643208e9320365a2c38896a520825ab4b3d901706ea4014a05871b05460b3ca398fe707d64b54b4a501b8c825aa40bb85e10bce406a749c1071f923d7432083f32d5205dc2f085e71d26406e80d8041204a0a0280dc58d2cf63fbe1bd87749d27407c0838fc91eba190412c83f302ee0d6c2c685e50b1e179cb45871120825ab482296a51ede3a4c02a967b06ea502c80d82cf28e61c6c7f783eb2ce24b561d4884110c24b52b3dc5e10b1e179c1d54febad5a1dd27edcfc7203e041c7c280b507e65aa4099817706b6178c2f085e71fbe403c019830b05723494b42883b0ffe039424b824b013e05a4b5582df0d1214ea7aecf8507e63f6c7ae96a902ee59ec7f587170c7605a4b52c2d32d3d3fae7ae96a90b1a17942f0858f0bce5acc1bb837b072a0fac1258af11fd559ee7ae96a902ee17842c785e72d4a0e24b5796b10e32058cb3d96b38b1a1dd2b58c5e50bce2bc41f656af8e2e18ec16781692d3f01041404fdb87e617942f38fdb07e65aa40bb8f5d2d3e5aac0b185e50bce0fb4b4f83f31eba05dc57887191f6a5a9c1688d2495e316e42dd83cd15e25a9ab55c1691eb21c5c16f8d249fb73d7c7bac34107dd3da67ba8f691fb55a7e7ef83112079409604f824a9ed33da41619024ad3302043fa883aad2f183436b567b86f60eaa804c3012cf53f662f085e702ba09227b1c0f1004d3d668048f591fb20afc7b14f59858a0ae47ac5009a0123f6c15d8f68ad2311d4055568d82ae5aa2b45d63d0e163d72749c2c51edd336e0858f8c867b0cf42f285e719b63aa41ec8e92ad1317ec19f47dd8c561f7214fc05f053d569e34982e69de716342c78397072a3bcc56755798cba0a6a96cc19929252bae57585e50bce387cb4f8fe319660f5c6f74aeb8bca179c5758e0f07ae32d2575c5e50bce0f4c1ea8cc6903b4b645fd417782ee20748078aeb203d4e365fd8c4725b3556c61a4fe38b7616e49c64f759eea0b2c15f8fe29eeb3dd41608f589feb00fc0554feb8e32058c0f64fd78cae5aaa7dad0151fae3fac80482a7057e3ed27ebd01505463f647ed82ad058a3f5c30f8f589fd70a8c15282b905763fac30f8f689f6b0a8c80a8fe70c3e3d8a7d7c05f05393d5e02f829895d70ab47f7481d8546403c80f82c5058e3dbc81c861f80be0e9e32b829c82ef0e9c0bb881d1f5e3fd4573861f15d60ffc2f185e50dfe034c387816a95d70e9c0bb881d1f5e187c17e8ff515ce4b640698f5702ca30247e98aeb07a2178c2f085e7191234cc6989689021e504c3718d2b16f63eecb3583db01120a647da4f5782ee20747d78ff515ce0f442f085e7048232246998c0928262dea30fcfaf1a6a0e9c069881d02ee0ffc7d78ff515ce0fcc17e85e30bce3eec19b88590fc655e4098861f00ca05bc7ab8fb50e1e5a6c7e955799f760bf405980c906423edc38396731fa53fd62f185e702663fd409692d89f5f20740bb83a701a60bf41ad826d063655e47d792d987fe3e327d7d6912d0a20d442b83f325b23ebaabcd6830192187c16a481daaf209b47ef81772af20bf41d383f304da034c18d84011f1e0d6cb42883510ae207496c900e9f1f03247c755798b7616e4b4583c9068234a298dc05500fd49f62d6837506ee4ea27c7c5e30bce5a0c16a81572d19272e2f085e70266092240ec3311f1d05de0bb83a701a6272c18d8ef3103a3f268168f4fad2e403a779c5e50bce0ee41f6481d874e034c4e5831b064a34b40bb82fd06b617942f389f91de62074175969f07da3f22779c6a104be17842f396a90496027c16a82df0c6a195c30e834506924ba417d481d8bc6179c7d88fbb2d0a20d442b832f0266050493e968d2d311c762cf8ef286774c6cb4241778b7616e40bb96a507920cea19ec5e7067a175e1eb83d519b10cf62f28dfe8677179481695a71bfd05de80d858d0b1e0e4c2f385e507da0ea45678fc713960e9c17e835b0bae16342c7837d06fe0e540c296832d5204cc7ef8f4f1f2600ccb4280b5106620ec40e87ff067a0cec07280e10e3a05dc24b820f11fa207cabc9030ad5b17942f087a30fb15aa62f085e704995a962f285e707dd35460968f8c939735442dd85b913962b3c1e549cb9aa209b413b825905d65a94b538375068e0d047e396a91396009ab54c5e10b1e179c125824d011207b2b53c5bb0b7216342f2858f0bce0f241ca83eead4b16e4b528d5105da09b413c82590b1a5aa439496a72d570a7400d861cad5316341a0829b2d4f195c3ba56a59aa209b412c85bb0b720ddc1bd83cd05d616ec2c781830bc2179c7e3824b049a07b44e393dead471de49c34d5184da35447af902cad4306641254d518bca179c6a885e50bce5a8464883d91acd5a862f285e707a60f5464f569f8bca179c7008cb707b2387ab4ec3ed072550a63be9428ad37015cb3856998bc2179c099824d1ead49f62f085e7026604dc1268f8ca0ab1134218860505f5414602f90018cba0a727bcc25104ce098c13280370c4e)))) (q (q (ReplayFast.packedGroup 6 0x179c3c385d30b913ede102822c9f2b08dc0df81ef270a4f7a7c9c5992a793e1e2a5840b0ebe165a7c0d1f9243e0dac8c24f79a3f20d8490f4f73853a0e527b8c09f0d153da629a84d09ea31cdc9ae4dcd8b964e926e5c52f184d37263c985c89b7f1bec2804dbda0e641e26b5c1ff1aa30f643d68cdb8b060862653c07728ad30be1de85c89857590418e4af78ed62bda614c3d92a312a5628e81ae951f140c61181af151b2a342838511151d2a3654a850b151906be204840d035d309e204840b014211e2612c40d08165592611c409081655c25cad6131a912e4e0fd833a95f3152c205876315ef070c2cb4af5a8ce49449f64aeb831e062c4c44add83960e5a568c38f05220a4c97092650791272e136837e8923046c24884fa91e7148c9cd486d8b9615a21d7c56508650eb61d785a907590e8e33a9506867716749c9428d82ee179c7b48ca110da0cec099828d02ee3da447981f507462b744e585f1117a04bc6b590111f0e04dc10d49cb90da0cec09981771ed2178c2f085e715a237221d1c33d10da10041d181771f6a3da44e58d2495a335ac096810b1f2923ce19e886d08020e8c0bb8fb51ed234944798c271397029434482de91e70cec2f18f6902ee21b4614810b0bc230ac28785e5185e593445e812f115253742c18c2311e63f8c612486d86760a3419e83ff0266178c2f38f811f7604dc6a843a393960cee1468f691f6a0e8c6b583ab06b640447f0833b1f0d0e8e436828d1ed23ed41d5835b1f023ec419d8fba851b05dc7da8f691a4a17942f0858f0bce0e8c1e88b95051a2e4c57581ef1ea22bd457f8ad115f12bd61e885e30bca179c57a8af71b9a329c6e58d7b18512bf60fa938695ef179c66d8ca095eb178c2f085e71956336c6e44add8bc6178456e8af51b9214346df4af58a1e145c6de4add8bc6178457c8af70a162bd2568cad115ba2bf46bdc1f52d451f462f8938b04350a362dc8177067a2e543e893d707463ed47b48d250b6e163c2d683ff15d607ac0f78f71008a0294080828d099e546c3d3428d972a05dc7da8f691a4a0cf41d183ff0fa23dc47e78b9502ee3ed47b48d2515d6163c0f5804501f6030c0f78f5100de0eac1ad8fb11f763e34146813f1af53dc62f185e10b1e2bacb0781ee9bab16a49e04b959ed20cf40bb85e70faa32b40bb8f6907460f4419e87d5172a178461694131ba935ee7dd8f8d1f6e414c7e94b93874621b61ff833c87473ed47b4833d08020e8c0228fc91ad60eac0bb835b0bc2179c8088f711fc200b4131883b106a1fd442b886d2a6e09247ca81d102764c6a436c133066d0e8e19e840102ee3ed47b48d25070e0e8c0ae877305bd0e8e5c9833d08023ed47b483ab06b617842c785e7049207440f6806f1ad640847f083a310da3de25c9c33d0f9e0cf420081771f6a3da469283ab0bc616ec2dc85e70b5a35ec0228f93098a3f2416f82d52c7a1c4412d84cb0c6a1b5430a86170d421dcc1e5837f274a05f4b158b93052209046b5812d004e40447ca904d208e3ff40598f729f93079c7ec4f938db204043888f969af70e1c3a783870c7a0cf42008f691f6a0eac0bb858f172609040f687d51af600f47a886d501f61a8434d80b31ad640447ca904d208e3ff47b9c13f2ce53da66d0901b01865654b584da1a01e5ae47fd4d7dad4a3da221ac0490c7e10d219ed00f067a3f7c0bb83ab1b2a0cf480d82ff2d625b047fd433d9afa3f1c19e90052cf50cf61ba8da106793a4e25e9296867b16ec2dc858d0b1e0f347af833c9b430dec6be81771b4223847494da18b1a16e41ba837b0e5235f413a82590b7617942f383c91d261a846d080210c3a5a9c14983ee9d2716e42d687a71fce5aca6d0c17703bd0cf61c9833c9afb05dc6d08d7d05013686322863b2d6535f602580412cf63f1a6bdc5e30bc258826b8ca17143218726b5c1770bca179c6508da11b220f647f18d9295e30dd41e44aeb8b1e543a567c2f305ea0034b5743ab9f8e0fccb548acf20820eac74981770bc6162c0ae816102a640d47c984dd15e22bac23e8d6b0e2235f26b5c1771d260eac0ae81610b1640d40a98f93159e410426e8af115d611f4b4196b11a492bae2f185e11af634946b58aeb0a224a2c6b884cb2d612bc67ac968320292bae2f185b70bc216b46bd8d6b0a223dcc6b88d7d099e1c4481c4acf87562bac74983f302ee2bc4b458feb202a5acc69283772d610eae56783ab0c2e2bac0bb85bb0b723f2417b83cc9f933f2457583f30bca179c7ba4acf9f923a4c1f980c3159d0eaeb508fc915d65b1474983f30bc2163c2f396b502ba054cb638027008a0eaab63c58b0bca163c2f3806d05220fbab50caeb07e616ec2f0858f0bce0d1cb508182ad8b16ec2dc96c384be09741e656c181865652b5fc6ad0c3959ae02c966a9117094c44556bd80be029a7b9c457089e3dcab5dd5d90cc92bae1f985e50bce0fb457556b985fe3f7ab5bc01102055ad61f996a8ad6340f4807830d1fbd3fae2c687071fd5405680a804705021914b59561f808e587ab57c60505012bae1f98aeb20595aae06182f2ad1b4e543ba56838c763e3e02382809e9f05741264ef387ae2fc2749ce931f263f1c7a783f31f9216ec2dc85e50bce406cb468ef32cf53d3e7e38f4f1d260fcc7c9968d2cf640b42dd85b90bca179c7c78ef386ea) (q (ReplayFast.packedGroup 6 0x2440f657dd891213f2bedc6d10f4d5f663be85ef2faf493c3cd57d58912147426a57d38a5a10cabe8c32b065a3492be7c06f03d955ae244956aacaf15242f184890a3a5964b2b53e98bc64fa2be6c4290ad117ae28b80790bd55f2e44788d8ae3f122428c9530acaf595cb8f53d18c3a49949e857c9888a23c20c1c34b03055cf6285973d2ca15f1ea9d853caf8b11142cb57c3831a156abe0c18d2a515efe20493a4af7b004401181a6af770634a52574381465d0abdcc4892ba54b0e31f92c2af6f00b43168268af3f5e7c1fb57b582fa5ece02581acaf630f5c72743af809a0ebabd7c33907295eb641583f8a5570ccc9558288af57232c42454918ad252449d457a98872593445e88a929fd5e9ea6886cb0f4d5e961f79152aaa30664aa8442583421092a07d40f27515e8e12f825b07315e860b2816f020e140c272579f91022084a02498987ae2622bcec82b07ed5e6e1e983d71da55e66395930aaf2f09dc18d5795855e5a6abc9c3f522855e460979362af1f313c0c78c7caf1b097c12e83c4ae8714bcba1489d913a230abc5c185273d5e2645f9787904254a2bc2c6c90649518e3b583e32a6a0e64a3183ceaf0710e4282845aaf0318fc31e93a4aeff01140d4577d8b221a1cb7d577b8d6a5da49f3879aa8a3147ca2857798e5615b2a7bc48329ed5ddeab6958eaeeb183436a57738c321b52bb8c52f083a1342988c06726215dbe02d8026aedb14d40b7576b87f2508410857159da25c5476b5551840e5542a8ad51509a123de04f81ef05be0b540e08dd88c03180447b576981be0842bb3c33907615d961e9958aaec70224ab2816aaec307fc43c575f8a6a134a3f3c1750fcd5d763048026a89314d40b5417382e605d4a24575b8912147c26a426b8c4e09aabacc5cd0a6217d26dbc6b51b6d1f9e3f38864aeaf07fc614575586560fe2ba9c0d904215d46051816eae9f0194093574dabc203f2212c425261a5784afc8050905f20bc10c54758a0a51d2a24d44926c55d2e20e92ef011a11e2ba4c7e32ce15d1e20e847eae8b12bc2e4574381ee05ba477c77d11de1e62ba0c3d31bb95cfe28d85f48a6f14dc36e573da9de2302963c33f258e0b9ab9dc49f0f3516961e98e0c81bb1ad406e85a52b755ce69f38210ae6f30c4b9ac18d172d5cce1eb8deaa91b141ca46571989065c62b98c76d28b936161968d84ae5f0c4c07f572d865a34cab95c76b07c654d2b94c63f08595c9e0e19725814a07b2b91c3d717555c8635584948a131424926571fa4ca1722b8ec34113955c6e17083b2ae33142427252ef88164bbab8bc6af0f395c562088ee0ae275acc19257118d0e1c62b87c18f1ea15c363bc877d1d955c2e3958380ae130f5c75f57079116015c41f570587ae392ab7ed6fd004d3dd61e68f7507955c0e3f28846ae03112433056ff8a4a490ab7ed2630522022c08f806d888e01b2b7dc0a308f95be60b784f102c95bde023967aadeb45dc8f18363222921ee43d938eade7197416e56cb8c065b2a6e4c61b0c2e10346e44dbf8c22102c30b840d1b7d5bc6280870f09f55bbe05f96eaaddb0c4c1e656eb80b6049aa82c04f2a095ba6217842d252e010c31c82deadcf012c14143b784aa095c1db56e584da0e1ab16d62d06fd5b8e05f8126adc318143038792adbf05f41ab429985320a6cb6ec06924b95b6e14e806907255b6606782faadaf096412e831aadab07fc3be83b6a8fb11bca3e56d382fa0f22b68c63f0d3e1b4ab67c64105055b3635086d2ad97183436956c98d420beab63c71f0f255b1624d85aaad730e3c1cb81c706ad579616b95e505bd5ad63be87791dd55ace30386150da55abe221847cad53141c2f655178c820a1207fc0c301fd046e08d9516ad4f0bac1e556a18d5e0c82b45d2b508fd59f614982dcacf7191414156738a5213f2b36c4470a01599e2f1843f24dd58f6927938eac5709dc19256298d761872b10c7792b45569631f95a4ac1f017c05555bdacbe56f4369560d8bca1e3493c83caabcb017c15055b19baa1eb2ad6c1db276f4edc9b753f3a61a07a24c4c3d31d3d175e2eb898919e923be9f983f89147228c47755ab86ae0e62acac26d05a955c6205854b0b2d559607680f3004d55461a3951b837a060aa8cc7112b420b7aa83c25f04b60e52a7cd1d123b61554888536187ae0f54665498987a64d824c2c05b007a02aa4bec547113d25e64c28989004d021e4be8979004d02160428001010d53760e1950ea7c70e1c1be872106b14f164d389ab004d26f64de89bf004d4e6e29294c08a4314842fa4c5b87aa316a9c9c5270be94e2e2e2822ca6c30f546744fd784b63f5a801c2bd20054a261889288a6bb0ac4b3653518e6e4d6a98dc3012ccd4a663139628a0f30db4b3e507387c65542829c2ff2b61121e20384868fd3101c3f4504d83ea4d427c3c5e51f0d0ebe32183aea08f0174ad6504181865832810c0c905e540560e594f884cf0f8494c425184a2099a466c03511993fae0df8feaa0230decad5500586720ed417083209f27064c7c94d6b8ef20f5c9c34879876221e443a933f122e35aa7fec4ff09fa111caf24ad1868209d41398ad09fd708e49e24fe18a1610e42714fdf825e177c3be936303fe15ec2d544f58b92032c27a4fd98ed64f8a7e9c5930d0e1c3c23e4fc9a88216a49b04fbb840a) (ReplayFast.packedGroup 6 0x70c1cb81ef03d6017c7fa58db837e08b2c6cc0cb0255635e858813520d1635694880e895ef179457b512983824b6a182c30522515dd63019774860b44ec18290b0b1a711ac030844ab1a30f5c0fa877926da633e2c1933a9b3756cc6cd537987c24de2ad9c7d31b3945ae3b18596a0a745acad99053234945ae8b79185060645aab23c1212c8d6336101822ca897003c1ac5165857e0acc8b251e3a89644521b2c36506c20dac8ba4365a2ee0d948f1544ba89647eac65c17d244e0f6c1ab5791804e4b84b53568b8a721a0cb458dbcaa4707d4a2094170aea5e4440f53d9846e4f623a2c61d24ca1d141a4952290d70e944359896b19306fc11d8fb6b18f1d8c1c958c58b420e42c61c1c307255cfe2e6973eb183061499e58bfa68a518401f81acb17b180c32b98bb8eaa1dd2c36d86d046554e60d681ec92071df41e3487992060fe2433c5732a7118061ce86010e791fae9c7818506721cac1c141738efa0f4c0ff904d265a21e46a8817306ce625c38d890710ce4f4c3f586290e7962e6a5b861cb16b146cbee5845847662d4c2253778ec64ddac5bc06b053962d6c36822e90f71df443d54cf90fe240c415937b0ae6533a9bfc39d0b424dfc1fb58b38b1207b2c58c6c30c395cf62cf84392e7962be07880f9004d62b628385ed2a4a22f2bc9d15325bf5e4c8a648d3a5be234ac55c7b90dfd62a632b92bcad7f152c2a685bd0b7e5afac53d0fd22be0db48a648938c5e224ac52c63908653e663498f98b14712842288416b14311bc21646d785fa1b5a449c55525da224c39f589f83865cc2c4ec6c909a52c2e09f84dd1615526ea4d83ee9deb3bd42868f00b1370c547ae51efa25e450c1529136a30f47bc881918706ce45d28f7d1ef22260d9489151ef86de0d8c8f75899827242c2c4bc71b067d18c6318836f006e09a2c4ac62704d1624e424885331230a3c00282e6b11f072cc2585c7046962361eb8900a7b7168c9ed588ba5de009c0488478b113016caee5887840208b29c9c60f06ad4d4e9a9959c8a4f149c9c954bf838208dc08e822c884b02842e7841d264e14bc212847903364bbc07794beb10b05d40ca58838c8653d2c40c379244d61fe588832d1c3561f600b801d025561ee0bd820aaf135e242f854adaf8e15d40fa94ad0a7961e629e961d904222fc2f84d7d9afa0a623e8c1f50fa1052eb0e814ab0ef34cc1938d9ab0eb189422a80850fee105ac39d6cf064209f2c38d251273d61be48793a31a9161b60f781eb00b600fcb27575d84b25d74141586b808261a631d8282b0cf153c2a481aca7e706849f958658e420d4aa51c0db2946563ac31c37b2dcd6186312888b082e223c42058438c6620d4447984304d1617eadc804b2d9e0a0c190860530bb032417d56498a1e17c285cc00d02550c4618890b88ed31da4b2481c904692b461ed8ad0b0b70ab414558598d520be27e7d1ef230e0d748fd4fcd9f9a3f3c2e45397917a21cc9cb83b092271de41eb81f5105e0fe42c18912af3320849b29798b0af207c4839799a73e4e3c0c29798ac7b58f4916585589f213f42238126ac8715a43aa517b80be0b34056516da2da45ec158916286230c44b21830b21990c46188830d217d42e68c290b92c85550e92e9542b0a71aa417a585183162402c27c5150be154962ed9524b09b05ec0d3584b8ed61eeac24d36f1192222445f8821117a4dec43985a10efe0f540fd87af0766562c1fc8211074240229c9c121272608fc2d885b509f6611e2c9822cb08b06fc11d8232b087063c20c58418c2a0d5ac1fc455082d60f61dc8700a7f74fec1008f94b07715cc9ab58398d424c0ac1bc24129b95b6e1c7860f0ece5b6ac1ac1cd072560ce0c68900b06307fc1e9821aa54f0f5c9534a3f947e60760e187632a0d4a9e9bd812f303926263a592a68baf26242eb5393847e4e4ac17c5990ab55f8610397e0aefb16642ab56d98a725df2a85c7672a155b4625a96d0ab3b166cace498582a22612975c6ab2db14ba61c483b925d24bac17d4ad184b22b42b04c5492c11579e0e295e6a6eb5e349ba5477a4764e9a653c39f194d30a60ff850f28ee30a2c16c48b0d5960aeb1e85eeb0531d1c9d3582786ee609639087549aa307fc9bd812f0efe3542c11c0c92e9d608633c8774b03f594c02184330c861dd29d9c3d72765607610d821d0b5215f2c0dc39b07f9522e28785f1291622f2c0cc775302f1c5c38884d29e2f167c2cc8f16b02b19ccc09c44108ed49660c79258b0230e7475349158a1e042c2cf88ed087222f4a3b88a91229603e2878f3a9227244c43f47b1825e4dec3d787b10b52336ac06c6450ea9602e19096cf063542e618790b8b01318f43aa580786960e4ac02c78f0f220e8c93287610ee9600e206840909ad4f4e3bc879aa1c74f4c0ee50a9a152050487158018e564ccabffc54f0a9a0d5239dc6010e755ff6395936aaff71de43d7546d80de51b2b36c4892cd95fe61d182deafef4e8c9b757f58d0611faad6c5a12b595fce9ca963ea91722a4097810b043a086c2c0948a9c435c9c710537fa6fe17b2bf7c10d0dc651fa27fc59109fd19ee33d97eeae5f011cb9757f190ba0ccabf7c66f0c395fb624680d0afd71b2426a848b2db20c82ab4c54b2ad15fa62228782afcf079c16e57e58a1e3bc2bf1c1c32d395f861a5951aafbf))) (q (ReplayFast.packedGroup 6 0x5de448449b183a221b4cd08a4e8a6325cc3be970f0a8e186c1d486170f2a1e4c2ed81fb2862063440f882110524dec2d588bf1222120c9b7879b0d5e26c4caf8531333e66c2298c77d32be1024206999f1496173426785312771657e3ab876314c60f543d653b9b33e37ea4d8c9a3136226e41d585cd32bd4e669dc939912ce1ef44df9811117e4dbc3e289b8b0231024410936528624e7c9c799b3136d4e6620483d3336e1f149cc981128262a76556965b153960462048013004a008400d89792cb6264a9ccd399025e22f4c9b9810b36f1f14cdac1ff07a64f049cc882d26ca2084204898d28624e7c9c78a9d33670614bbc53b98f8a4ee42ce89732862208445f85ef14156046916898ca773281c3af85e507e61024b2d9571333e06c43e299b30ada66bc395874f30224e3c9dc890f03164e8c9b78a30b02328ccc089589155966ce3e2875f333e0614cd8c013004a008400d8a572ade021a9dcca57144a16841ce93b90bdd66be00980250042006c043486d8812004c012886d1b9a66b63a781a6a73b4e740ed59a58ec66692cd3c787334d5c3e2ce970eb3571d8cab859a98e9e15b2cbbc74f32ed669e2f382052ad166962f09570b3470f7c0e598c6b0d70b4cc3559a18ec6667e2f381cb2ae166760c29344b337166ca2059998b7e16e42cb534f8b5a16bc32a48a58b3e4d3a375c50b1d010526108814903e62292374c6e90bfa1baaccbc161020158a63629628b0cb4dbc0c5952ab04f1914c1352358e42619494696b9004a48d2b75c2272dd56656349931ab0df12fc07e5563b0de558ab85c1852e15664e1ef88a18faa37ea21dc4390876228282cc13720b142e60d6800b217134becc98b7b00f234bacc9c07700f62e7acc8c1a303d5663e45f88212b1d66362f78573293d662e3eb8e46b313062c87d598786422e32a05d41b281523563e78dfc84a7094c32788d4b30b1f5ccc1c7d51c8d543e4fd850b1401376616a8dd905bd50062e993e8a7b706fca8743fb87f650049ed598188fa11fc21092eeb2ff0a9c8e4597d9aa2207c9cf473baf8664c4317873aa6731dfc99c597b8b8a133a8bcd179309d65e606d984f24a2084acbbc1a30ad9606e196981ab2eb0d2cc6353738f624dcacb9c1a3324165c62f7857526c54ce699c87aeb2df0e740c781daa797168c9e5596dabf256a2c40c25b04b20b5a096c227025953362c8875d2999550e9609542a65f07d4a94932f043146662a795c6a2f34944a11517185a2187a89cc7213101449689c82c12249459e8b391c723320a948bc5167b2da45c41569166b2db0a9c15c918eb2d70d5c1c95223817e488ac1fc02f307d65a604f824cb2cf466c15e918a89e300340b7816509e204c2cb2d16520fd658e29784d4b2c3013421756578b9e595acafc021004a082cab455318a4654c2caec8212861656e31a87050da9656602a84550102572c3345957897e51f2caac4fb0e054bfe02492feb2a7236c33459518c7253d2421c64d056a210aca7d2b711151cfe3ca873eb29b44f41819142a5db00e49765843802a03ea85bc64d1087016442148dfa16e42ca041c8d911be610c3fa8082b29719344215127a28e42beca59142a15b449c85782ff2159449e1858301224d652e859830122796526be58668a28f0bf4080513f889a02a289dc8db109d42c617e90b7020242c285bd0b7061e0c2489d50b7a27e0c048a350b1a16242dc18190aeb28f0e74ac4594583ea5eb2ca1c7ff01c96506945856ca9971a0c21f88f32cce532c21193b4ac2708fc9b847b187ae1ec291cc1fb01b2584c2f8457b8af615e491c593f922e20b43bf857d26c54e5e0fd9396b27b0f54ac5593ba02a171ca715939849e09340df94c6b26f06341e98900b26b1a1495e5933a942165a417c1ff105d052e06c832b029564c60c69424b25f0f5ca09592d836a07d41eb9238b25708f42005929aed216a4add5927830a6482a64c3c12991525e45985a9292d64960c5839d324a084c4118821103622040eb814707f964960a2814332470ff4a0081d68fb7035c06a87db111a106ac90c74f2755647e00a80fc841b0634106591d8d1211f2c8dc75f260d142606d8508aafb17742a381fb28621dfcabe5919a7e24ea2c8bc5d10b9164560fa8d6aa7cf4f9c999533187ae07d448998d1209a642c09b836d2662086ac89c12f2a89644640f882126f622fc3d685730bdd643e10281bf046e08bac86c1bf046e3edac85c1f507ae084440f812f26f655142c1949eb2135ce49995907813607b2c82c74f27e9640e32a868a8297052c2f8414daf9e0532c80c107026e08d41e883f8b1ff15543cc58fd813e07b2c7dc14107f93d462cd8f50b1f30f4c9e058f787d2454ac7ac1ff27815d2e0de81ea884b63d42e285b50a5e4c9cbb8842502f66134077974b27e163d62e285b50a5e108407a84d0a9d7174c36894eaabff12fcaff58f389e21bfac22c1bf3089618e3229862b123097c12d838eb07f1894c1f50f3840a1e341f283caa1e3193c34b98909087210c1475065a1e6419422a90f0b1e318d436958ef8b9e1074267486b86c221aa7edcfdb0ee963b605281eeb1d706f40cc81eab1d33e1c54558e787424d4e0c6807d26a550b6a1685eeb1cb0f6c2005381a7024dbac71c13503b1638600c801f02550f3e12f825d079d637e2a68356b1bb) (q (ReplayFast.packedGroup 6 0x24449c74753a74a1d4c0d347bf8a6a03dcc4e41af8a96102c57b417387ce623a084c17313f21f1c08489390f7e06bc3e78962835f28040d787bf12a22a0c4a6850f0b4217b445e8d51021224e40c387cf3342297a0c3c7cf137d04264ad8a0112a2253428781af0f7e2a0c3bf81330812100c010801b2ab624ac0948249123e25144b38a9128ce22fc410936504224e7c9c7879b21b245540c681870c5204243ed492b929a28040d787bf12a22a0c49c850f0efe24ac49f81fb2472254c4a388bd117e253c439882126ca0f7c0e582110f36631c06986af200924ae4a68a0112a224ac28783a90026186c01280210036519c45f882126ca66841ac8087273e5c2c9c74939940225444a68173035e1efc541955b1271256e0b989f9129a28043df89510a1e1f544b085a1294626424a6c7bf035e28044a88a83129a06bc4aad9a114ad25360d7817314fe2a9c4dc492b940205cc0d787bf12a22a0c4958013004a069c4a6850f12aa24fca15894f334225124aac0250752186c1ab94672ab622fc9b28955144e268ccd18a2492ab1024ab1938f2ef225e24a6c95b146226340fd93cd14ae207c0979757334226e2495c173035e24ac53f87cf155924ae50081af0f7e2544541850f125628cc4b18af5132524ae50089510a1e1efc204965b125625344aa893f03f6064c5a1492b9402254428781731256289c57a89809257143c204965b12f2519c45f866b1042168401283a90c360d5c099896b12ea07ec10697c3031a4fac069892b0e5653ac514496b8a1e16846148013004a008400d8af515d649644b3896b0362021ccc998c692d71caca3388c1103616842048ca72796438c4b5946d130525e600980250042006c4bc8af514552a0e4b28ab10a1e2adc4ca49518f7e06bc5008ab312a2259449e8ab1132a2a0c55bd46715ea22fc51a8821273e2a2e2048185031a66a45524a838a162a4c2988ab694f7142c4c18531132125463e38ab302e62a2c3df817312a206bc53f898126de22fc410936514f61ef45414a7b88124e7c9c78185031a1cac2b68a7a956705cc54e8ab31271309e45e96a896874cf46a44ab3956606bc50583d931e92a9e3ea955b154d2ace3df894a953f0504804436586ca3f3a3dfc173035e1efc54ec7d514252a5e1b49148937b102400980250042006c4db965b13792a460ff81fb12cd1efe53f87bf135a556c52181c331d1292ebc59344927326b43dfd9a1148515ee11f93bc835f05cc3eb89f882e705cc0d787cd0fa62aca0b9c1af02e62a440d78a9d0f7e28042f08af907520094010820b0f8a1df43ca85e103fe0ea42ed854b1b92298c2e6857b0906292a39ec77d2b1e4e7c3cd8031016e03943fc95a6835f2a743df873d140206bc49c8ab10f862a9a49cc77f090607fc2ed857a835f1cf454b873d154e2a743df873d131a05cc4ad83d307e60ea45008021003606bc12681291272042c86d8f8d15f21f0c1f541af881210342a5840b0a6a06bc5568a5715ee2be455885ad09a2034cc854a9d8e7a05cc2f38a9d15f2295c2f38af90fa637ea54ec95b15231f4c4b0482f846e4f6a3dfc73d13721f4c4dd473d94022a745a1873d0f7e26fc3e589ba8f7f280454e8b430e7a1024aad882f1f0e06c49b1812f117a48b4548965b0f7e2a7a417c3f30752186c0128a6315f21d8c1d583572fc51cf63be882f184e0f4c0ff938710561cf41fb85750bde298c45e88bf15f221cc9b283ab07624e3c1b08a34984f20bc3be840900260094010801b13820f54484872b278a2be42d683ab274a268c9a889b6905f3e1c0d8873d0f8626ea39ec77d07a607fc99d9363105e20b4097887526ca22f41d883b30f364e3c91685f10e360d8434983030c52141c39e92cf0d6d254eb2889530be12d0e0b9894a953b05cc54e8a8f1295254e4a985031846258254ec17314022a744a5877d0bce06fcab88b43184e22f25a1c5e7037e55c43be922d1686207c613d37b32bd2d0e2f38af9335e59442f381bf2ae21d5c204939f0be259240c2850316860f549ab872b0ada293a5a1c93d184e2a4a54ec5e702e62a744b18af914bd2a465009651152217c4281850f1362309c5a14a9d82e6252c2f381bf2ae21d5c57c84092cb6298c527877f07aa56149164a8f837e3e1a4d8ca010a16140c5478c23152105ce9cc8173140115ee1ea993f0af6227a298c5391845121621c850b114a077422d8625074252ea0b9c1d1090a0f4c2989937282605cc54e886d15421f2c54f4173b26e0744cda817310da2a92298c485132214c43e999b48a631f2c4c9448592e64ee429881fb090a2af43bf89b1153a1684c9e936f073a22fc410939f0422061c9634abd88122a94b2d8abca58f232444488bd26f621cc0fd83d507620ecc3d787ad07f202dc34b875906024b1a54ec409153912162019431104222fc9b798110efe1212c08cab114c6072ccd244858bb650c440f854703f616ac24288211102208c459937b10e616741ea87af076e1eb41fb86e30eb21cea9dcc5310812100c00980250042006c48f8967138226f40fd877f07aa596c4db859d067650c4abe881f10462084242887326f622cc44083b10f5e0fdc38d86e30e770e7439d453183a214c49dc8967302226dc45f886d26de26e29dcc5e713624ee4cd8c1cb33554ee620499b1149e295c531818507aa) (ReplayFast.packedGroup 6 0x144449489ff12e626ec6b849bf942626fc50e810914162a744fc80130816103427d81070bc6308c4fd964d117a4a9c4ce99b113d525ce009840d081613ec090899d142626fc50e84f90dbe041c0848a0b0ef2308c4fd859f12e617bca5788bd0b0657da20cc455083129960f3991f2989291e1eb94ce912700e44494a35805e6182519c02f30e928c628a94a28bd7168c2f546f980761be2242c599090928ae06496ea94531674c984a278c56628a20dc633083528961818f9894330c549694a078d36656a500c1552bfd27c60a896ee93c71674be149d98c5e4bb24e8c04122f5273e6df8012938f0c64b0f49c1819e5c824c4c5cf131126fe612801293772a5400949b9a57a183498149b78dc25fba4d8c7d524a526be2e997a6852f624414b48f7a9ba23da4d6c78d28c52656104960c932703dcbc241db8b42076a4c8c0a32bdd26362e79770883700ec20d498383ea5d4a0ffc1ff2f5926060df9645287125fe01e953692f32ed40c68c4e92eb1e3ca85496b807a030c0af80fa8df318cc37c825092cf0fa4cc983f092cb173cbe6495392a6259491e82c7058a42024b2c95320fa462c164919a92a7254c4b282af056242524b2c953210e0adc8e44953855a0ad4159908e92a3254c4a8916d055a0ad48b9495392a6659c15c82c12321254e8b19161058e45a24a8c2a5055665fa4a7c25d001a0084064926086c70d8c54b494d858e199249fc44d0895248e07b86c90a6a1efc38c965302d1248605a810f277514c611c950089c34e941bd856889bf459c16a83111a4912160c694a888071744cd34129b2725752086c1f50435004e00981098fa6284a009ca0b002666844f540138026284a043c0a103d9004e009899c80eb1de4add40139402021c0848531151a24fc3ea89eb0f8614c420180130b4206d44fc810d0546287437186e107ae37542f697f7276e22f445f88c112364a9c9d9887d113656c408784e109be07f43ac89fb124627fc242812900ea116420997ee821b06d40868a9313b201f41d09456821b06d42d084030dc61b841eb8dd50bda5fdc9db88bd117e230448d92a7276621f444d95b1021e043427084df03fa1d644a689d1139e2484094848500ea51fc2098458929b0e840ee807d13f5252e16382c120e9004e00989f8928b01bc331941e8027252c3e18a1d0ec6004c34287750f961cac50c904d12e5004e57c83ab0026182414189c7075625141cd89e2928b3f0481181631eb124fe49f97a913fd24fe29889fa924b167ca3a88a9184d042650089290212284c49289398f862872492c99d29160f5c48ac7d513f1061e2f487d88213284c3e58087021224fa094d4bb0c4a1884254410994020424494812912a227aa094ca652c9222fc410887d26ca25fc20480db0a12508c10985a9030a1e6439585550ada299a043c187125224540c381290bd2021c54e824c8253280404389250036061c01081291f1a2be44f5492582162672043c939030e2804010801b037e021c0958fb6810f10342a58fbb14322a3c50e8feb0a1e17a42f888bf26ca22f49bd85e7037e55c43ab99a1092e1de43d683d13272041c0438409149e173cc0093a4810f1de428785f1117a4dec3d586e30dc222fc9b2840300260094010801b010e249452193d32666052c31486b70e5a4b1248ac94b128a061c00d8939122a00844a68963030e004c01281a9003602a42f480211bf6291c0438a4f00f2063483387d5049d251648a894f334237ea48ac1871402258c48a894f1376168428785ed117a04bc0da954b03ea264248ac5a10a1e17b445e812f002600940d485e90492006c0548945036a552c48a81f5130525164d78967136e01e44a2494f8a5a308a4a2c18d20cd061e0c38939821227c20c3c97313d624e40c38af90b5a070c204840d268a41ec0f6418793d6061c49c8af90b5a372c204840d030a251426880d32a1e61e24a2c1850a065e2249cca01030e25cc4a988bf1042258c0fa8a0727ee252a0c3c93913d62804009802512ce061c4a78965128a258c4db81a9031a26ec2988535135e142c87f49658812103457c85ad09a214d44dd494f830e24e44f58a0101a6259c4a7894512c6254c4db88bf031a58524a7c40d1b962be4a3089af0b5a16e42dd815f0a163f320c3c94f127227044f585e91402061c12589651b962be40b089af0a1640d20c3c93912ce27ac0098025030e09044a289630b4226dc0d48fc9031a52a44d1872b27a925962f484090026103401289ad0496372c57c81c3135e16b41d5850b2c9a41ec26b88bf03da1abc9b281ad27a6596c4df49638812004c01285cf274a66b44b0c5cf0ad1253e3e18a12927324e49b889ea9273185c3088939129e1d7c37e93ae929f24e411e85e9081a152c7dd87d892731f0c29a8409046e10342a58fbb1402253cbaf89390d5e25ac4a988bf10424d944b193d30f3625944b0940492c7004c01281a912c626c4550818d223d254e9b7895292d7264c53d89950be21de4beb494f846e004c01280210036034c0a993ef129e021c9b788bf1042084c0c2818d03162894c908a4e92c3062c5458a3492b751c445f49518042006c4a6c12b27dd251e0c2872b0fb524fe30b861b0c2218246b84939881210342e78f688ea717442048013004a1d4c2b4492b846e06fc9f0491faada50c23edd39f1052))))) (q (q (q (ReplayFast.packedGroup 6 0x3fb2431d63f0c39136609b935c84d7001c7fc86a704ba0df41c39611068213641358aad0bfb0c2c7ee426b8a9a152caaf40078bfa097c00388630cba40741358387119e0c041ad8fdd129a40ea135c00710c6197413585fd04be0b84069854d0a960ddc5c28b9090c7034c13585fd04be001c170858715f60ddc5c8886306412e467d3858706021dd42a485890e1a3d7461681ed285d2bee069830105c20e1c18d8773155b0b5c4a88d24929b1cfc97e99948ffb1a6c31e87a30da9188e01980311f3917fe2a485850bfd09ae1358fa68bff4b0cb94804308f909ae0038301016e0b8406985bd0b5e00c4135832109aa40cc81d81450d2612940728dc510021c2c47590370c421ada135d0330bfa097c0038a9d01a60c041708549028a09ac81b85ff06363f7496a8707285e2bec04f98b28bff097c54e90370d3615342a586411b86187480e86230c920b1c33288bb2fe109ae0a2825f153a1a6c0188301016e0d6c2a6854b01c21ff441b88db206e09ac7ee86411b86187480e86230c9225322fec5ff2031001e2ff90190bfa36fc1bb8301016e0b842a48fed207e410c80e82ad172225cc81b8f6d000e594c81745fd9fba36fc1ad8301006617f4419873f155a098a2fec301016e4adc42595db20523fdc15c931b0bfa0a2a6dfc5ff20320d6c6df8dc3060202dc81f901d1fba576c97e873e9b870ddc8214dbf84b60b842a6854b0a9236fc6e190370cae0b3c31d80072d7e187481795050d824a2a6e1c72b070d36fe395858729292e46311903f203a576c89d8b909ae3192c311894c9723192c4a64b8584f2554c1904aad854a3fa22ffc5ff04c20ce41be48cf8a9a152caaa45ff8bfe3f723fcc6af0d361fe22ffd01d06720c0417080d30a9a152c2c48259119e17fc1c0903f0c8a197430e8aa10d3607b4541998695430b347d74a9f844e092a2ffd01d0672161c2c48395119e3fb42ff830105c2034c1908d908bff09641ad854d0a96190481f869b0c3a1924c2d884110c24a6c98d85ff067e05d47d348cfa03a0c0405b95db109e1f8c4678fed14ff0ab447cc64f0515233e05b83012bb6214436f833911f229fc13c8277153e195c05b83012bb6212c42a82e101a60e0481b8321058e094c4678fc520120fcc3d4814520661e8c2f987150fb12a7e12c80b705c209542a6854b0a921874b5f86c125863e9c817803102ea10143f28053053929fe47c83011a4a0b1c16290371eba3db247cc2a3059a2a7c7b648cf8d2e576c325885311961b92431ca9d0ee91fe62a6854b04b6197414e861d04ea0e0c31e8fe48e7f00cc15c826284a70b1c19840078e7e103c069863b1ff216f42a485af0602001c26b82530ff23ddc2538d710502370c02585551ea51fe60698ff906020c8406985af081e16f426b85490502349402582c51f4a2a848134253800e3fe4180873f006a02dc7b6814104a6409c25399950ff20392129cff90e7e09b47b683010a92162412981850aaa074c0f68b9084a73fe431d82cf1eda0a8c317840504b215342a582530ca218743468fed00ae4c6c42787e30511001e7fc83010e7e18bc20280b704b215242c48a9d000e0a8c167826d10c6094c0c2855503da2e440e98a7f1ef6193caed884f0fc60a2a129c2cf05463fe418080b7207e1a5caed8853119e3d4c7ad837504a61c6c7b248cf860202dc4b98fec90c73d9c81489731fd1001e80e873f119e001c1ba8fa6800f1cfc12c8a9d1ff2233c18088f91eda05046928035016e0d6c81f8dc92032576c4b984a30e36213c7f6903310c61fcc32b8007155a113404048f9858a3db2467c555030a16240f68549203a3db454182c517091cfe3178ff9016e0d6c12c8f5d05a60bf46df8a9d119e15546e58497094640fc81995db08ea1c4c556884f2d9623e439f4dcb816e4b2c446884b2bb640fa467cdbf0c5e10146e584a31eba0bf41698ff9016e09546ea86972bb6213c7d3903306ea11d480c8aad0e3619244674dd584b22a7481f4dcb9b7e3d7416980351ff202dc6e4c259153a0bf431784050c7609542a6854b1f4e40fc1ba869720320b9c38d884f1122233c20b8649089a58a43454dbf9eba35c60698320994f079c7e24c2f894e28ca614c4972a09309e95b9794984b15242a785892a71308e2a4858508f611f425f9504968715242a797b295d7113440b4ab78c8a1dd2559c44d015d2ab631a87130d152a9e22b8668953b194454e4aa18aaa129c6e14a3588aa28d254ec54d0a9618d4aa94a9780aa04ec0404a9590e20e92549c5870ee92a2e2a4854f007e2a2a217c5bd0a9216bca8a842e952319343324a8d807a152c2a780bf2edd2a2e0f381a895073e9c0e98f6c94ff3d6c0e98f9e94f73e8c0e98f6094cf173c26a4a1d8c9e5a54505d7ab0dcd27feb4a88471012044a4fdd1d7217e0c248d249f98c06181437d49eb817e5d3a00dc01b0042049a279c5e30b0a13cc2e449bf8192049a4ddd1e320f2440c1b5912292e71a5c4b9499d8ec61d7c1f74973ad364a741734939877e30ba494c76725e124560be81a88c375f5c2f64305a15a0c12304c2052a9d04265098939142624540848a0b1426004c304852313f6167c28185ed117a14a42f189eb0c3666c44ce461b802610342058021003608543d881272ca918260848a0b1426185c30d86110c1226fc61189fb0a2e) (ReplayFast.packedGroup 6 0x45f402581a702f20e4c6fd4b538f6e2d4c88d8c2f240e0db48f84c2f8f121e2c3c685bf0bca47c41b4835f22fa479412c864506a648d457c81c31723497430e4b538f121e2c3c685bf0bca5b7c0f381e123ca47c47c3836106ba481c8be825930c619141d1861d24ba0b725a4d39f2b06240a466c1db0f6e454a0edc78d0b8e370c6b488cd202a2e440c287c51692076c5a98b652c1633025a9cb5316d5076e3c683d3173606140fa820f1046206c3e2878d073a076c7044b4996920e745fd83d32b5a31825c8c5c71b86233480a8d6921fa2e440c5878d16ca0f4c5cd4b918b8e370c46690151ad21e345a48b53873a45325a4cb5307a62d22466cd691b861dac1e8878d07e61e243c585c7172237040e582352f466174b5c8393052648fcb6f80250f8a4d541d1824f119a054c0ab83212ff24a1c3ba4c298cb6112a5c8cd6907a21e341f9878b172230a491f801d001e30bc91887c5049e0bec0a99873301656bc60f4c299ad2370c1e883f31852072c99a4b919ad20fcc5c8821518512e465c88db91b830fcc6b48c289b731f141e885c71b86072c11a8d690f1a0fcc3c4878b049e61740a99335247e5b7c007910b222242acc058db9060261dcb058d92972335a46e1876b07a21e341f987890f16171c0c58b65039608d43e2824f30ba054c5c88db9b0e6602cad78b8c9ad31e343c483d11b861dac6e28dc903865e8c6b483f30f16171c2df85e515f23754b5c81ed046a497430e88cd1ea61d2c32287c31f5e5c9cc2e8c2b20a630b46e08dd11b7207ecccd4f539ea61dd27acc77503da3d4ec3589ba9bab1e343c4876b1b92070c2df85e50f8a5ae40f6824d24ba372e04f8fae9b93070cb6f83929b8b370c3c687891b8a5b7c9a24dc59b86070c3b583d10725370e3e18dfa9b7f1d2cb1f47858eee16cc4109365041e1e143cc4d73a56a1914b214d698f021f0c7264cdb8f6e47c2617c3f318531f141254b91801e65aa57dc31d20a6367a466c6410c7a26ea433c39b065a470a423c87310fd1fe62a798de8c5b0e6c8e14623aa860e5a2fec3d70a97336ca4f42958efe0f54130c3f726da219c44340e5844e056c126400781ca09840038ff904ba15342a585850b0e18b435088cd052a0df4974866115f50a56466835b0ff2039431185fd108e098c41e88bb04c20a5482590490c4e49fa14ac2610b0e16fc3dd8c29119a18b43fc80e50bfa001c7fc8b910d5e09742a585490a9e30bc14a829315261cac3d182df27c636446ff8c331bee37f417587790f2e009c487809b116a278c5cc4c2f8b82162469493771a5649d469c83d9046a3222614c8cd04c216142c386611723039431680071ff21a8412e854b0a9a2bee30e863d070d23360728773070d18b63fc884704c218b481d88cd15f62e16253902e919b152457d8497094a23348194afba5121a3c81f462da0761fe42fe80e501a60c941ad8623108e098c41a8857107a23ac13080071ff2229c1ad862d0a9240fc81b8f910d1e2bac8019289205e113424b842d0c0a4c0a4dcc3a924e9233631c98a0914f04dc199484781ca3f722fec0e50bf91ffe02c970281cb09840038ff901a616142c380e50ffe09b4423826b119e1984c1c82cd203a3e44c598a83026e2b0c8228ba6908f1ffc13680e50ff209840038ff90b0a161c42388cf0cc20b3480e98b315062e323ffc0e50ff209840038ff90ffe349418a88478a9240ec81f90370d1e192c310866511b2229c57586b7185240ba3ffc5850b0e0bf4135928b1f4e40dc32088cf205e00c41408661008226e47b68f910282656233dd2bb066509ae187903a81cb034c2d7826b0b7a253426b87f90a920394169903b1f4e40bc2538d730aaa1dcc82140e581a609ac4a687f904c240ec7b68fa7207e40bc1878141005218ac2538aeb11ce23a444887f30ffe233407280eb000a063403f426b8ff2001c7fc825d01a616f42a6854b0b5e1a844678315313609ac338867b0e264a2c2688f6d205e40cc22884a31ad109ae0038ff92c6e125c50c88cf0cae626c3fc82610a921e8c7f68f6d1f4e40fc821814100525e5402b8841108e223c3fa92cb04d51fe63fc82ad20391fe63fc8fec95d71a3c25386b68ff31fe457586571fba0af481b4aeb8ff20a8c7d78fdd05763db23fcc7f915423db4162901c929b16f42a485af2a0a205c23784d4919f09742a6854b0d42190430e47f98cae40dc163901c8e7f0ac46a3426b81022bac8174261a03a001c7fc86a704ba161c2c4826b04c21cfc17e830f2506233c4a6961105ee0ee400a80b31f4e40ec7c8903720321fe401882c704ae05d47f6839500b2351c4f49702929b001c7fc826b0e7e0bf42e085bf129a0ddc1e49610929b001c7fc825d0d4e09ac54988cf8a9a152c328863b0c391cfe13580071ff21a9c12e854d0a961cfc32e861d04ea09e4322957927aa584239fc26b000e3fe4353825d0a9a152c467861d04ea09e431d873f1a49233e7f6894d0ca209ac0038ff915f64a0c4674afb8e7e001c7fc825d0a96153c18a826d04ee0bac01388cf00b616240f680d30b7a15242d7903720763db45418fc5028230bc560902f02b61354a82494d8ca2001c7fc8ae91fda233e7c884d9206d1cfe15682c71fe109ae0038ff904ba034c13582fd070e0c9446786490cba0d6c4a6873f1fb9253641992b730b6)) (q (ReplayFast.packedGroup 6 0xe6c5bd4b7d96fa0e7c62683a1172d0e7e6258baf1cd639bc73497bb1cd9063e7398d4516aa592c3778d2704b20bf411e8121249614a409993ef1a7a01b40ae917b00820c84af4975d2cf660f4ae985b127522eb472a8ffb031e434c1cf8b7ea1a7441488c935d21a52eb68868bad16fe34ea886d1c323ee465c9ae90e49a4f04849258529064a0c74615815d04ba4fbc69e806c96ab14a45aa815d226a1c6418886f31a4a3ebc4a84b558a522d5460587190de64c9414e96171b7a414c6924b55824214a40b4418f9a4e063c5aa4e798a2259325e1cbc3221a064c0c5829517c9351609085291a8a14a40908e790b2648e42e1924b259e1714b6181cb25a61bd411887d507d139e6294812124964b3c96986f5045a08cc2e292390b221f54a83949a9ce704849258529046e06fc969822d0466171491c8e73259e664c37a981d293539ce04a964502ce5814a044d4582da00f40b54d3fa496577c0b64b7f9a8a0e745bf4bad87362eb2036c12102d203ccab295e700d931365dc8e831cea39ec626935317612ee61fb888727464e0c2f88e730a2239e21cfce55073e2ee269ed57925ca23c25d6c3a11759302eae9848925892bd670c8e01173a30dc7088e130a222bd25becd3d1a862df469f8c0b30923502510c39b14414b562c89506a5a7048429484fd11e21714c2352cf8242009caf3938b2ba54b1e00985e32ad1351e15892cd1a8d4b16005801502054aee02b864d2b99492e206924aa54716c42da80d0a53b0c048dd52899012216a2fcc807101620dc46582690bef17dc2fc86e6a50344bc89e82ff228513e6205840d09f2004a93fc34725ad49d63538702a47f030c91f5259ab2e0a02929d17723560bfc8e1524b881648e400950bd83163a0a00fc01f2d6d403e8ed90d1060246fa7fdd1c322220d7c8e04f85a01e3fec1808f8493f727ec85e924b06024332925d1bd217b0c3c18190bca47f00f4081513386da44ca91ec549322d36c6307876d2b5536966d68db118423694a158ca2a47314a427d47298022008c0d6438d871a0e243948fd6a46b005c00581aca44b4e9c5b64bc38326062c5e15207b122279a8f2c1212ce5478eb9b8de2a3930bcc81080cd045946a6cc9907ca34f1224b2c510d8326062c5f5510780820b3413e4367a20e44248d98367234d441e883910d06be46a2883c36d06c2441a8d2d96d27490f661ec9832a33706041055191a4ba19544a8518b803a003c07d517daed24944b54517b83ce00fc0d351738c8a555a8a7c2cf24a944d6020827ca263051c09d90a8a24b195c7d7946085570aac892913485570aac8a782a722610aae15582b5225945b6a37972b0682197414d51698efa186a8afd25d1f5d452e24493888c0f452c3039169314e003cb304607a296632c89c86072dce4efa7f4d14b1fd24efc98791489fd33fa48a5d14d22960d741b0835f22be44bcc3190fca2d3629cb3d9148a2cf048c92551638c1e4b728b0c3c52b820f2a8a4d14d225e0da487e513b8ba65f6a14dc29b053a1dacc1a4fe9a246629c946800f1fd1448e02596df2237181c14150ff848202540f850e383825f7a86dc3490e5142e62e793a4a15b18a495145fd87ae527c3ac875b0af21de42ee81f5209a244c2fe990b105a4d9444f93d30d2218a4187849f254517f60fa85fca12b41f41e89081b2224e7a83ec239037e61b4a325079893e1cf27d6cfbb1f59299e36487bf01ee14d44c98321102e4bac5335075b0fa42e26ecc00b04e63762833c7d51c15417eba99755029607cc82f477b8ef6544c3cd505f820e520a825c1ed03e206fc126504987420e6c5b340738426083c0eb802903f207dc03b8073277541161fc902990fe221c813d37b27466632811d5430729400e17b955d05ea08242e44ff7a4524c824cac2f5132a0bda7f8c58724b64ed27f5c23b268d18261f286089fd30ddcb3d4fe58c5600d420b4fcf819204aa7ddcfbb027e051c82f4fbba0d204f486b4fada28a41bc0a090b4997338ac1eb8cb89f57189c16192249f3f3eb42528faa9f3b180cb4b4f8d856e3e323a0c7410e513e662e984d49f1b00a4b834f87b2de37927bdc5cf28a93de61ce99889eef4b8493181828457018c1154f69860604ec5128f67ab220cca7b2d61d04253d867bc91ea9b9307ecb9c938e9b8354dc00595dc9ad3207c2ba9912985f002ca6d4b918d921e2607b84d48f03607452941db8f8e1f0c3db8d691b821d7c3c68b910f0230bc0fd81db0f1216fc2f28a3f1bf6070c57c8af71b925ae40f6865f1ea64d54395874b271e243c41394171e093d6e2cf982a9ae7618c6b94dd5904e508a6e8c5992881371614983969b831f146178d691722076c70c960b173936e63c295c89ad3076c6ef4d278326062c5e84cdb801a530a617c1db0f8e1e347004b918f8e076c61b418f831e31aa3c0c78103b61f1c70e46378c7218dc9d24b53a4a223b252dd81d14b5233600780aa8fcf09040e193e085cf07ec2ec882110ea4d9444f975328460ecc3cc879b0d2a02f41738629250100c60ba80310fce625a332c3a11a4d076e3e181db1bcd0d4e310868f29f619920edc78d03b61e24466825f06a648fcb6f802502fe1d7c3c4878b0f1a16fc2f287b719b65ae488d836d06d2481c8be8645172123360ed88cd16a61d7c3db87c319b647941af835d2236) (q (ReplayFast.packedGroup 6 0x326664c942b1b0542568828df7212a3c5a7faccf728563c2278bc5e9049a2c340fd876328c24d140c287cb149a083c4108829117e24442f785f1271e143c39587750d0a1a0c3858ff51e2e016cb365095875203dc29a86c9212a0284341816906422ba438c50958f7e205c4c94a4d9e9250ac68a45318f8e2d2c2988a029217186401345318faa1f3c526981d212a08e49a48531334200fc4855095a1aa32fa527d86b0649293650290ef1a263d1c9a48185149a293c84a5105997e43bea158f46a1ab50ac7224f7181423dc2869c27724c5421e8028382a10701e4b9e4f97917a4dec3bf83d50f5a1d5c9cb4865b28621927b9c1fb2ea53d9ebb383809ec34e8c4764a03940639027acc8bd117e21cc4108e73a6ca00c2502c77f0efa3d22501cb4b0faa1f0c5d187cb1c2e280c5028e451c8639b61ea84f29cab3a1cb058bea96972d2c61f4e23846e4dc21bcc3790ee936a62f482152a520934cce4b4b9696381a69ec3e70ed64aa40df823511fe170404d819f2a122bda5a5cb4b1a7a36a26d6c6b9316136ae07c962a9b5337dc72087cb1b524de465f4da98f861d8c0e18cbf1c8a390c9b893ef07c2511411b8397069a2c3403298bd053a1a143ba872b2afe190c999890f274623b4b248e2311e638da6d3c52d014a64726a2c327208934f65aa8d3c956f18ec55b4bc390424d945e146bf8d7e0cf457c4d3d9c821f0c3e58e171a4f3914c8a8e42989b1efc95a8992989720849b282110f36034cb504bc3841e4ccc0c2872b1eb12ee6296971096ff03e4bcb4b4b987e381c5aa8ba31bee17a45a58b7f26e2093c0998e4126f21f0c70b8e4526de232444488c1103622fc9b288210b42378c7218a03140a062c1ce93cd27a60ff4109942d03f20c3c0148bc296ff2e8c5aa8bb916fd30863e18e44978701ccb374bb99c2e64bc65f4baf8ebe1eea5d6c0ef284d2e3e2ca86850ee92dfe72287c31c812df62c994c696f712fc1924b558faa39025a5c7cb1c812bd606c821293bb0284a2c46bf8ec6070c3c383410e920e541c0837f0eea195c0cf863b28e61d1414086bf05da1e9c2da8f748c8b48dc2fe403183f6240c9c7939f2b1e50540184601b00e62fa279c7790b4224242f78391117a22fc46487590eb64dec9b288890f5e4f4c1fb86290d1e1802161c2c32125111e192831b2f025b32222c9c112710d9e94b84e0831f57e4a79406d8b9a4fa2015c0670b0a172427998d8803314a4090924b003200ac03682592b42577c0b4406d80560064090924b00da072c0c782d705aa1c14aef92d511e1063e090802b0032492c294825b2bbe54640b4406d805604841b38019249601b412d95df05be1c144788447054101b634282d68057048400c8d45047a39cc9258529031e11144ee87052af200ac036864493bb14a40908445047a492c47892e500da1c4401586459a7626ec5bf96612de911160d3917b008a05a20c7c18f00310e7ead7831b1a4901b612c806d2d9d0d9e37997c880db581c020806c831f04840e587110e0e23c42c88447088a1dd49f7928d1ee500ae4a8895300825b3a00ccd451ce600ac0c78019047a048492585290a4e05a4171870b2ad613f49fc88f10b62111c3b995f3035626ec1cf836704ba5594aae4367a0a60c746d58d25171e30846d398e71b510b8e0239868803308f40ae917b30d60c44192870b024200646928d95280e61ac92585290a4e55acaf184fd27f23ff41e885b10ee64c344dd8bb91b59006600c8011015a1c2cb7f418f8d0a00ae6a2823d0242492c294818f0e321bd43798af5005619141b382de80572bd4294818f0e321bd46a2823d1ce60484925802b05c60d9e0ae95df06220c944ee42e38a5204849258e731a8a08f40c787190dea0b7c015c2a3024204cc12c83672bbe0ea40b48047034e009c02995d3181652ac24482fd06264a5c5bd802b241a47448738f69213100ae01582e323aa4444844803932b100ae87690d520c643a401590ee95eb14a40c787190de61bd46a28e730242492c57a8b7d16aa0964aef8169008e069c0138b4b27512d562948121249639cc6a2818f0e321bd43798b7d16aa4bd44dd4b7d847a04843228f9716ab05a4188832513b6577a57ac529031e1c6437986f51a8a08f4090924b15ea19145aa815d2bbe0c44192825b15592d5629481212496351411e818f0e321bd43798af505be1916090825906ce1914aef93ef040a49940b496612dda45ca57ace730356063c090924b0a522d54aef81691376011c01397b9031e39cc0d589bb2a0a56dc57a4b5584be09648c34b4b8b62574a57acd451ce606ac294818f0e321bcc37a82a3047a0484925813315ea0ea49f796e913760964aef82dd02d20a848208053258a0bf45a58b5516f60b8c8ed836d22212dee8db91bd237e442c8dc802b21090b8e7b382e296ab43541b690ee96975ba41518b4b16aa47e48728f6921252d5615191c5221e472c8e391cd0056421a5a5d1ad2362420c8d791b30056442257ac9bb06cf048412c95df02d2011caf496fd07d1063e6a2823d1ce6048492585290a4e04cc5aa964b0dea1bbc6938259256a1efc0c787010642057407996f72aca01b423f95e9034e574c69e83d10b620e249d48b7d1ff60d9c57a8b7b175a0e741cd8b4a975b3d8484991f721ca0b247b44b7b96f62f0c88a4b7b873a) (ReplayFast.packedGroup 6 0x20849b2889f267e083c9e980b90d22086c10c819103120c3c24f8921037600229dbd6131985156ea1f855aa7670144727539980a237fa9cbc05127170fcc3ec536796ee0e8464e53579c963df472850fd9cba3964c8a90fca6a764545df534da69a4d5c48785a926a54d5e19d934d177e2f044879332a6a71e6475e8485177d4d369d188b5245a278c5de4509a45a22fc9b2887d266a65e428485a931fd4d2639b9498908f211c1fc48658efa07d42ef854710ea4d9444f890307664e3c3cd80b9312e0c244324d798d9e35e29a3c80523c54cf6187879aa66b145406d8b94a637180c33e95e495bb067cc83451b8b9a146ca2a476b8ed60f9c56e40518f86014297ed77d0aba064c66852ed865a2b7a91cc4b309861722843c31d05c60c826b4c78b1ad22dcc5bb982b16d535a619d89e303f619aca538cee95cb4d9c2f7478b8b3216745b940518f8a0142278c1f5282e35a49a641ff8c1e13c2028c05103fe391c57287bd07e61e2c2cc92391bf654ec6d44ae583fe0144723878b25da2b947058ca919852b961f98ae5164e32646d48dfa8f171e2c2cc87bd1c9a3f246f3478b8b322c447b887bd0ebe17bc45e88bf119221cc41093651112421c1fc83d11bf61e2c0b950879c9a0cb41958e0b271e1df469a8d9d03f64e7cac7872b0f3609b40c280d30d5e421a7b8d3791bf505ce0df85e502e60e5a69ec2bf22dd275e0c987370fb50dc60c9873706e105ce4eb94e302e616fc92e92bc93af0f9c0df865d2d0e0a7411a806b0b822bda3c5c75f037e0f9c1cb981d151e0a4c4eb94e30f165fcc9aa49d7b03a2a3c69e83e7266e0d143af81bf072e4ffc2f289d70e9a4c3c37b9727201a550a4ebd3092562403457b41ff80a2391c0ff87bd13ae166491c8f931bcd275e5018dfa83ff01443de92ed13ae37ec0e181fe93af20bc11b8a8f27f65404305861304b609647b889d683ff16642f788bf1042330ca94818531fa07b4043806f0b3217bc460889b117a04bc7058e4d1a6a389c1e9963d2eca4d8c0ff85550b020b1c22f52f1860241e2976d3ff1bf54b9619c839b06e14b769cf952919694b5e6588f7d19894b4e2e0822c941328249fd51e3914a044a87ecebd1f26396a80acce519923df46734fa9993632746458f7d8326573a028c7c5174e01447be8e472ae6330a7cfd36f2ae622fc410943119b13df60c683f3049e3e7c7be90151f4b07cc1078821117e4dbc7234fa3825601941cb4f9f87e63e1e12793711bf501463e2805089e3185437e405180a213c2118c205245e08c42c484f49efb37e49b788bf104250c46f6405180a237ea39ec12128a10146099875f03960f9c3de80511efa3e7c7c385990bde22f445f887310424d945f98bc703f6563c3be879b07260ce41da83090e793e7e7be80510f7a3e1c2ec85990bde22fc410936517e62f1c3be958f03f65cec4be4f8780a22e927bec55126f23e1c2ff40518f7a15440c680510bfe3df4723936f1f3e22fccae8ee89f3f4dbc45f866b1452103c9b28821031a0f9c0e5940527ee084c3cd81f301a61abc80a823502b6134a7bece2f26de22fc41094311c0917fe1f387bd0ebe072cbd185e526f208143c694c7245e4ebc94281ab02a6048408e811902b6004c4d6834b004e17fc27a861b0dfa49ac34d831f009e134a30dc65d072d13d62ea84f48bff3ea47d183f51f4901460c6859d0f7a154424b85d500a2391c9b788bf104219aca188a291dd2186c251821280a3125c1f387bd0ebe072cbd185e526f208143c694c7245e4ebc94281ab258e054c08e81570232056c27a854f1efa3e7c01395bd0d3663c42ff827b00a113c62788ba69f0f064c8f144f18f8a3e1c65983f3049606342a884f1035643f291ccd1f1f92334a8b6cd1b1f923342278c3f304963e1c0c6855119824dbc24288bf0e562084a1892390ebe0f8cb959377068251bc8b681c7039a1dd416782d10706084c0d480d309e13e1eab987c51f0e4b4c6fc4f8783ea06342ce820f1046206c7c352d59bca1cdc72452d3b26e3824967c75f07c65caca3798910cba04248b688630d4e4e42431d39512ea218a30dd4050426129c30d523997365f0465a5237aa8e473609280268fd7240c3f5939ea3971b2438c51c787ca04a28e2d421042546feb098e3e9ce721d473951b38056165a8d8cb551c2d46be3b383929e37144478d51adabf60c728c3c1c103dd45c60849438a233067c87f507d95f241f247bc26d11ed3f5e1768fd6a22b010418d510f8b8617141e4510da6ca2084c9450ef847a43ba884c1fb2ed144168fc830d22ed00c640f890710ea00c2877c3df0801435617096a08a6314c47204847908e0ec2501c3e7037e1dacbd18237140608cc09080129697179cc0e8af927f529363ba81ed22e20e5a501c3e7046e50e404a94608a6337dc5018a4d0a622d2c3e187cb1c2e0ea42f381d121aa2c3411b981d15f24fec4178fe91bc5435650281fb1c8a0f54c8882111c863d6482281450be13dc67b882aaa12b0364195976a9feb02948254a4d8a62280c5a58e2d149a390278bc5b30b861342654c1fb07a620ac1fc8c990422051409b87d09933207c410812f117e65c2526c7c3220a0ea46fb90951fea3c5c3e58a4d21aa32648778d1719520f546a250efa8560f4c0ff83271ba543563b186852fc6027c3ba928705bd)))) (q (q (ReplayFast.packedGroup 6 0x20843358a29080a18bc6fe93ef26e2093c0908de9073a56243989417280a084c2c181b7036607e401a8a151c761afc3d548b7916e2e947be8b96916f24543bc83f3031a167476a970f0e664b542f788bd117e232445488210cd64d94107821314524f4c2d380d3080a103c25386af141e093c9b888b6941f5d7c6f049159ca20fcc48a8a0d976a3df45f84915848616747e48e8b1cba17bc9f79371117e093c410866b26ca054c0ad9405042628a43cd840f0d5e129c2698e7e8fcb02f402893791bfa4de46ff87e5269a2e643999379031a167439c85ef117a22fc46488a9104219ac9b293f7042628a49e985a7080a103c25388b78d5e034c4f28b031be601c406c84d311d2147429686b71bea37c43708fe08fcb4de45cc93791bfa16740c693790e7217bc45f88210cd64d941098a2927a6034c253840f0d5e5d7c6f94739a6f237e20fbc68504da272c16f8387012e245205ec0bd0f9a07da365c4b3020113ae8d993ee84cf0484c8641f7817a01442a88e4f1c8e283c5098599245a22f445f88a9104219ac1338de703264d64a12939f1f26083c1098dfb0e561ce4398840f1c16330c2d381f903ee034c01a876303964dc41f093ef12ea13ac38d8a4d0eea0e5cb1890750cae174c365956089d7041c7238a0d14220fcc5d3824f073a0484ac48e390b0206dc27586bf8fca1b8445b426780a2393c91688bf104222f443980bd07e6099c661957328562e9c70586bf1bf5099e05e874900a2393c6fd82671ece382a38dc1bf0bce08dc7ca871b0402567a7b3c1fb0efe0f547b3939ea7c71d8cc6153e18ec6070c52646bfb03a1afa9e2d2b307294e5ebb083392d39211e0fd877f07aa211a7b3c1851ecd34866908bc0a6730f5458f4ee9838202240f747418f0e1d741a487408d330e848a043b19a3a64dc773433b83f650c4abe83d50efe0cec40f8823104221cc9bd88b311020ecc34c83b0958b2b1457095731645348675f957319d102f67268ee900a2151cb5a8e0b03f6393c2ee83d5278a425499c93c500a202f49cb8ee91c9e382c1ea8d2103a25ad41f9832d142634d450793e110d6330a9f0c1bf04763facc229501030a0fa43ed8b490ec61cac19c877505a20e529e2c0bd162134867058e4f16220f540fd90950bba151c5d3859d286255f42ac833b1422283440f88290e5a4dec488949f27a61dec690486b87aa21aa99cd33907f25dac477887f1102036c396887326f616ac9b283b7293e101c34a93d3277b1d6c856486ba09a6344435932c8fdb0cb43f652d3a5a644a220fc4d309aa107ca6953b38aaa226c22f4ee99dd239329a5c26d13964d26a06837c9dd33ba49cb80bd00a22c4472793492696330c9988de6a69750d41e893bf1bcd4d2602880bd272e3ba47278b110bd237ec0e1834126ee0f449a481f5209a244c84a872b065a34d44e58d9aa6933dc466152b38b2e4974c5b502380a22c52774c0511bf63ba45d48051017a4e5c6fd8ee90aa206347288b13256606ac81193711bd20e74c9285f3222d4ace6fd80511dd239440c69379204762346624ee99c9e2e9c3bc970f1bce0634c46937919853b5619d949713c51fb61d08077324501c63f68829041e084c0fc81f701ae1f940db807103b13b3e0c9934894df0f547064a6d87aa38224bcc3d51bd91cee7be8dea8ab72fdc7a595731a45090e0c98978817b01442a893b30ab64e5c12180bd1bf64d1439d81851e9a347ccbe8ee8916306fca8081eb012a1ca41f494388e77090c2f085270e3502f62ad939704864ecc2a390230bba1de439d81fb07aa37ec9a28185273e1f6c5a4881f104220a4396873304ae21cc9bd85ab110224441d9949f080e0fe49e9877b017a1d6c18192b32b4d1cee39d82432cca37b40e1934527c206146788a6d14de3b5476785fd11625672811c0510ab64e5c39d82432cca4e640e1934527c206149a5473b8aa2178412185271bf61c6e0df876316964d14c5f892b0a9e05f481145db99ce50ac75e455b8bb64ecc2ad8bf32766176c2ad93bd03f650c41ea877f2afa0cec40f88231042101c439937b116622041d983b1076e1a6634c871b0b3a1eb41fb875b0e754ef69d985db1dd2156e2ad8ba6a5e34cb46a8993f03220624483889f10ca127c9e9486baec20624435455b8ef217742a3818d0b3a156c3968e0b03f650c41ea8f3baafa156440f882110522d24203887326f6220448882571dd70ecca4f83f927a61dec1818d218eb6126c85645db80a23d3497893b300a2151c7758bf52d6a07ecc9b94310b3a348440f88290ab2149c11f89111e764ef43cd85db2d8a3cc2978d3b3278a4bc45d48e4927b748b445f8821286238329eacebd245a22fc4108bbf28623a72978c5dd0266151c3bc8e470b3248b445e88bf10e620849b293d327aa2f1c0fd83d52b1e0ecc2d592f110f14f5609998491c154f1602893b31013392c5d5891f1c1d04464048110a77f1cdcc1d9574a7771a2c4a853b3a76639329dcd2e103860d04aa88395004e3ebc175865f33320f329dbc1f53066505c5d953b3a72e37ecb0980510aa24ecc0e1966504864d149f081850c020f449a58cc303ea083c40f812f26f6152a9a5cd211e623c940fa934b2b3918060e1876326ee18029d9cdfb272e04cc2a393b30bba1de49db81f507ae244cc85983312be25742fe89171236) (q (ReplayFast.packedGroup 6 0x5c8c5bc48ef8bd23482459c051017a00444778730915f22bc5b9904d17dd22be4f188af116604bc48695bf2666346a477c7d31162330445bd833174922c61eb8cc090eb02f400888098fa620246729833177920261eb8ce48e631f4c68e97050e611f76b8487319a3a60cc5f84011817a1f2c00847299a960e6c72c43b7865a34e20a6c3d51d3501c611b81bf03d654043948095035a009438d88b0802302f43e98071017a0144008814d076e1cc43ee922d101248b445f866b10421664732819326b2084ccbc94251d3a1cac0698ed7081e0dc23eec5990a8e3df42f788bd117e4dec6f582e71bb91cc61db8731245a1f74404c8bf03f62084a0b8de88fbb15445948a7314e21c6c74e47318aa23df4580810913c21c6c6ed4309861241e21dbce49076e29b49df8de4876f3a2c4eb8ee6860b07ec43a971b189505360088071037e179c05e80510e620c142cc922d117a22fc4398821029a0edc70681fb0efe0f54ac78f73266a0ecc43c80d31b3e38cc170832d0d920c7c1368d36876f48b4460889b117e4d9445e937b0b32151c999872b05ce37b43b189b10eea380c33186850e2e145c695832d00f6404c9d642e78ef20b9a0a6c14d0212285c9fd8b12829b48b4460889b117e4d9441088bd10e616642ee85470ef24ccc9e9872b0e5a1ccc0a68763169626c43ba86630d0a2c140fd83d5327a563c2d583b30ef641141db8ae70fba249c58480b90abb127c21d82c508bd053691688bf10420fcc40483e9046e0532182c73100e2004405e88b71c9229b42ee81bf0bce151c3bc8df90ec6607457c8e0903f60c14b96884711de0fe4bb583390e5621fc06980db072a1dd42d58e2f25661c5c38884810b5e1352182c1fb212a06fc2f386850aba1dd43958d9b10f61f6c6e4826d0672061406d800705ae521cb928e2f060a550a474c1bf0bce551c91b92d3004d22de03888b716962c3a45bca5714a64fec59142e787aa0b9c3d74809a45a22fc9b293330e5a4f4c45e937b0ef2208443985990bba151c4969339163e24c41c887af03f6563c3ad868f113e0ecc184849f21591f9643a8f668e63004402893991ca201c45a58763037e02f402885511c9616642f788bf10424d948118e0f14624e7cac7938f1c6a0614069872b0df307b43ba965306e1157634287750e5623ba1b9c5af0b7a135a1b8c763303105360df946527fa07aa008c071037e02f4028855100221d8c9bc83e127de51141cb834d317a05341b8922d117e4d941b992bd0d0a1dd43959359032637a2284c09b2c010dce3b183e1072e4fbc999872b326a1dd21b8ce4926f21d8ca2283391c462c3c6f281931f921cdc2cd9333121e243441388b510d2084c2ae837106e6036406d839b0df105369bc83e127de06fc3b1839700ca388c2848599029a48b445f88210cd61cc4748819332f24d64a1282131e661cac20780d330311cc69bc873a8a131d8ca2293ef020e4de42a88b411e963a2c7e48ecf0ae2166c4558f230d06517cabf86430c7a23cc79c97191e5e14b4aee84d2802300446fc8dfd1efa376a0a6cb471efa2c72008c01100e202f40288dff0a1237e42cc922d117a22fc464937b26ca20446fe93330e561cc45819551037e042469489e7065a41141e894c7020e04940918027033e07b40a6809d0a2e37c2398c7792aa206fc3428add0eea16443ab83910f560f4436f94c7240e04248b391cc8a1306fc6fc87311bfa48b4460889b0a12198c3418b031a5237d46f8807b11491cc60df86851bfa142691688c9111222fc9b28821117a4dec3bc933327a61cac39687750eae1eac3478b0313d227946fa85090a1e1b8c82f90ac8dd7042401346bf8e565c5a182c1bf0d0a2b74b0184890a3a5964ab584fb0dde1644b46401180e201440088267321e0f4435f83050dd6376c9df8dfc8dd74d5c72e4305802608dc0df93fb03d60c144958185294a291235fc6bf0dd6395c9df8eb08dd73cbc7998f7d1cfd1afe0098a4927f50c160098a08802302f429a8071321e0f444178267321a08dc0288011189a455c182892b0d7d1b8633495cb01091afe37086bf277e3aaa370cf271cee3df47914305860a1afc9df8eb50a163af235fce5b1a7639646a28da2860b0c1435f8f7d1c951afe7a5850b1e790c163758e8a8023004c41782370aa24fec49595010c16004412c825d130a10cc18287bf13b501c605e87d3017a1f2c038462f87aa4efa19dca0d17ed08be069975e80e3014435f88090bba151c19d8599245a22f445f887310424d940388ba926661de49e9872d173607ec1ea83b3076e563c44f877b07222524184849f277901c602880bd0d7e202419d93db090a48b445f866b145218bc2078405104250c40c688c110364d9445e937b115223242cc877927a64fdc10986af094e07cc2d381f901a600d403881cb045e21e42be87af061e07645758141328623a2117c3f307a208bc702975f049d01c606986af146e3a5cbaf84d3163e147429680d900e23a6474a88e91fc21b8435b433b80a21afc404873117de3b945558aa906751cc65d287790bba151c0c6859d1daa1cb45368e0903f63ceca1845599daa1cb42ce87790bba151c74d8a5514a207ec1ea94312afa156440f8821105221cc9bd888112223baa35fc0bd00a21f9448a88b7175206341f98e49245a121445e88bf26f6) (ReplayFast.packedGroup 6 0x4bc953882111365514a948211036206ec0dc8185032202d412181ed010e1f846a6806f1d56201c16391e28df31f2c724448787ae07d42ee8547322a413448987790e66642c5288a550bfa245c48d882126ca227c99f820f27a602e4348810d03220624187849f0d6e248424388e28d7f1afc659438d83861d8c1a0839526ee60741c646bf87562be424c81c30ec60d041ca92b326ee60743e583d1071a1cac662890919810e362df83410ec61dd433c866d0e161c441c696bf05da502a2efc59926660e4466f872b0eae15fc4d8877519ba198c28894188aa71b2429a89930f7e1c643418816867701cc00880bd00a20cec3e985530bbe1f2c35f86f90b320f4c0fa8f93245a21e464c8e91117a22fc108877d10e60c141d983011b491be67a595231d151afe7768ee71efa399a2efccd71a3a3df43e58d22867702f43e580bd0fa6014405e801100e6154c1f985df1bfe0de47258599038607d41f9922d117a22fc460812f1042226ca9482111b5206140c881890266021c0f6806f06763bb455d8ab91b1a3c9c1e9976526c660c443c81bb016a0b1c3ef9346867715440e1922d117e2084a94818507e636a4043876303da607c9a2816300de04cc0fa821101a606240c888c111364d9445e812f0b320d6c35f86f92a8a04340dd80b50e623f7c3be833a8e6329dc53a8ed31db21f7c2089783100a044a37cc3d32f363b64288841123fa0fd48ee46bfaebe1afc1b8437983861d8c34297e306f2090a2efc07300a202f400885530aa2151c67a8d231a3a07ec3be85d9245a22f445f85ab10424d949cf958f271e1e6c0c280d30e56127c68585df0ec6070c37c45df80a233a22a9c7cb0fa6154c66385df1e963e4c74845df8aa6331c39d8e8b0e6e3a2cb8284f08aa71f4c6ff81c30ec60d041ca83ab15f2331c24c8553256515662cc81c326ee0f4443c455383864ddc1e88e4b03ea16642f79945117e2084a948211030a001a24cc1c30ec60d041ca9551303a1a1456e829105261dd4970802710c61d341789266848763f412681ea83ef1d843ae962880e702f43e580bd0fa61cc43b18073017a00440fb82430ab20f5c0fa85df0a8e24545e28bef115e1e2c3bf952312261cac196990b31a24cb46a8993f28be0b1c16281910312154c2aa8899113e2f54231849910c91e2e5e28bef0efe21aa398c0bd00e607dc12185590fa64f54c8a8bbc8ab30634c46424383ee01cc028824287634acc1cb433b8f36127c4324243975664dc70741f780e602f4008805103ee1d8c121833b16d60f541d887d316c62dac1ea8b770ef235a43c587310e5648b4c9e9911208a0e44a2f88c1273e0b14163857f27662db21d8c01116ee4efc05e82a30fa623445b9433b817a004403981f70ec60cec3e9859d031a35a4398872b245a517c45f8821286233ac647807d074250b219dc0bd002201cc0fb87630d0a1f4ca278d68848733d45bc94310b3a208445f85ef0fa60ec20fbc01116d201cc0088ce700a233a405e8f9f0fa61562039c0bd0f9602f4008805103ee090c19d807310ea2d943b1922d1182206c0c684850e56517c3ee93671a06327403e81d68fbb48b445f866b14521014242818d26ca208445e937b0b323df43bc93d30e5a084c35784a701a61f741e893a1208a0e443d783a1061e1d6c347899721591f763b184850e56517c91688bf0cd628a4207818d1182206c1f985e9049620241d08c952ebe1f72404c18d0aa2560487d81b126ee06aa3eecc8b15b6324c9bb81b1279501ce91688c91112230440d88bf26ca19ac410890d19ce2da44d289a9191a4f4c0c68a2907420ff410984a7061e01ca19dc051017a00440fb824306761f4c3b1873107ae22da398c3f30496154468d8b731936063476a83a121f61cacb12945f19fe58bc2adc07d20d50cee02880bd002207dc404824384861f4c19d855b2ae62eaa2adcd2316f2327c7be83a119ae56049c081b107a24dda19dcd891a3a2fc41d081f5031a16749ce424391de090c3e987dc84871f4c68e41f7802202f402881f704860cec398855b125a21d6c8a992f1751156e0fb8051017a0044121833b0e6248b445f936505460d6c2ad47318fa622c4457872b0e625c7496a4731916e2dcc655818d01b24714baa433b80a202f400881f704860cec4868cb28677014405e801103ee21d4121c3f30266091c2a887310bd2090a0fbc011017a0144459833b245a22fc41081f7124e24b4c8a93b6925b004496b492787ae4b5a486d915325e2efa0fbc8b300a202f4008833b245a22fc9b282a306b607dc2adc3410ab624344688915b22a2ea2468d22d117e4d9445e937b0b322ddc4a1894127060e443bc933327a61cb439983a50eb61ebc34788d0921b48b445f93650cd6208445e937b0b320634c97848514521cac4e58879042650143d787ad0eb61d6448693d319892436202868f094e0c3c4cc90ac8ab70f441eb9377198a60045c741f79166014405e8011067617a4562855b03ee4d4c5b441f7a45a22fc9b288210aa20634c97848519ce1cac82293d303ee084c1878ca48ab70fcc12592de86770fcc2f4824b0aa2090e2ad81ab04860cec87d839d21ee335c1fa94128ab723bc1a0890d0b3217a4916855b117e19ac43c934b175648b445f936510420634ab98213280a4cf4657490d87a24ddc5c7872b090a))) (q (ReplayFast.packedGroup 6 0x299c24584d52d562bec8298b491b7512661f983e91c96286c2ed8499024257a2317cebf17823a7cb058e5c8bb74dbc45f8daf1d3d12665e58be317b64e7c9289650890f152429a85e71bfe1d8c0e5937107c24fbc24c81570c461a0cba341c9892e00440e481bf046e121c3ca87bd05ce2af49e196450336176c2ef981d1f29177e1f983e9143650e22edc1bf046e4e1410294bf156a009a243c3f30fb208dc41793d91406121ccb98fe91bb5121e5018df68393125c00881c90bb618bc24393c330521ef40c28bf10bbe2f2a317c4f1278606143de8e4b0bff4dbc45f8821273e383a2edc5d3092e179c3de82050f0e0b9c2a487470abb596c42f924086134dbc2f7859f17b507260e483092715109619d818b0ab10cee410939f29323bb2184c4970bce1d7c19d854912c626242ae8ba50c5e076c2ed81cb07ce5e8cc2585970bfe1d0c21286f7061117fe2e793a72be64ac491845db8bfe1cac3a18425177e2edc7ad8bba884b173c4c489630a924c9c20e85db2f7a187421294b68bff173c2ff93a88c5f64843a785ff830a4e9c5cd85dfa73e208445f85ef0b3e2e7a2aec4970676173c3af855d1c8e4dbc45f88210bbe07cc100820f2be64a340c585ff1bb5177e0ed85cf0a921d7c2f393e90b92122c2ef936f117e4d94410862f0e5619140c58e5b271e394a322c821273e526474e462f8b9e4ea42cdc1850b3517fe0e594ec8bbf072c1f3984b0c361bf22edc52f302915762a499210e9e06149d38fa5030a1d7c2ae8e4726de22fc410859ba73e37b22aec5e703960f9c3b582350242550a19dc01106751566733938f1d210c26aa1876a83934e2c10284970bce00443af83e50f1a4ebc1e784990026072424385490b9e0c2492d85590dfa183c328865d0cb6165ca50930d08522594afc93a508f6061439597f912a62e1c5c48b81170654acb2844878a622f920e4c011090e07241f28499002608143c683cf0ebe4ebc24b85e720e6072c4d6834b0aba173caf9861b2475157629890bd0bfd07260e4855981ee046424682eb24ad07260e484f1892e0cea0e4c75f0bce15249d783e5093208142e7925b0dfa196c2cb81c903621944307878d0ed2004c1e794a1261a2594afc818527e25fe46de8e47120a0e7469d449982422df439e4487892e0044184833b8a6238fa184c78d040a179c2a485cf0b92557487942e78a623d0a0ddc3d73216244c09b8645021906463bc970e817b15d410b4073b10e0062028d34906fd004605e87d30676014405e801100e606443e581bb05ce3e4cc8a8de885cf0f5c0fa82e70ec60c242789417277e1cac410877511021a141fb839b1b0d0c260fa85dd0a8e3a245168a2f209a244c3bc98d1321617f4395872d0e66245c48c945f0eea20849b2889f113639d43318685041e4f4c34880b90b3635042aa855c85cf0f5c87e93bf1d7906ee0dd87cb090e48b445f882105ce064c7be939f19e50b9e91688bf26ca208445e937b10e617742a38ccb19aa4d840fd877f0766563c17393d3061216aa243ccd119de18bc68d43eb8ec61a14bf187750e425b7c9a29969287506ee1f587cb0376346c66a839b124e4e0a1bcc0a10a7211f20ddc79503764bb41bc8927208906ee3ca81bb2666243c9d188b5245a4bf48b6840f0b3633fc34180a12b6906ee0dd981d0ec61de43ca872b0e6e1cb44ba945f0eea26844cf89a319a2333433186790cda1664916861d117a22fc46088c90d1a4dec9b2889b11124f4c49383f927061eb419382c50afe1d6c230845f094242b21f5c3eb090e1d8c3e58d1b19aa3ea40c98685289e4d62243c7cb19cd0fae3ca8fa90d0a06ec3b187750e564ccc48793a3245a0de666888b1277d06ee3ca9014832302f43e981908373375448d4191832201cc1ad833b002202f402883f303721d8c1bc87cb03760f5c1f584870932556c9b9922d0dbe22f49538107245a22f409795450b02230444d88bf104216640e1855107e64e0c43c8da92a520b1c1628327030a367c04389231da25c5422f449986b61d8c24387cb1dca1dfc1eb81c30ec60fcc9cb448787ae07d42ee8547209a244c3bc98d10e560cb4c8582c7058a517c978904d322a0f5c0fa8a6914d63b342fe859b122e246448d882111364cfc10795450aaa160422f43eb86760fac6ac955b1b0d0fae19d807303a264543bc886b1aa906ee028801100e606440dc833b07e60fb40dd438d83861d8ca2f8947010d06ee0e18cc1245a3e5c65a41b983220cec00880bd037206ec3e5838c83770cec4898487065a06ea1c6c5db1d3906ee19d807303a264543bc886b1d3506e60088191067602f40dc87cb0bb633ca0dcc3f30322004402883eb0372175c126915283730cec00880510322175c1f983eb00e602f42a881b91a521de42a88cd919ca16649168909208a64441c888bd117e230439583270eae21cc9b2889b28be32943f585df102e1efa0dcc13303a20a8c342809f05be480c84b86e1089a115440b91fe832302f43e980bd00e60cec00886bf03220eac57c849903861d8c1a0839525660e3439581f5037248b42ac9359117e06144108007042106e61d581c30ec60d041ca92b3071a1cac82686f883230cec02880bd002201cc35f83d703220fcc12697a483230f5c0fa87cb07e604cc24386f90b3248b49c1887914b2297445e88bf1182) (q (ReplayFast.packedGroup 6 0xe6424a93c3030a29b42ee855c892b07443a98df90923596c3a385d10a92179c3b181cb27621954a83863924da1e0c4d7946a873301c424883991dca3a243bf83d509290e6653683990e564ccc488888907ee17761ce8de4873317fc3d483f30c460e642bcc39d074235021ccc7790bba0fdc1cc936d10fe22040c2818b0af220849b293ab1cc239ecac793d303f6127c2d546238ec63f6a2ffc14d1d3639643bf8494892301c42a487a90bce0fcc3a784910ec6072c9d881d70b2e198c3ec945f086e29b49598395067239242d1c5ff074235546b689031692168c43b818503a6226c2b6840f08bd17fe3bc83f726da21fc44185830ae621cc40d81dd1206355403e8ecc892301c40fccebd029a17743bc8e9b03f607e424c83f707324db443f8881030a15e42d5882126ca6484ac793d3093e3aba0fcc74f0f520fcc0eb8757293e245c41087e483af1d3c7ed41b3802207242ff820503a201c42f3873d03661d041e883e127420e746ed41b380e2179c0d981cb07c24fbc09081d7092239320ebc7630a924dbc45f936526661cac1d881b78ec61524984862283671cf46fe936f1182206c45f9365104222f49bd877927a64ccc3148ddb328e062c1ce93cd0e5e06c42c181b7036615f410981d703f21eac1e880290d1e531c4f489e528fe04843718df48e7b01c439e831f88060c7a39ed3791bfa4de49b788bf26ca22f49bd88a90b4201c42a485e727a61abc39e82991bf634a41d093a10f5a279c08483d103621604a638107023a046409093f11bea6484a468df28f5b4dbc46488891182206c2d081dd07fa34a403e82c9055e37c434191a08e7b1de43a787a907e61ce439e86850eea1d5c1c887ab07a21b7ca63922f02b61c6239cc74f171e1f622ffc01103921ce410281d100e2179c6fc83e10bfe1d062a487870ba21d1c2e495f5221d1cf63d4938a8bff1ea42efc3f30fb212469b893ef02b6048408c876303960f84bd181570a92179c3d64019892200622aed79f07310c7e3a782050a92179c3c3873d0ba21572038c31f0bbe17fc3d483f300e22e8a2ffc5df1bee2d2c5d145df9c7e0c7c09998491c0d12560c5839d07334db41fb85830ae6500a18fc4f11c5a0c7c1cc8df71c462e8a1cccdf727de041c09091bf26de22f44548de31c6e651c2c0948c863f4de46fb41c983920c7c3e987cd0a4e08fc3e283991c6a12547e18f4d1c1e07ecc2b877d2a4a38f22acc5492f024aba24ad6131bfd0e6618f80110f8a391218fc1c900220c7c1cc8795157a392c72285490ba24f0cb2d804d0bfe06fc11b819b270a12542ac85de892b06fc11b93850bce08143c38267297e172448584948bff4f0c0c287410bfe2eaa3f5d3c32cb601340c287470a92179c3f5876303961f2c3ba865524da18e4a70868a8fd7176c3e58bf48e831d1c2e8873d2bea1d046ff473d8f0e0814b61873c8e831d8ca22473d8bce174410285492786596c02687470e824904aa492ad2f024ed430e865f8ce61dd21d6c7dd004d0e6618f81c90bce004439e87eb075a197c1cc81bf046e4e146ff87dfb03a2be4a2343998fd6197c31787631c961cc44028bab084a1cac1cc839d0742350a1ccc5490396179c9598597086e4e041e883992bea16d411a810702421f7a402c7630d0a1dd43958bab084b4dbc45f93650849197e5528f4315463b8c72a871b1d750eb618f801103921cf43f585e7100a15243a786f90cbe37fc3b181cb33561dd4a2f95070d0a19e4336870b0e220c24a3588bd119216c42d988731112534430e92b30d5a0e5c1ca82e107a20ce41fb83ad17960e846ad48098bb64e7c5e5480585ce3d245528f4315463b8c2ec93fb03f628145f5977b26de16846fb8dd3117a22fc4608763039621cc41093651136563c9cf938f0f36034c0c2872b0d5e1294253849f28be40142d58f1d07260e0c2bb83d104da116422d958b0596360a3f5ce450a92179c6ff876303964dc41f093ef2f460464090815b02ae1eb63d683b08fc322b42f847dfa6de22f4454948d1c791f760cd951a8f5b072c2f387630b2e0f843429445072e0b7c1a5954325de013c23f478b917e0c2239ec31f27151cc673f8ed92c162f7a32fce4b063f1f0c0e4875f090e0c7c32f81db1bf6280c1f3984b0dbe391c3988ba70bce15240e58597086e4dbc45e88a929fe4dbc45f882103961cf43b4d60b1bcd1cf67318edb279a0484a86473bac1637a2398cba11c0a582c6f0465f8a921d7c2f3874f1bf6072c1f399ab2f46165c3b583930eea197c03592b3068a646c340935508961bdcc2546f9837e08dccc8431f890e37ec3c6820507ca0f3c3af93af0a92179c0e5937127de4a1430d8597023204840a986fd24d64ac44d6869b063e0d2c977826f25661daa35fc4fb00251916207927a89330e846a544878022390219dc0111c7d07262bd801103921f2c24b87c305ce121c24c833b037e08dc9c28dff0ec6667c2acd81d288d0cee24b82e70a6a392c19d936f06122f2c5fb8429a64e251c9d3433b917e4d9421493ab0e560cec2ac818b175510a60c28cdb0b9e262441093650676084ca02939f0e56034c77690b92fd61e6c214828505e658646dd4499890e173c4c485490a6a179cc90874f034a65cc0c293a712c612643b181cb2a0e1dd4342866d0e224acc1cb839507a20ce41a283750c3a) (ReplayFast.packedGroup 6 0x399c275c5a126de64940c5839d11923d94a16888931f50ede3b183f30e9e075ca2f83092f2623241e88889076e0fe2273cbc10c5e3accc9385da89570fcc1278b2b159a2c94b058763163a075c3a78af30fb2517c1d08b33015e156a247c14b036605cc725431f8ec60fcc0eb8d89065a1a620b9c0710ea61f0c18f8b111c1607ec3af81bf05ce076c5478dfb07ce4cdcc25876b02e60a4424791791c610c7e1f9831f1b85123e2a485e7037e165c32d97a305ce26242e784030dfa187427b874311fe06845264403a646496a173c74f03460b9ccbb43e5ac721dd218fc5490bce1d7c0e5859707ce093cc9d8233265213dc7d142e7b2e658ea0d9c14b00e2004458681b303930b9c7a18ee301b61454cc785f0836700440388b0d06761f0c29880db309e22fc410958f1dbd052e03880110366052c2f385490f0e08142e885c90902596c20793c3030a1ef40e481bf05b6123c1f287bd0f0e100c2e887cb063e1422247c2050bce0aac59243e581b648ac4128212863f152410285e7156a3cc44c4802b09ea165a16dc7bd1c950aae3b184ea8393596c9e1804d0bce15243c382050ba2172418f84030f7a0fcc12797bd19b6069c9b894a1002e3edc095802b091e165c3b08771276a0a842b386470556537c16d8d4e8297004403881b303920f940a584e70af6145406d81bf309e65e445f88c9030a208443e93651022508c2d385a90956103c2b6872b0f323b040a4c3e1029115ee27381bf029607242a485e7168e2c9449d893d168a1d043b183e127de22f445f8597020e51141cb88a9221a10dc1a6925d291a2bfc59d962909ee13bc959850f8d0a1c62273c14b03920fcc12793710e7a2c920a5c1c909ce1eb408387910f0a06fc2a482050bce0fcc2bd876307c266acbd18597288a0e5c033834b069a49741188f330296048c959802701360684825414b8a9249741188597086e041c1f98f2b2a86143ca2f814b09ca1d2c6e385b10b66158c30e86bb05da3fd4b4386ac8af715245318ec114c23acc4c485cf04ce13d475b85970a1e15ea3d6d3ef1bfd1e460df8549040a179c59b8b25127624f43b183e1288a0e5c1a6925d04611e160e4938a8a134fbc6fd44e783920fcc12793710a4e4e2a1f2c1b30392152410285e707e62ac45578ebf0ec6072c9b883e127de165c1278067288a0f3e1cb834b24ba4acc311874b24ca00ac2b18ff503da1424aa142318a9226242e79265317107262a485e707e61d7c8e387c3275e041c36f8753039237ec0e593710b2e093c27b92b109ce1daccbc92b3030a3fd20e4c7530ebe4ebc36f878d040a0f941e783f3238e041c3e185490bce1e140df8a8f0b2e10dc27b92b10cb607241188b348f0b0fcc3e18f868ea71f0c7234741927a24ec2f785f10b3e140c2838b3329962cea39ec0db309e65e445f8185104221f49b294230b4e16a4915840f0ada1cac3a787991d22062c5fb457b886e1392293c7c31bfd13962f888bd09ca22fa27ac761276a4994a5b44e5915213a427244f18f86392a273cb390a0e1f8427344e98a92169c24087850b91099e9f4879124ca4ed4be242319e52592428784e88393173ca3b41b383661ef47224149af9e05220d9cc21161a13c471680db036608142f383f31e7e3d1c5f3851532f21d7c8e3878d275e0614ae284f51f1257f482541b398420fcc0e8824f09e23d1c2f3875f07ca1e3411893ae80e3179c00881c900e21f4c3e6823f04ce06cc2bd8dfb0ec6072c29393850fbe2fca2bdc01100e214de3e98e408367099c2bd823f0f9a1f4c72085370b9637ec3b185df0a4e29bc0d9839d1d19177e3a7946b0c6e4ec2293c5e70a4e08fc29b85490396550c70585dd87aa615c43997af1205099e3e996131bf506ce2ae818b1d1901c60e485e7002201c40d982670bba1d1c9e1965b030a1024026873d0e8219943a981bf105e08dc0cd93850fbe28e42ef8981004e0f44a5f83f7284212523a9d3c3030a1d04332826717351d06b2d840904ce1ea42f383f3174a06fc11b93850fbe294c1f489808e7b596c20493c3030a099c9eb8491177a2edc332c3d50efe42022eec07104ce179c2ee8665037e20bc11b93850fbe1cf43a08e9d14be177c14a4741837e08dc9c296450ef20e6451d8a392872177c1e882608e7b179c0df8237270a1f7c11b87a907e60534c7b4665975201c45d282670b35177603882670df22e945d4859b97360e663bc83d51eb26444cc68e73122d099e13383992786596c02682050f0e100c0df8237297e066c9c296c3004d0e66133831f040a179c3a083e11731099e1cc859b0bba06fc41782371c46099c995938500260f442ef82610ef237f22efd447144227222eec7a90bbe2e622cdc6f926f22e621ccc3991c462e921cccbbd046e492499541b3802207240d981d100e20e649b788bf104217742e8874727861d4c0c2939f0b36072c24895f5318e0f449d0839d1bb9166e9b788bf1042166c9e145dd87324dbc45f936500e215243d485e707e61774314876303961994311872b266629bc9d0839d1bd1199695986e327420e7433246e387a20e5a314c6292c1637b2314ce531446287c7368e5a8bbb0e6403885490f5204cc2f383f306b61d3c2ee87630396188c9598397072a0f44c2493a107424c4a2eec399026661246f644958b6a07cca07439980e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4c2c98481852796389a145c7d3162105ce01587d3090d05360c587ec8293179c3e28205029a15242e58173037e08eca1a98c927e61b743e981f90292048c27684ef2e7e148407e893924e2156446f876f2b66373494b832282931f4c36e98f30b961f4c9f985490026638414594e531da05249578283088a42c418e95b28517638400986dd0b961f4c9f98549075214fc4c484f524e2550c033844b1f9e04ac3248655227a02cc8ac915d226e1a5c174884f0fc6222c83680ab05460a2a0fcc1a31fd507763e98e4c82e71f4c0b941b9b0fa48c20b9c14d1ee221b42e585490bce37ec3b181cb07c25e8c0e498c72bea1d2c932925d072d05360a694371bed05363e98b0d029a37ec2f99370829b2f9c6fd937903563a140c5839d324a445a0a5c7c51c9d0526295841d274e1d0c3b99813046100ae0388011029600ac0a4814d03724f0c0c2866502e506e60a68b0d0a62036cc2788bf1042563c0b9c7cb1c1505363e58e46829300ac0a580710bce00440a48549029a05cc0ee81b9037e07e45378e0d0cca06140f6806f1bfa1d8c2cb84370efe6444ac78665030a07ec8bc82951bd238cc1af932712c2211c1e38e29081e051443b859f29dd07e60e887a907e60e646f681f907a22424822872b065a188c69541f99bda1d8c1db8e050a921ea41f998c7072e4acc311872b261e4ccc993890f1ec2380a0dcc1b9039607e453782ab0e762ea2155cbc91cca64949bf41f98ef20edc0fc81fb07aa0e6484a960b26de363c18288be83f327bc4f68b9b1bba381427998650b9e0f4439595f5318d07760ee81d116260e645824173829207e415581d11aa665cc0b98dfc855705240fc874f0a921ea42f383f3049e0aac3b181cb33564ec431187d92a0e19e4388866d2566517c1cb8395015e0f441a2861d0d1a0b6c17381fb0cca45e40c299211c650b9e5e48d5907424e0216dc3f30f520aac31183b70b36242482298c51a5e0cb4195875b0eb241c44e289c321590aae6fe859b1bda27944f48e6c83f305240ee8d53160507760ee8b2930922b2a0eecb053092166a0dcc629177e0e645db4173876e0e6474b414d802201c40a5802b029205340b981bf161e39241f98a6d0f5237e43b18e0903f637945e1888107f20fdcb9681b90c4505ce0a68a6d1bca2e941ce818b0ab905360b981bf029905ce3a78a6d0a921ea42f383f302e62e943b181cb2762188c2cb87d90cc61a0c9598437072a0ce42d18ee5167e5cb442341b98e561f6c1af887a829b354ccb982e7029a2c8c74d8ebd1d5e1d5c0fd81b9293d06ce3a7991882e72ef40fc85ff177905265868e3f0a6245e40fd8e06805701c4008802b0f0e06cc0df81490a9217440b981c9840a179c15541498366052458641b387e6093c9b881738f9637ea015c20502961ea403885e700220fcc0b98549036607240df802b14b637f43b183e127de66ac1c9859700ce0f3a015c02b303a279a015c1dd076e04240df8549040a1ea42f383f305b637cc3b183e127de165c1cb925d257a188c395874b26664994487802b2746158c4768e20876f613c2129979117e103c0c29365300215b216dc5cf021226240df8549040a179c27a83b70b2e0f8416d93ee876f173c4c48549040a179c13384f50b2e10dc1db8df1274e11043a18230876f173c2f3851711da22fc464882126ca2224999872b1bea4eac27281853202084a0eec1bf0a9208143d485e707e60774581876307c24fbccd58597072e497495e86230e561d2c9999265121e00ac9d185630bde5c9c2cf8b0885b70e5c015925d24c90776c0e892e839301c41f9824f26e237f403883f3049e4dc40a58011036605cc3bc8b0317324dbc0e488bd1bb64decca381b12a7e15f20e4d3710f520fcc2d0936f1182206c4f289e909e60f4491781b10e7234a403b83a103b906ce0b981b312aa39243c08b0f037e152410287a90bce0fcc6fc876307c24fbc1c98597072e041c1a6925d257a08c4311872b0e964ccc932890f0056203c2b195092e4e38bc03785131c4906ce1f9824f26e237e20b9cb0d02e605260df8e3f0a62036c28a984f117e2324410881132f206140a48df682e70fcc12793711bed052e03885e70022052c0b981b30f7a07240df82db2cb6103c9e18185076e109422c939f104222fc47687cb1e6260a47924459acb6103c3a385491d3e3b643b198290b2e1dd476984370cc6167c28b88ed113a11621dbc7cb1689072616d81c907e6093c3de93c32cb6013420784090e8e17442a485e7076e1d8c0e584910b2e57ccbde984d084a08b4398802b30fa2624bf443b78f7a4f0c0c288090fd62084c14878a83931ef49e18185165655bc56641b3961a1ef40e44173829601c40d98173091e0edc2738b1509d207ec8bc85091bd6219c71a855b1b1a13dc39587db305606142cf93271add13de9d593a7030a13dc6b7455b87e6188c3958e510fb660ac0c2859f264e38aa284cec11d66142439587db305606142cf93271d5914269d593a7030a3ab427bcb53273d13a60a581b302e6383a273cd5332ee65cc592840f1d66109606d984f22f222fc2d3887d24550ede038814b036605cc24784ab07e6093c39e938b09ce0edc27b842517ee582c748442589ee07ec39e87310b9e3f0c2f3877d175617649b78425117a22fc39585ab1042125427444f79796) (ReplayFast.packedGroup 6 0xf1a277c16704fe086c27785270a6f14dcc8a8dfc8a6f1ca4c688e488a4f1a143ba872b209a37f2277c52702cd0f1e1eb82ab0eae0f5c0fa8ebd2792527a13fc011005600c40b3821b078e0de466084ef0ec613a40e181d10f860fcc13f83ed07d614dc2ac91f084ff1d8c27481c30a9214fc2ac855b198a070c290876309d260742a489090e5625d43ba945f0cda1c2c38892650c3a15741dc82ed072a09fc9598fb506ca322a2aec6ad305a16c4a2d93a88ab71d8c1cb902d256515662a483d1072e322495985ad1f6a57e4141453f838614843b184e9303a0fcc04f86230d0a63f416f82dd0e561d0c2b2819b03420a1414982910c3a58a4adb87bf2aca4b84013926509260bb406886ad02361b7c29f89091a0634244928d0e8a7f32e465d8925197914de29b839919aa0e6c64e4537991e0e6c66545218026178ccd544ef8f86331a274c74b30410f1e0158cb2871b14d45c843798f8613a427783c706f20e34c8a83d7325e291c5c4941117650e361bc81f5071a2ed45c5839b2f3a0e34b91437986f214845d88b8717de0e6cc68452187ae15e4c6898511d110f1e1f986230e560f1c0fa8379209a0f5c5f78e890a1306d41ce933a86f35c141bc44ef87e6092c28484ef16ca1484824839d191514869b788bf104222f445485a11962062cca393cd285a084c2c085a700de034c0b797a10a5214e467e807d192d13be3e184ee8a271414a5e45098f8613a41f986230e5613bc27b8cc509cf4ccc48793a309cd13de5bc8cd730ca348a277ccd116e634740c5839d11621572274ccb305370a6c4868bc1036a651c72e43799d1661445f8429bae122ef4c288e58843700ac01881670f860fcc1d5874f05361d8c6a993b10c46517c12586790e2e0de40b6816f020e034c277818509d252b410d96151059086e0fa94b11de6086a274c3f304961d8ca2f84e9093113be3a7992129ea15b2274c213104222fc273d36f16c913965bc8c9f0922341224ccb7319fe326c248c07d074241aa1bcc54926024c5a14dc0310e9e059c14d81a332e665dca40836d81421a0ca848378853700ac0b387c306da32cc247829b177d123ec8a8dfe86db00ac01881670f863394173c3f305ce123c3ab81d706d9123eb8481f5319e0b9a1b6c49917790b9e75e8ebf177a1de4c96416787e61f64015803102ce0b9c7238cc30bca1d7c6fd81af303a10940e181f50a9211ac0c298fd25660e5c1ca83d1067220ac1fb836d1b160e6c746436d83ea379c1cd836d10f6355a235d5291932382a22cc1a112c91116395904d1c9510962a48af703861d7c2f283e32e560e4c1cb861b069a01ac959809f2876068497083d387a6158c91d43d38ebe0e5c2a485e5256658fc37b81b685cf0fcc17387d8878f0f1c1e7cba9325e06d4ca38e90878f64545d5838d836a504cca3973285cf059c0158e47060a0b9a19dc1b52826651cba04305974e06d4ca38de685cf391c1738cf119a6582c5ba42e787e6092c6698b7503160e74ca385a126de50b42c088bd117e37ec03788a910425cac9e682130b4e034cbd096f91a190b6e2e793ab2be657d40bc98c682cf00c40b38d531bf5059e1f981670fb10a6ec978ec082cf00ac723803119860a6c0b38ba90b4a504a0b3c031002200ac7238dfb0e9e4ec4661829b0ebe0fcc1258167178e0f4c64c8f592b1e4e7c2f785f101a606142cf850302de15b42398bd682cf07d42d081b526de504c6dc94af117e0f44a6887bb020e2084c4895290422061406993ab0ada102431c96390dee059c237853a853737ec043c74f010d0a5665d992725b9021e9d8834107c63f64b95838f3122073432e829b059e0e0c0d290730b6a5efc9704071933608c465d403180560044018808700e20a5465f42abaa520a2e997882105150a563e18d26851715d4a5341f987e6092c3e181f905166454c978be885172fac0a48e8683f306ac6678f7916e101c67418a9915363d04688807102e707d4c68904d0bfa0db49e44087802200c40158dfb067605cc6898087036a504cca383d31cbd05ce7a28dfb02e6070c29887631a2664547a383e3266e18041cb834b069a62f40fc818503ce06b4a94804d104222fc2f885030a0e3c6c79a8243887e11e20fccdcb03d905ce0b98d1283bb062ca9441739d0a2f9c0a4c1b5328d00c601580111bee121c0a4803102e61f0c0ee8d151dc250ac7a441dd83a20774c8a8ee307a60e347ac8f1d0b3e17ba0eecced0732345a0b9c031029205cc68a8ee103ba2fa20b9c173322a1f0c7718beb03bb0f4ca094173936626d46768b711cda1f0c68b4031829234447a08edd07a605cc3e18f431aa200c4c9f417387a62a6454d95bf106224742fe8070829337dc3e181491a4e32fa0a4c3410ec60eac1f98d111e822a6c54c8f4303ea642c48985fd07ae245c48d8821267e083ca198219030a2f940d88243000e4f12043cbe71c86070c703853119324e7c1e98f59030a17c40438f1a80e31f0c7a1402b80561f34015807100220fcc0a48173047614dc3e281dd07d237fc4bc915283bb08ec0df85cb27e61b740fc85490bce1d8ccd2981d268a5184938819b11d211acaa198d327260e520b9c02b03ba00ac0b9801100e21f4c0a4828b0a92179c6fd87630396052c70583d50bba5e6495988811032245c1fb949f174e0e742c18de70e9e)) (q (ReplayFast.packedGroup 6 0xdc04141f98ec253320ebd58d31ae04ec82c4123804e048c47f41bb89ba28720b9c347290d059e0d28964829b14b406d98ee829714d494a4149a746592206dc48d264e1074296819b3115021e24185128057192ca5d401180221f4c008802b090e330c043872b0e8e052c8268e4c810f37ec3b184870022036c0e192711aa6172c2a485e100560fcc9858dcd0f8a1dd40d0819b0c6e119c32a84310d16599404397e306ae1c9c1f69163255206dcc5a973f2c4601b206dc02b0022121c66180db0e561d3c3a3814b03ea0f5c826814917e5036e661930b0f8a06143e68e4f01b639320a4c5091d19036e1eb81f5041e240440f895d12be4dec2fe40af839a0a441ca408795f260740e1876312ea08c497092a905220eec1ca4031a5c208c2008c0310f9600c401580111c824f0c0c287bd1c8e330cbd882aa80ef49b4c814071a76a197a018c02b00220fcc018824d02ce021c0388077015e1f0c06d8149029a0f3c9a2818507e636a441088bf0bde15d499783d71ca105360fa87c30ec60fcc1269915029a070c9a28da9030a207c410812f110222fc2f785f12c9223b42ba932f042e0f4409f83fd02e66374b338e81073635fa0b9cd991c550536c8a8deb09d62eaa0a4c02b198a00ac008803102ce021c03880db00ee02bc3e185490ec60fcc1268149038605340b98779196232241cd8fc104c24acc371417399ae327c1cd832d228105360a49345030a0fcc3118d990e56526445f89170bde23b42b98d051972527a0a4c149029a0edc0b984eb16de2d8c824832d07fa2204443936527464ccc476872b244905ce6458b6720920cb4462936e829b335c5bc814d193d05261f986230e56139c27b40db80e201dc3e183f3049a2b7c17380db03ae2d1c9a28da907ae061414540db8ec60fccc8a8149159a070c9a28da9030a208c4108869117e17bc2ba859f265e2ccc1e88d9928be0e4c579872b25c902be03b807107e60934586853132f206149a281f880ef01c466087c300ee39240578e4b2662244c1968d40815f0fcc222862280ef2d0449a8937163205cc59f40718ec60fcc12680db00e201dc3a780bd2762517c3e186850e2e02bc0dd81d704fe2e245ec832d00f641a213fd92f036a363479383a10bd5075e5a3992f159506ee05e874f03ea645418488bd117e04bc41095290422061406999210ada0f1c94b94b10706041c1a08fad095501de0fa821a80e3036c3b183f3049a1f0c65f874f017a075ca2f80af09ca06ec0388b77193a4d9c03b906a80e31d3c9d8870b0e2e13e43368b65076e1d3c1d5936f117e208424a82950e9e25d403841bb815e2afc56d849115c5036e1f9824d04fe1d8c1f987c301b63d0459f8f4b0e9e02f40eb83d728be2fbc6c38f21036a0e8419683fa81b71f0c3b182db060a02f406d895912ae06ec5f840db87e61d8c0eb831f311a6344c8581850742036cc908d74860b2a6c54c81bb1e850b6e1f98b0d168202f40eb98d1158e0e84577427f8ec60fcc688874f017a1f0ca2f8623015e1262043c167005600c400880871c8e0fcc3ec83f3049a330c0fa821b05b609fc1829345030a11aa182cca906762e6a13fc5490bca1d8c13f830485b70fcc16d83991b523264593439986762b0a16dc5490bca1d8c16d827fa68a5184894827e85b72b0c0a48b0085370b6c683427f8342179457c981d03861d8c1f1972b25c24cdc30d834d07a5021e0b3802b0062004472383f3049a1f6466181f5043602f4043827f1952382a13fc08703ea2b0cc7c8b048437086c5864167806200ac00881671bf60a6c13f87c3091e37f21bcc72b26850b9e58e991516350a6e13f8ebd0f863afc72c9331164509fe13f8cc119c607443e18ae11356339c4d38ce907320edc66c8cdf053622f445f88a910424d94999872b27564e9c85c8495030a33742079657041e084c28b8ce10b4e52f409a973c853723b4b248cdd19c21a0c20e88f284ff37ec13f87c3053509fe6fd8ce50f862da46648ce719d26194395837882cf00ac1f98031049a00446fd8167017a2c346718eb903ea086a0b3c16707ca09fc48687a905cd0f960b38ce30e9e339c1bccce30f5233945b4936f135626a44d289a715c222fc27983b71042175c66f8495274e42e4b2b8cdd081e420c670416782ce0de43e1848f1d810f1e566917917bd0de63e18ebe84ff07d45868eb9043745e429841678f8633a205ec74f034665cccbb81f12a420f92018c02b07e600c40b387c304360de413f83c709e20fac05e8a47322a0f5c1fb8de9073634da1f5c3eb1bca3924c68839b13a627540b943eb8ec613a40e18521303a07d43e183f307d6027c311868505be63f416e8743030a066c0d0901105260a44b14861d24ca009c1768493041e1ab440f86df0f6113c61bc87c307e613c405e81c303ea1524293882b07ee37ac1cd8d3886db070c290981d268a0db40f697e1012a02240ae815727be4b8417592a301a21234a4845378ec613a44ba877528be19b4385871124ca1874176855c8a4f1d8c1e89733072e34e4959839b203d13be6b98fb4817b1d8c27481c30a4260740fa83eb013e188c34282df31fa0b743a181850336068480882930522187410780272aca4b84176881f1042124c09788bf01a217bc08380bc878f09fc015816704360de43e184ef1bfe14dc2ca98fd030a) (q (ReplayFast.packedGroup 6 0x26b63e389ac936304249aa49ad8f8613c24d5d46921711916231864503b10376c27924f309e145445f887d01b921e61958878935300446f7419f8386067c04e81ec934f1df40fd85aa934b2d441ce8c4893471de43bf8c6493431d8c0e18394933f0044583432f80220cba4cdcf110022320a4ccccfb002230124cbd507209e03aa3d7c7af0ef21dfc74e498b93a20e524c2c7710cbd26060cc951a8f931f5c3e484f092ff004461a497999ee00445ff4965965a004456a495f975a134a086c1f5021a085c1e8956692bb1f4c4acc7d709e1255e306860f0f2525560088c3a92930044621406d80da04c24a1c13f028a415a0a1c143214925061eb8bfa927b0044604493b802230e249bc4572d320e6a492c3152515136e45c84db025521d643a8924926b1a8418a864124b10eee01783ba925b24b44c5493182a26222493cf191e3e3cb42828f36924b484484d8455241124864928921124d24be18090c8925b004453e46bf838a621a205c40b081a1afa492c925214d249e870813923a52466350891911c1249685f813f219110be23980430d1610bcb2e86549243051409b90e8923b030c9ee491b9fba40341858f8292331e1c8014007800e403248bd0ab218e15548684915855a0ac48fb480f901e422485f814323a5244e1d4835690f70b3c43d490b82a6242a43dc87b2d49243618996aa9217019411396e28fd71fac8ea91c305964222435c22730451e463c8886b2111241616784750082583a480d2352a4d21ee1d3806b10f523ee125915a91e7010402f810b313e02aa005c00b3085202617e82f6890f202424348efa1da0c0c86f48e982ba570a471d2cd2f29237e06183132af5236631584a10d6d21ae43591d28fdb1fb48a148d188aa6524c1f48c588ae1b8245bcb0700222b4a278c4f1188522d602e92da91670104b3d48b182ba456a07dc2fd01f522be2da997a8103015c04046e580821b9423a854301561bc4b36489d8b664b2244cc5b52a3d223e0df8234911735940088c1a910f09342f04883896e4bca43fce190022310243dc06922d521de541901c8553194437f86fb13f21a94a6088fa854f0a9ccb29196854f0a9c154916522ed0a9e83b82a7212521d643a920b08ae426243ac44f08a24272436c86d22ea0d7c881486d86ba0da488942c38586460c83b82cb22ed0b0e16182bf05824272161c2c323ed121e24390be90d704f4870486983ca165a433c015001a02b2418d2971ef6205a407c831101d2196c3f8d3485eb0bf417a4329afa20ca469648638bce64ca423d4a1046920c60a38141219120b6391999890572ba435392eb32a91e463c8909b027e418a412c2d70cba57923f6c7ed21b1208e1e1872706b1206638f83bf0bd5042e02096bc81d7498c1ca40e782162fea001c0e7000603aa408c303240902060148080800f001c7c1422b819208aa407d05d028a426a404c80920ba04dc83148098276050485341bb8d1e06ea402d043205e15547d347fd909643c23f6c13b20d91fae3f5909d058a47da3f5c2c9058e424a3f2c30d242d0c7e18f915a8fc3576412847db92725aaa3d8d02126065d3c10292d08f5b1134218473d88aa1cf23c8c147027643a2093c133024d1e3e3278a0b2d351e2e12e926530b11e160b0915a8f034a3c394428f80aa04f408940018c9a199c46b88d9256e223c1478001082d1db6be58ffe85a30b44c54475786264c92378c05b0de11b9623a86e48ea7089c4f84747827e59ac19992bf2cd1136e26d86e68dcb1c34372474180ca3f3a39ec02f0c4a2a5cae58ffe8e7700f40af96908e73193433387319176624a394c13b0665038e05a80e28dfb00d40a284a32a9a03aa071c13901c51bde01a98d5082d0e6601a830f094e0e6494880ea8de3056405546e58ca20b4ca1e40e3889e128c31280e28dc718fca7a40e1816a04d407046998cae50f2332cb3d1b0a3c2a32fc7612bc9192695b92a48c5f18947ff462998a6316c6284601986e30d41ea8c4682172b4c0858c3c8bff4bac96845fd8c42652a2f5c6a90f25069e0d3984d2da51786ca6915a8bbb0c2c89745db834e498ccba45d79f6a4aca2e5c23d26e11696a3c91a48b4746141ae91ea8b3b0da48fc459ba7ce260a0a6c4590299160e3eb8de48af757d4af981c7318d15e6970802724ca5a9a2b3c0f728910f9693283e48abb06140c693ab16a91396cc284e48ab7034c86a4559b32664aa29fd4d7023a02b2293c0111c2d144e0088e1c8a1316747e444f78ece0d34a2244f18022386a275c3df3122179c83e44e78022377a272c4e500223862272c7d700221f4c70d44df80222e72255d1c3061645da24cc76d1b891256138931a89270b3c38c44918026048492589ce891f06641a19486890f422409a90e088d71a5c02b864f051e5eac372444585fa0bfc180912f2ab242ca080c1010b9e582221dd5490649106613682d6880f4eac94b43fd8e1e05a21fdc0f72ed90fdebb1816c87d736b426743e5ab260f2a1e9c03d14c90f3e024986e878f13e47fe414b81de052a1ddc62508310eae1ba9122873700b47d54399894e3f921c9c78f21b50e0e0a8897e86771c1c3fe431f82ae28aa184c02f144d0c165aa8c6a85cf0124cab42db8de21bb437a80130c39043e08789b6852b0c9426f428b880e10ea13fc60f31790986151968a8107) (ReplayFast.packedGroup 6 0x4eac22c8e6a8b5317c445f882103f608e410788c11136004438e821b032639c4734982b13ae1554a26453f847213c2292c1fb0472004427b821b0326377a290c25f283511b63b8846c8a1346b419244f7841e4d7c10d41878472061a05cc0b91d4d137e0088a42893b06fc11b93850bce1f7c57c871a89230104bae4239b32601cc11c84008877618c95a804b13bd109e3b0945c80ef0424b274073802201dc6f785e900e601dc1279371084e1244008843a892301dc26f442780ee12721f3c10907c901de3e787d500ee39321eec5a92ea506e6175916080ef148421383dd07ce4dbc45f882100e601dc27b818b30ca142457a99790e562d540dc810913fa365c2488df289ef1f5429244918a920f7410285e703961d8c1cb84f713924974248452580ee379a290c7d500e62c42248cdbf07c9109e3ea83e700ee109a1f3c7d5174d06e62e781b9004657ca0dcc549040a173c4c489632be6071413381b884c327241cb407384c214849f7812100ee01cc0ed94e307ce072c3e1861b24d643ca212ca0f17b901ce0398261892226a2039c1cb0922109403b85e700e614849f79371020e04840ab84e70f961d8c9b788bf104222f445485e90022387470a850930ca4f3470b872b0b4e188cb318d2d139209847084521892201cc008843b0922127603b84e680e700442488b9c803314a40398593038a0062039c121270a01ca248c7d5084b109427842438a4a090a21dd60b1c01109e3b48e0a884b10942e58dfa884b2e9c877936f117e208403b8ddb27da37b203bc07726f210944d4423182ae093a03bc42500ee26a206ad297087501de11887cb084a179c00881cb00ee035470040778ec61524b2d89b5084e18e403b40d581aa1ef451184250e92004470f80111c2e1dfc9b788bf0cd620840fd85d90022151c1068a29113e034c207849d29d6384a118c4250022288c70080d5084a004470e81fb26de22fc9b288bd10e616843be9777271e276c069872b0f36061435790050701084e07b8a1081ab03543e1852081bf124449940d58a421f2c29f8521002210946ca8a2301aa004470e874f26de22fc008910d021227d41188e1281ab288c9b788bf002210946ca89b700221094511853f26f23aa40c68011084a36549b788bf1042148410980df1c264dbc45f93650cd620842f4801101aa4f4c70e40d5831a084c0088d950d5e0c3c06a824f2285177e2cf89e28a7f288c00884251b2a4dbc45f88210a7e2294700453f9446148400884251b2a240c342853f0bbe26d43964903884a00446ca8a2312061cb6700936f117e208400881fb22121cb410799271d45240e21280111b2a288c9b788bd10e614842f381cb0ec6177c2a489c9278a0e5c19c83d11c0200444818e1c8bbf4dbc45f93650cd620842f480110e5a3b2c7648ec52e1a56ec9e98ec30d5e279c06a824e8a43109427844278e924c243b195070ba2596c29089b50bbe109c33a8783135d288e21284de944304249f84345868a46ba2adc60504f212163628c2a881b10349c744258faa1212206c3b50e56061419c8380876b07ecac7877d0f36156c1da40db881a036a0d7c1af08490d4e3258352943f102caf449a580222692194c2fd0651038601480e08e7b0b2439e4a1d8c423ffa50dcc0b00150f4e0ae83d292f32d544bc410b859a042a371c4cb0dc50a3693e828c84cf178c13341c98396072227ac58709e9107ec01841e8c371d8430d460786b6181a22cc35b1ea5036e22c80da884b607421247df83861f7a38dd81d0e35285e15b92ba942b4494b5247f98b1a3fc213fc76104fd100e3fc840294270ac485b480b87260e8c3ba47e98fd2202a508cd790649283e2838be0890b2e9c2428dfa93df06140c683870e9e2d52242c5e707be072c9bc8763072e382c24285a10ec6247c4ed8b55030a26d44e482cf070d1216395874f090a2d524e1c5990b422d6a4d9c3d713dd269e38e823703f606fc2f788bf1042083c0c281ea914b07ec884820f283a26ca396d10913651a46244851f2eb6574c5d6453f971e1cac3a789c2893f1b2407b853511310a2e752801118ad08c62a482050bce173c4c484f507261dd43368230845f1b241fd85670a6a14fa0c4c1c326ed035e26492fe81ab06345148213081e08ba004c1fb150a2a242ec87631aa63c242a38599266a275c33186850d06359c77c88ed0a2e01ec45e88bf11822e544d388211136035406b820f22d2229423081890d2210f400440b983f602e4cb98b2122f23a8a05cc1fb0bb2086c38e8547245a60ac4ed88bd117e23043968733030a15544d3882126ca226c0f6821127a61dec0378b21147a3a8405c849f0a2e0a2c22d445f83f617645a587631aa6086c2a38599245a60ac4ed89d7117a22fc460872b0e5a1ccc0c285550cc61a0c4d3882126ca226ca1d981f04224f4c3bd806f01a602e424f83711dde29e4145845e941b025c6ec4a0b8e061c62504c907204e243a4f3c2fd13cd281648f8b64940716d49be49ef948e0fe24f6cf130022321a4f4c5131889279e8e4994c93cb07d49b788bf10424fdca948185324214c22aec72b0ab9278e0c289dbb0e217ba38ec5990e39275e3ba872b3055275612e957711fd274e63197c119e127262a492b2938b04241d149c3a6de121445f89b79e0e443429849b58e9e4ec24d9d4310a61)))) (q (q (ReplayFast.packedGroup 6 0x7ec8bc942b1c6908363ea818d017237ec3ea942b041a086c5fa8b450fce090479285df2689086eb058e8e841b50ac3be81fb00e61d3c6a989b517ea16849b7977713b622f445f80d3030a27bc43993650ada0e04027879b29c21abc802928a81731f5405c418d8faa063470541cda2560d7c896418d841a06340e6420d839a01cca1484290392167c3e38e2a839b002465a8009198a01cc00484290392167c3ea8d00839360ac1bc89da836b0c3c8e941938e562b92089d37b0b3e1de40fa85d90b0215dc2bf8439087a52bc2d587ab016a044c34a87e883133ed42eb9191277504364ad936e8167005c46640738f9e0142009cb551efa004a028cb5500263e4c5aa80131efa061a009c7d51bce1f540598013021a37ea009c0131bd201440098ddc80a30144a158013031101460098b550b3201442f788bf26ca208405980090326276c3be8f732b1e06143cd8ca301a61abc66481c30ec607b452789d6802701cc706807300260636a1587c71ca101ce00980b300e637b4a1581c880e72d5402887c700e606340bb8af903861d8c0fa85990bde22fc335821b26ca22f49bd812f0bb2383c3bc854b12fa0f449f18345072e06d40c2930f06ea5f1c47a93b101a6381432b8a10836b4f8c1a1817715f2070c0f693e100be1cac1bb977d0f2e126c3578e05064a36ac7b1418d8b3217bc45f88211306364a039c1c30ec62d542cc85ef117e4d9441088bd10e658f44ed872b030a275c1c0838703da0ce41da8f5c8027002466287d500a22d542cc85ef117e2084039800919422d542cc85ef117e4d9441088bd10e600240098cb4816702cc0da8b550b3217a400480510266092491698e5031a2e620dacb550b320144059922d031a1f1c5d5942b17350636460881b117e208445e812f03ea06340da94b131c60832059c0b30bd200240288133049263940048cb281672d540048a05196901ce0048f7319e101463e78b5500e607d405980511ba22c4a028c0b300a22c020c4c7c71bd5037e07980ed1eee5592059c07316aa3e4c05980511bb502ce3e78b5500e6014406d922d117e5cd4bc340738f9e2d54028818700123df465840518faa2d5403980b301be16649168051160504361ed8188816702e40398b5501661664916805111a902ce05c8073021a2d5491688bd048202cc5aa8599245a01440e4c7c71bfd02ce9bd812f03ea02cc2a5410d96aa02e491680730b3201445aa922d117e2084be08b9880a322fc335821b117a04bc3e3834107b651bc3b183c5021a01449bb8107156e07344e78ad1053a18340e492588437097c12c805083930bac869419fb0c622cc0f840738faa01ca0c9c00919963df4679418780123312039c7c700e505261b590f481bf002456f40db84823ba4c1b981d317e1d8c9a2801d001e00940be80eb04fe0a72039ce0b00e6036c5a28b55048248b445f8821149637ea06dd42b0173002466140b387a21002039cb5500e6247c5fa891f001250ac5ba407396aa48b445f88210012274c5e34013881a276a004c0130472004429f87c3150e002200cc6110c2e1bec27c40098f960022009c0190f96004a00cc7a9047200444fa800880271ea411c80111502002411c87cb09e1002611c80111c3e037c06d8187047200440048013003201cc70e8239040a00440849657076e384a039c2390a4d006611c80b88027002406f813301b6061c11c80730bd2004405c8e170166152400981bf0bce1d8c1f084e9072e272492e95430c46499400c97268173154405c40df8472004470f80110472037c06d8073029208dc5834149829201cc11c80110a4e2c1c0df952e829308e40088e1d0b3208e400895751bbd036e0049379016502e60088e171bbe3df470e40198ac60722004c0110472380411c8073002228fc0a480190172002429f81fb047201cc0df85e722f21524213801109be3a8c29685cf083a4e9c06d874307d5052629f87cb03f602e411c917900e600242f380190a9206fcb98801115f214fc3b1966728be1cac3a181491dfa36b40a6414983f645e40088429271e3bec0a4890e803301cc11c8011147e0064059c2391351006629f80b30f96002400c853f03f608e400884f70436064c2cc8e710d061d8c4eb40b380e600242f38af90a7e006405c848f033e02cc3e5801104723872059c1fb0bb21df48bc84f7043606142a38599245a438cc1588bd117e009c395873310e620849b280b307023dcc3cd877b2b0d002611c8019093a00244cf84590b3e23b445f8821273e06149e1801103f645e475193ab0e5660ac753445980223a82004c4590a7e1d8c3e585cb03f600248bc80190a2e23b4c6085a888b3004403982390012006429f81bf162e25943b1859f0f962cbcc1589db0e56061422c81ec893b002400c852488bf068c3a7997732e6520205cc01104720064583400980121f0c29f4009802208e4004853f0f96387c11c8011003201cc0df80b8801314fc11c807300221f2c24e8e1d08be002224ec0190a7e08e403980111662117c597401980e624ac03982370a7e08e430d86f90032004c0df9645093a1c6ca1c87c3075208e41f4471b802228fa30dc23900e600444d345cb802208e470845a9847217c4460889b117e4d9403981bf0bce00440f6806f0b5249bc21b85cb0e564e3c77b8efd0b3e116c20789608b97) (q (ReplayFast.packedGroup 6 0x2f40d3807302260f6c1c741139a66044c64441a780e634a207ec0bd047234ca05ecc0900e71f5c1db80730faa08e47234073b30602f412483b7030e01cc03880fd03860f6c0d3821304c216b427740fd817a09243ea83b7030e01cc05e83ff00e2152405e828d03723ed407e82f712a226242e7877327524e9c0f0990287cb1f1c62340bd8fae02f20c7c23909c902f63ea83b7017a061c72340bdb1ca1f5c05e8df918660024659818f1bf902f61db80bd31ca0e4a05ecdfd076e13941db8073017a1f1c200823907a20f946bd860719910f963038e5c879311b4c8143b78faa310a1dac59303dd0e8e24496f08027348c68e8013180d0e7e302827109090e4e0c384e4871f061c6994379801213921b5c5c50b6a134418c84ce86cf05fc1aa435f897a2dea104c047050506e6104801d03710d3688a980a85ef3d5c6be42f189ca310214bc05109c900860108296851b0bc41464297802a003400e81d881fb0bdc07e829685ef5d3422340fd8b9e4f94af8966105d6003c07e85090c7a0672178d2b530c659ec2b4800f2cc24f9214bc5cf27ca0a5c2b681a1244e5acc2844297852e10ac024819c852f03f4284863f03390a3695a93a50ada4f940d0911b244d044e0c38073031e044c146401b8036273a146c1c30a92069c1308763042616b41cb8d730bae34d2109c1a704c21d8c2d685b90b761dd41cb83cb0c6e3f5a0c7c7d5031d069e1a696da831f1f1c06fc187001217a406f824931ca100417883d130a22e6206fc1f505ee084c039818702260f6cc72978d06f2037c66d81a70ee6158c0c785da81bf1d8c954978d01be0d7c39587430e960d9c35782970ef20a343cb4367af1a0c8419282eb05da09bc30e926309310d7e3b1856d27564c24b1f92970339084e0fa82f70bd20024109824931ca061a109c1f504260bde178810d17310bc60898dda842701cc0c38113042606140d3872b05e2526445f936f17e90bc63bc9341052b243c4139528834f1d8c1ed857b0eea16cc2e795f1034e0bb4025804531e20c92109c18700e6044cc72837904260a5414b42618ec6098214bc1f5175604346f542958ef24d04146c90f27464dbc5d342138ec60f6c4ba857b0ada4eac3ba93e52be24ad431c834b118e0bb40ce80f3052d044e0898073042609d60d1874f08be086cb928595260d086e1c3835f0701084e0398187022601c60d1874f017a64141c3838107fe01c4af841138faa086c5cc85e90012044c12481f508020f449e041d9af1a5e420e7c9f102be102cab2419d86360c9417686d2831b0dd4203856c8227086c0e7811304362834039874f0a42061c3e3854908020de40c683c527ca443c4e5838106fe067413a9805079216ec10490032bbe1a9c146877505ba1644472850103b2084c1b341d9a74e0762146c74f274a5384109cb99092e27920c6c74f0a420d241a3818d04260a3416a82d70116577c34083a325c2601417883ca851b1d3c1ba8275275615b421894e101460b72109c28d0e9e084c14a865f0ee90a563b88657054201a4035926e84271d3c1ba8275059e0b349d5856d2cee51640eccb990b4207d46c88df522fa37ca0c6c26d130a09b43a78521101658fc983860d05da084caf8946a8227044c1e8821b0319073e1e8818d83ea4f045cc411380e61d3c29081870f8e086c2a480090802044c1bc81cf27ca0e041bf93a52516191c0bb82eb05da0c4c9f893b507261dd430e86630caa19cc0d88063208e05a42818d29173217c4460881b113616840c68df0839f0de4089874f0a4215240048349068e0a3441183c105320dac1af955d070e17242e786d9076a198c3b8829503b2181433f82f710ce005406181cf062205a49378d251b6a36cc28184370b3e39e4460889b08c201f45c642958e9e0e1c0d285210a92054c064811b02ae056c9f8829501623c620ecc5cf0a920a64004877103b20bdc30e8015039e4d3a0ecc1a5030a1834178868b27e24c84977808d24de0c440b481b11a4a36d428185f11182206c5c685a12b5a076415982c51b6e464a1b5c549051a0a6408983c1068e208c1a483790e9e148417582ed00e20e1c0c281a506d626244fc838f274a16c41cf8153064a18d41da439f93f20e7c1dac9511a510e7e33f8635064a034c0b0987909fa3c621c7c9890a92158431c842301aa17243ba816102a613fc4e04379939e056c00c436b8a92009c1f293b508921dd493786510ce6018c1b590b9274a1b4c2d883250a02034c78c987886d710c407b885f064901c617683c106921d3c290837504ee09e418993ab0ada0354204807107c9044e3a785210a9257c41e293a527520d241a3828d030a0dd414c836b022618e4bc090531559044e2a482992be24ea40c293a5009a04cc00483790ec25dd43ba90530cc619543398d250362073c0319047086236cc24b859f0bde5f1c45e88c101a6226c40d81690a0626ac0c6811317550de620495f124ca18741e585c5071e1ab437f811b06f10e3e36c84cb274e4eec1cf437988121bfc34d939b0d2210c21b5c31b063a034c0b080f702a618fcb2f96d130f25f1c27e85a108490d7e1ba994084ff133cb6084d08437061c039820d87b60d041c78fe30a921d3c4da887b06fd07ee1209344830f1f1c05cd067030e50ac05c8e50831b01f43224187830e02e60c680b9041a) (ReplayFast.packedGroup 6 0x10ee084965688570424ab244298212498a213c10925c110960849260884704243c1440d82124e52205c10927bd1026084923a880f04243b24401821249921ffc10911fd0fde084926687e3042436643eb821218721f2c1bd03dd0f7e305977287b706f497343d9a3061f948ea43bf860646221dec10912bd0ede8008718875b164c3a843ab889a1a2a013c1090b1e162403192e124ee009a1c9d25d07290d8e16b8188829305241b1836922650d8e8a8836f225907361c9836303990e4e87c90fb06ba43d20a4c149220101c61518070869b0514804434b98fa4dac4bc43398ac61752191c5a1073a562a183c307064300444b74307860e27d218ec25d04b25b5cad781b8862f0c7482981b8860f0c1c00981b90c32097412c860b20a61f5436a430793c2004c0dc825d04b2414c12c825f0f460d9217dc5b32bad0bde084825d2aed0a6e2738c30852f581c13e804704810986b16940b28960a02122c109131e46a2120c9fb04730c840dc4217862e51ea107d94d22b644f42229142841b0c8c18381b883f7122c95684ce83bb1d3455b8386839f14e4bfa41b99b36307c0088d95003636420dbc77926a106962348596833f0ad4548419d939a00444b4419384ba564a0c6cc9100222fe20c4c93d1a59061e004887e8293052487d405182c6055c20595de80371f543e78e4d0faa1e5400d8051188505de064955d24d21722091d10523850406188931f20a5037e1bb818c80371f543ca801300361f1c06f85e704720f7c27581cb185a2d7c64285a10ef2064c13083df0ec6072c1cb84eb0bce004c3ba857b036e453c2d985cf2c8e040436c831081bf006c0098c4302ee048c06f81f51b1e04345c6412382ee1e5400d8c43030e0f6c009812282ef1f1c6218013198636743ca818707b61d8c0bb872b27c20614a948821031222fc9d385ef0b3e389a0bbc763033a05dc45f88212932260c0c281fb168906763bc859b15ca2c442cf87e71c4d06260fa81c3103e2084414812f26f622fc48885ef0be205dc9e985750ae6167c35a821729b23c5426e96671e5105de0e185ef0be2167c79287e72cce603c5a2412396ea334c656936f30ca22fc395910d0535037e0fa801b0f8e037c9b7810d117e3a3c4109365221a083c999855d1cf9037e0fa8795030e0f6c00d87c70bb22fd43bc977b17ba173c2bd872b0b364cccc848ae51592241c069856f0b3e16ac5eb84811319006e3b185490e9e26d4290801b0bce0f7c0e599a1318e0e5c2cb834300d6098443d81b7070e0694091401b8f2a083400d40db8a6a472a05cc77914121e5a009c7d5002501ce607955b1839004e3e7801280371f1c039401380361564009801b048a391c05c8cc51886004c00d8241030e014405c8ba901b608346fe40dba6de22fc41081dd1bd102e662187c70036004c12080df198501ce1c9938c80e30bdc4a840198e9e42e2009c01308020f443e387d700320e4c0384025801e00940be80ea80e30bec6204019877a13941de840107b6004c1e887c70339004e00980710336068c2a4801900363ba43e387d708020fc43b1981d038651843f394dd039e617c0b580730b9e262421d81891a6901ce29d85e3278a632c1d5971280e31f1c00c80b90fae3104038801900260f944d18c4500364464c75817716aa3ba420083d10f8e1f5c1f888f70ec660740e1946115f21f9c03781cf004e01cc28183f72b72046c1d593c50196249c2d7951480e705dc57c81c3303a1d8c47b85991dd206146a495a3117a22fc460857f10e619ac44d982f0e561dd43318a1508c20e5462e8bfd06ea0a5a038c019003610043e380db07e10066009834b077a13940d0819b0346154400d840107b63ba40c283d10f8e01c40dc80730032273c2818107033e1f4419c89bc80e303dcb6b8071020e067c19c834d0a061f4468f434dadae00640b78027013e0bac1a643398ef22bf4661419f8556331a039c1a10336068c013956505d60c6cc05832104e25b2cb59922700e501c607b83ad02c9004e3e3801300e202e605c84e480e301c400984010f8e1f5c1df8c4080e30edc009c4010fae0f6c6fc801300e210041ed83d10f8e0ef40cec19d01be32ca0cecba92826339a038c01b00e2544487f81f103d63ba419c80a1037a06e40e780d50ada1d2c0cf819c877b10041ed8c3280270ef41a5840107a21f1c3eb83eb16aa31040098e091a320f645f6401396aa2fc4c19801287d70ef41a584010f8e061c1dfc3d105f7207417d43bd86960ede3e38401268a0fc21a5c7d708020f6c1a582f0875b03dc4e793df25c20bacbf6438f89ca30021a5c05118650ce600d80f72dae10043e3951121fe07c40f58ee9301606f417583bf077a12449ef92c7064a130400c42fb98ce2d84c7a8c06852f03f41bf956506720c6c17096d4851b19d4b3e4249989e0024745401b8f9e006a109c4e516b906e6305825904ba1864369831c834f183c33a87613175063e2ff82fa80371f5c00d411381265aba05ec08f230d01ce970926705d60eb200dc3b70726228403998e5076e006c0c7824880371f541ed87c709d6006c14b81c309321d8c95493e3069602f4bc6811305be1dd404d874b0af1044e9f1834b2f1a1a043b9926527c206840ec40fd870e05f41bf40bdaf1a09c4137857880e701cc69b87d50fae02f403980fc817b))) (q (ReplayFast.packedGroup 6 0x191c120985d24fe5544113822f07f6137c0d2427384ae111400784f30402153c090853504b2179c2d4828109a607ec301863b02a61c64139917089e719041408574888b14d412c811d093a0464375804f00821b2426981df105a17140b7823f047a1f0c22242738f721c0a12bc2570242046429a86850e321f0c13984f30e06180c32d87610d4a16f436386bb0d6a134a363c25904de13ba352c535071a1aec26744f38232047435286a3105d09ce0908119023a09642f3826d04e617fc37582410a9e08041c1925b2de61c0a225c187186511160a9822709a2170c1e582fd830e18048e790c5060246d212bc1190aea1ae43638641023a14d412c8445105e12d417e82570777010430b8481050a14dc1a2c37b304e521a12bc11d0e22096422281190e0a15d435c8809024214d436385e7068a20bc2de85c5097212d40b782fd047e095a1a2c259088a046438285750d72202409085350d8e179c2d785b50b9a13342e784c702de095e11b8225047a089c1e583450dd6012c139844b0c1e4974c0483571b6214941dd87c304ae0de462c8c7d0c022d6c182898709e631ea225c49b08961d742cb43458aea190412c85e7001e0a1416e925d05420d1424d482f8bce4664416c2590dd6127443d47058a6a179cadb86871322660426384b50b0a571a222c259088a2644b6c844109361c7c98344458a6a227c2e1857504b2111438286170ce24794416846d01de04640b444458a6a227c41785c304b2179c43185930b2a11b4077811902d2495c4e8844511431c1c33044458aea19042e385c30b661ae412c844505e9218e2ba86410b861b1c12c8863105a1c1c8f248638a6a227c2e385c30b7e16cc2f3860f24ba218c077811901a208d449c87b70bd5227e2e185b3008e21ee02784d090c7171c2e185b304b20a1437582dd10c6205ca8a907b070608b2431c2591442037ca43482d8936112c41648478c4a115450b4829af0215b2413c16b204a05a240ec2b323191d3655b874d06fd206e9c882eb0851202e03386ea8ffb1dd49d894fc84371d3c10d8381070e1a2406f44e189e2662c00d8dfa85fb0bf4270426185fa09823fcc2fd25c50f7e17e83de852f0bf414b478985fa585a0bbc2fd02ed06e63c481b8821304240dc40db81b606e22d2c2fd0b49040617e8100873f0e7c0dc4495892a06e21b5c36b037109d617e827489ff13fc0dc47e99b5606e21c6c38d0371086e17e821a86bf0d7c0dc4021804206e20ecc1d90371004e00981b881ab03540dc40d785fa035a3f3c2fd29e1156e2ad81b8845f08bc0dc449f893e06e23f2c2fd2ee91f7e17e923e80170bf400547db85fa24623ebc2fd12391f4617e969e8f8f0bf47c747b185fa1ec2365c2fd0d951efe17e931c8f570bf4a6a44f585fa13d23d4c2fd0fb5159e2b381b8883310640dc43e787ce06e21fdc3fb03711e5eb7281b886db0db40dc44e989d206e2273c4e7037107de0fb81b889cb13940dc45538aa606e20efc2fd03bd1e2e17e92588f07421c0dc477f85fa52d23bdc2fd2269007e17e801e8ed331340dc476585fa286a3a8c2fd25891d2e5bf81b88e8b0bf47ce473385fa3fda396c2fd22e51c7617e957a8e370bf480146fb85fa441a1c1c2fd07051be617e918a8db70bf44ca433b85fa0cea36cc2fd1b811b5617e896a8da7248c0dc4485890a06e2368c2fd24a91b3e17e99968d9b0bf4c1c46c98f7e06e2362c2fd140d1b0617e92fe8d770bf4a3c46b585fa555a356c2fd30b11a5617e98528d230bf4aae4681932606e233fc2fd2b51197e17e94b88ca30bf4acc4645afd606e231bd7430371187617e95168c370bf447040ff85fa03fa30cd595037110ae21581b88c2f0bf47ae461185fa5a0a305c2fd159d181e17e96108bff0bf494145df85fa54da2edc2fd2c0d176617e90208baf0bf480845cb85fa23922d6c2fd264116ae17e93248b530bf4945458185fa4a1a2bdc2fd24d10fc61f881b88af31b040dc4319863206e2137c26f037109de13b81b8850b0bf41424313862606e207cc0f903710c5618a81b885db0bb40dc42ef85de06e2078c0f1037109b613681b885030bf4140427d85fa09f2179c2fd05e515de35d81b88aeb1b240dc457385fa1b622b6c2fd0db5040e17e810285f30bf417c4325864a06e22b0c6cf037109c613881b88abb1b140dc427b84f606e213cc27903710c6e18d81b88ab30bf436a40ed81da06e2079c0f303710bae17581b88a9744ec0dc45478da206e229fc1cb2e6103de07b81b8848b09144ac8cc30012391a122c94918de0914601453bb19a1baa29bc4990ee90bfe7fc900d05fe3f72270c4e10b490eee8f39091232a47a41dd994f1119149e1a0837e8a4b403ca7c89170602442c2aa91b68a134adc3fe4501a426460418691d2872f456c897830d2285064e3b18429072d0426084819289ff0424c5741d98212076227cc10913a913de084899689eb04243c540eb821203aa277c10910c513ae0848846829b04240a64031821200c2274c1090a6d139e08493b883ef04240fb44e5821235e20d9c1090365137e08484f484cf0424133449d82122eb224dc1091b59126608493b4892304243fc448f821224a2242c1092c51120608495de83f304240fc411b8212046a236c1092941116608493fa889304243a2444782126012222c10927a1) (q (ReplayFast.packedGroup 6 0x11dc30b831890f72d545e8801116b512ae25590c28f9f004c3e787d50ae503f643180fd02fa0d9400d4867a37224bc8e94181884e031c03b818104150b2e165894a908f0d944234863870e26ec00d484786fe006a417c3752dbd20b6917894f08d9098617c86050c2a0982408d217213e0b2c8fc4801afda1baa3fcc64100960a0234ac69112720412179c6a10c8215b2082c6910d2a041417946e7826603ea2c1c4c5228d0a6e061880880370a6c00d85828d631a3c35888a30dcd006e00d8dda80eb282403a4231a7de08c49b844478a42111a2fec2b10bf9064ec4881928a6f148429b4025803a0092073c13301cd1f1e1378c368f77590418b47b1805e211a359c7270d651c860a992228b9b096c2e6431bab5e0c6a290c521060d097e12f872107d51ebe06487b08e730ac439c46e5852623ca26fc2d30dc90f9ebc683e6864b163426f431186220c923c4cef1002231da398cff90e0b4034181903a874300441d08b4c883f097430686150d42107a369c5a909e6134a363c0470082203a2edd2b50f12176c26946b3878617aa352cfdd20760c348064651809203ea2abc05b05ed0de61bc85572146051486b4557827e626209ecfbb228a437409d906e8167490c05983c6826b04d484d8557027a4182137c0111282311a0a1c26f064904d609a81428c6f427c844830d20ed17768a185dd216506060c083808c53032432885d88ba7002460842e98d2e02ec17445cd817e019437545c580ae20fcbca45c3884e0f322abc5572262426a2b3c7d509c1155e89889428aab0d041be43b183861d8c1d8455381ae42e229fc5ff02d514c63668168833f067c3268730885f18e4217435d9f623f041ae8fbc8963004c278449f8e4e1e4a056c44d0159112e0f3824e888b26c43dd43fb8a124a821f4c44f0c4a1bf21dfc01500d613ba09ec13f0272416a09ac13d0269050e8548147028503a601a80132596155444b880101d20ef600885311e050eee26084b0871b1c84b214379a28a42d409b90dc868b0d14baa435180822adc142434591024d943cc434383361baa17ec7cb09c10bd630181a684e714e4ba84257886e523209ad131215204d486042499d8e0044630423d8c821562116c9a518a507160048c42834b14cc2e681a4836f19043fc41a589a61344320848b0ab105ce0b9949307d10646270805184b2179c29a8191036e15d4364849f0ace03dc139864702d207140d280510116028c169846d0a9e20c440b80db0b9e496c61481d4838b064429a81b701ee05a42b382370d92191c13982590bce07144338817015a11b42e78061071a080e24581d5893249ba0e2c1b70aea03dc36492b504821f2c0c8853502d2159c11b823f0c8e103c00985e7083a11a423986d30dbe0714175814b0b5e075439587c3105614fc101801100123b1c5e98b931e05080e3148c41138617bc45e88bf26f619ac3d7855718f9075612c86a70a6d07160c88535036e03dc0b486c9083a02342ba82410f96191c13982590dd60d140e241b78f96064429a825903aa08f435f816b02da095c0db41d58406061c0ea41a58a6a096400a801d01de052c1de81690b9e0692101c23f2eb106de29a819104e609640db822d0b5213cc45741d5988a064417a82490e0e14d40c8824904061974550816d04b21f0c13986070c020bf4111823f02d204cc2f384970e161fac1a881d5201a474c8ea90892386234422b86e103a647441a1911083ab0c0c0ea435184b2125c7fc91b9237642148d588d108ae1b840e991b722160d0e26486470bae496c29b41d58fd6484c90b909f23f2115c37081d5186a5f6462042fd943e46d48e792731021080e29a82590322092413987c305fa18043038c37188e080c2368351047e0d0c620420381de080cbf6435182d606dc11689c70b5222ba1a1d04514124f4c35983bf0606437c3858a1323750bf60c882f5a7de30ca12bc05d093909260c882590a6a09cc12b81b7047a09249f7823f089506de29a816b01de06da124c53504b20644139825704920bd407781b7047e08dc6208c45186a2d342d097d90d0a52ca17ac53504b2064413982570f8605a40b586170e32190435c849905ea123430d925685eb1874045809f01460964236805107fe0fa41a1898a84e7011c0208168849314d40c88249091a03bc92b81690c2e1c6435c82f484af13cc140863b0e31092629a8259032206dc11f8186836f1afc69f41a58146205a0c8c119032215d40ef81a5036e08f42da85b3044e0f2c26685cd0f860bf20dbc119032215d40d284cd0d7219042e785d30a6a09640db83bb02dd08be33083ea836f06940c884cd0aea190429a87d102dd06460d285cf032208bc3e181b6845f054cbaf82410b52205c2ff8bb8836f06440d285cf0a6a06dc26485a92ea2205a0dbc5350322048426981b70f8e18443018605141506de28785ff0bc106460d285cf0ba6173408c811d04b21b2407b804f0c8e205c375822f04da2ee431b82370356521cc12825726120de46228df706f206445b08b4f036e2d720c8c37903223204124978f2b9d06460c88c4884af096416d86ed06a26174120422f8232047412c86c9009e1bac0d285cf102e191c07b85d3256a0d1412081c5a8be154c3538498834b09642f38257088a003c2a78201038a13cc139838d0d9203dc2e1848b256a) (ReplayFast.packedGroup 6 0x6e205bc5850b0e1e2a057c0b70072013c2a4950504b216f42a785af034e02bc07480d105ba11c404984d501861baa068c039015e1524b29868701a21992057c0af0f2a00e42a486470a9a161c1368755260d069e05b80af0f2a00e42a495050c8e09642a6823904da069c2724239807202bc3ca85850b0e03a41358a191142233a068c0390d76161c2c480b706ea0e5406840b78a9200e4a828585059e0b34611847d097a02dc2508012816f00e416782cd009e161c05b98b31fde619a05bc549007254142c282cf059a11f429580b70373093c2a480392a0a161423e852d009e153c0d48fbf1eaa3e6c0e98ba6815f02bc3b980af00721524a8282590b7a153c0dc8239053e151c7cc84ff02261d24b7b429f80721524a8285bd0b5e16a405b80e911be1e8c26a42398b0a06e423e80af00721524a82864704b216f42a685870b5e08e42d480b7059a03a446f841f09aa0fac19d8660847300e42a48585037211f4a8282590a9e004c11c842b09fe02444cd87d3110108e605780390c8e15342a4875506f6001a0dcc0af03720dec01c85492a0a12fc00341b98072153c97380390d76004c2a495050a5614bc238858903da2202096d8ab046902be549812d015e152401c854d0a9e08e44178357037209e621a800684d700e42d480e90cee233a0dcc0af025a08e401c894d121a00e42d7854f015e1534096823906ae152423795050b7a161c398801304da06e4a2f8865201908e601c858706824c1c95a412d815e152401c95050b7e1624bff83751526594c0f6812d0a9609ac2a480392a0a09642a682390ce6139211cc0390a925414136846f047109ae8038a7b177d08e62d785bd0372004c2c3945f10c904b605797ff06ea00e42a48a932ca616a4343866481d315247fc8731086a105a05bc5850a5e5bea057c549007254142df80af0a96004c4f440af8072013c2a4950504b2153c2c385a9016e1cc41358f83097e030c37580af022603463438dfa816f00e435d83810b52013c2a495050a9e161421a84bd082e3fe4467867708fa02940d44039a01a407401c82c7058a0ab481b8fed0cae2a847b6403986a209e4136801300720dec2c380b728be359205bc44d01d20d4401c827904da034405b901d00220fd48178fc5205618ac11c84d71f061bdc1cc86fd016a04cc8198f91025a148c6bb42399f8a0c4c11c87211ff23da47c842399eda2a2c7e240d18b7e0d4401c827906f616bc3d382590a9a0fc43398a92816f09e405b829f1ff102de806901d06a200e41ba82e10b0e162411c839504f209b4025844d04b2161481d8319016e11ec23b870d194e042a05bc2e10b0e16241ca85c10b7a153c54e8657257a034427b80b6847309e42688ff904720c6481d44d184f20a7e18a903a84730964074835100720dec13c826d09a20b8411c85852d4a11ec23b829f0e2a5b2a05bd02f1f063db481f8f91006a02dc16295db202e2a5a268c5870eea0b8411c8a9d09a211d428cd00d203a3e0c7f6903f20660ab41a644d1a01a3e0c7f68f6d207e02dc1578972894309ac7c142798b0e0d4401c837b04f21dd2135c26b201909e61a8803906f6012c2c3863b260e0a0212ac2cf0c2100e6806835104f20ddc1ad844d04b2153c268874b1ff2146454682550e0a10ac3e084751f4e40bc7c8903b206600e43158a250942373c42747c184aa096454687051f4e40bc81b901d20323e4481d80390c420b1c51286930e72213c4258fed10262154085833103a20044c42425584b22a3412a8319138e185c1668fa7205e40dc80c8f911fda00e4202817501761ffc39f474b86a21f0400344d184f216143b9847a8223289409d80550222214213cd043201a40bc28c844d1f4e20144ec888d109609e426881611f89134612c854f0b0a11e423b8617085509e612c85490b0a2c3413c847920662a3409f8f9084f3152458687c101d209e4398832b0f9e385a13ccff906a209642a4858500260c64136827920761d2c51284d11f222a3423d47c181d241023c5c6612d7d10ae046842a8e9736041968f048a33001c1a844d7970a3e0a1a8c58709ae0d4428c470d8b8216f42a7808d02b20344375451989ae01042c38519014a2adc14145198026161426b986b08ee3f140b194e889af161423d8773168616240f68549100a21dc43d44d18e1a19bcb5f40e981d21344295852d0a3214bc2de85850b0e16bc3a584d70c821e2c23d87d1082e02941668ff9119e286433088810f821bfa3c5c641082e3fe446786a10cee1e2a3a5c0e909a214bc26288df0e611996c598877174d137e7fc84179f060c0480640e989be2d0c2de85af082e135c2a385490a9a137cc048665062a3fe4268852b092e15247bf8fcb1faa3e6c05b80e889bf19942de85af082e135c18a801309a214ac296852f0b121d2c26f81eb1101137e2a4854f0b0e16240d4837b03de137c3ba46658b7a16bc20b84d704b21534272801309a214ac29785850cca112c339847a8ccb134429780130a5609342de85af082e135c2a685470a5a15243329809188600440048f0d1cde5504781466580260934136900d038b07143324417892e113412c854f09fe225c04883131ff20c6481d902f0c56227c4738891082e00bc7b6489f8d261ada44bc01309a214ac2978881849e3f12268c5bd0b0a16bc26784d108f2))))) (q (q (q (ReplayFast.packedGroup 6 0x4a403885d706361a843d1865f0e2258cc255818705be0b2c0cecc13002235720c3c5d700e20c6c35087a30cbe1c540ce86cd03be05ac0f39626825307ec0c3819d00e2175c18d86a10f46197c388963309560b2c09441fb8bae01c418d86a10f46197c38a863d0ada246c80d85650ac63c5c38d41298bae01c418d86a10f46197c38887d30e5606140c38129033a0b7c20b800926b2305a0cec5d700e20c6c35087a30cbe1f4c22585dc830f175c038831b0d42061c05096271011061e2eb807106361a843d1865f0c7a15b43668dd6825309342ee40718f4601c402285d72d8215cc1ef865f06ae368417f84cb099a1a740fd922902f61bac17f8da10ace1dbc3b99253116a58d416582df111501c63d196c10bae368417f822f033a0984309863d0ada1f4c38880450faa1f0c3b796c7049209f4375849d017e012c0c392f502520f840df95eb00e20d8a13ec5d705fe36840bc817d072649748c883c507de0b5c20b800918190926309860f04910986309860f0f4618f4117856d099a011497c922902f61bac3b78249adba126a117c7a30d3a1ae439987d3067106763d196c10bae18f42b684b905fe13346d08711008a1f540ce83eb081a1c7c3a184d70359067612d988112a20672107c5d1247a0cf42d28da0831b0b342c3822e830f093494040fd91de438206bc4e70d76482cad09217008e09f415191d501fa48440c380d702a605748758875213a00bc18487f7152d061ead084e7242e475418188df237503f627395a1242e475418191bb11be139c0b0915881af011c14286050536083a003c773000d01ce0e088b503d9012e3a7872b0faa1f4c3e187cb009601cc06b89ed133231c456c8c7f065626ca06bc0d701fa300456b8c8107ae1de41a240fd81fa16641a540fd95ca1de462340738fa61f5412687c300222c1c06c90b3228e125c1de807301fa33e42cd8f0e81fb48b42cc88bf15ca20841ee40738faa1f2c70e404b8f96012c622804b0e9e1cac3ea87d30f8601cc06bcc6d18e60c143bc935a80e7012c3a787d30faa1f0c3958073188e1de44848ae507aa166462f937918a901ce56b8c8106564ccc488828b11124de412483f880971f543e98186801f16ac38c40078d061a1429080070c22218c07e8185008a1c5c3ea87d30f861dc4b5883170d4a030c37588b50c6e003cbbf81ad02021d940e084592a86012c13081930ba60f4420b818d055601ca025c527054e34a2007c66d0cf2030c27a86850c22218c022852101fa1bac007801b06ca0be41e085530b59003e061837f0b5a42e42e780d707820412003c00f0faa001a007c6790d0a0c4414086d100960e041a0860a800f19e4342831105021b44003804b0701001e33c85210cda1a1414086d1001e012c19e821b0482182c411800707820d241f586ab0b921c5c2d487cb09a61f4c2ea460b8dfa182c12046fd8d0a138237bcf031dfe141c71646b790be4b0a088c0bb02211ab64568e788d2711b47db4621a17206b20cfc6210d260b1c0cf40d1807a02fc068469b8496064412744098b16196c2044559849645222a3c02d126d03fe25f804901fd0d6608095e106210d56350855884ef0d641aa82eb04ee1baa1fec5ff07f9045e1a386ea822b045400281168a3314640b641818f421e8c1c081810a8e288233bd0cb253a4752332d15b22860c3c859462b86ea5ed224dc7110e0e5c0424d461d8f1a1ab21b7c36f2309174e09182c51a7914fe29f87188b1302f40d0454b80821872117c5850a9a08ba2a3c48d247914662ff871889ef027c3bd43439c32002461b41a183420d0a275c62b094e1adc949800289cf011c31d828489a3134495a42f9802a005cc2082f884930f5412444d782f61722268c689102d050e07981428943521c275880b09dd11ee06480bf041910ae3968240819b033493c441fa2aa4574836915922861cf486c44179ac6004460c43f183da185c1c34399a3860d848e0437d84b2097418b4357898a15ca1a8c0470fcd0cee11c837d00350b863cf87928553237c443429fa34643b4421921684f3174c6b1426b9dea145cbf242478186040a11cc86d2de90776844881d238507168e8908923aa28d48c641b98f76069e353869b062d04b688e911f094642aa074c7372665034602d86ea816f1d8c0ee81c303da60741a0855513420b3402087d100be139a057c08f0dd500e601c8587015e034423980e9007202bc95a854904f202da068c0af007202dc4928ff90a92541412c85a90a9a139425e84350b0a11f454e86570a3102de05780390b52004c02785492a0a17042df85bd0a9e16bc06884bf01ee02dcb29812d034e06a41278fcd1f363d547dc8fbf028e074c1628ac0834f04b401c8549016e594c05785a901a20c4ca82825901ee004c323858903de09348068f6d034e195cb5f870b038904b601c8549016e594c05785a901a20c4ca828259097e004c02786470fa640347b6812d034f3fb41578188825b153c2e686572d7e1f1415440b7807202bc2d480d106261524a8282590a9e13fc07b84bf0026125c32385c10b12308c546805f0122491405b81a7049e091c3e9812c834f17042df85bd0b5e3f347d98f8b1f723f447df82ad0e8d034601c80af0a9254142de85870b5e658c4a684d508e214ac06880e9b0c61dd2068c0af007216a4009858903da) (q (ReplayFast.packedGroup 6 0xac401d90ed02a2055c0ac90cd048214fc90983e90946004c0088d5e807718945094035a34600bc84f8003026600d48c291d7062e0c4415287df1fe6094201ac717234600bc84f813323ae00d445890cc806b185c90984a3006a1c2c90e8005055a47e2002d66f06660014ba48858805f00bc15791d6805f001c0018133005e00ec2268057241a4a5c042921708ae484c3c28310810b000c94b99510621015e09987b108a2485c38b9212805f015c017802d241a46142d492ab23ad00ee099803b2e0e485a01dc13323ae17141244007800e1a1490b4007800e0c444588663007643b40038311062e030c8eb8003213e021400785ab0a72487439e920d29ea18144044085807643b40039185005a475c15180818f02522201dc007050a0c42003c007010a485a003c0e3213e00ec0038241219a475c151800302661a1c16792972346483438b921302d211442ff8081243a309c3f7408581c6427c01d80070482475c001866305ba021487681690a724a5c1fe8186810b17fc2e585d9010a1c649b885292d01038e01d8007048243348eb80030266028c16682d3252e468c90b920d01c6351c87685ff02b21c62071c01122b6055c0b190ed01c6484a01dc007219a475c01d909f059a0b4c8d1921709b20356876815722b500ee138814323ae0a8c001813300760cdc42c88db04e6098490b403b8286475c001813323f209b400d827105460e741309217045e1b82003d1d7054604cc003826d0076006c458909f23f20e748ad816104c2484c4629216800f001c458909e800f0354003920c81ab0a6c13e800302664a5c226921723ae0a8c19a995310b1001e017827d242e115414d91d7054604cc06a800721d90a6e13e92170006004414d91a322b605849098457055656dc61c42abaa0a4a5c35d8991136a497a14dc06f050e0b7213ed1d70546000c09986870c2e0b3cca8909f2346483402b802f0e161c5c90e92132f2a114441f42498e16487201dc03b23ae0a8c099827d05a60b3c124909e84fb475c09982a3066e216446d803b01da09c40238003242e035c84f82738cd208be22684550862483206bc8e922b500ee8eb837d0546000c0999185062e0c4406180d7242e189c139948f007600b401b920d213e44840af809f014612040a888e932c21afc36e822e84e7035c90b83170622030c8eb80030fbe040c003909f009243b42d58187a41a05de39e921c81af0c5c188918523ae0a8c00181330cfa1a1ca7a920d0c6600eca4787df213e001c87687172426114406ac3352d1e2a5a003d1d70546000c0998007066e216441b80d5230a0c4412895fd241a427c1cd92170d0e654206ac00723ae04cc151833710b2236c06b85670006410406a815702b6427c9098261030d03568eb813305460cdc42c88db0286000c13980d5241a05dc38b870f02b2485c90e909f08aa18ba0bbd0cd242605bc25182d31dde113c90b40d7850a0902003c003000e090418b80470efd001e8eb82a3000604cc2ff921d000e468c471909f0fbe055c0ac831105a614fa003c0070bfe172c2ec808526e21f4c117408582a6056c2498310800f17fc90e80c923ae0a8c099809f213e238c8d185cb0bb2019471181310a52456c38c8153059e0c42001c1330fa614d49098003230a1a04042909f005a001c06b822f03a2475c18b82bb001e1c2c0bb868704fa0a160a9915a84fb48742b3903b207a43b4ab5805509ba01fc3c487ef0fea114440188b910b6483408a86e9066a132425b83d70f5248120bbc535000646143408085213e035c18b800f0e1648748eb82bb0ace484c8ad815321da55ac26e80f59ac2004460a40d780060c42003c003062208540019185010a427c01686810a6a484c09991d7062e001c15d815321da0154007870b243a137408a8807100617e43f9885500fe0cd41ce8122800f1a0429a8317000e1462042c00311620c42001c7d300a2021406b91d7000608ba042c0510fa6125c099827d213e02142d4920d2ebe1844117921703a22044519408584fa427c028853524261f4c24b81330546475c0bb822f03a2000c077920d08a228cc04292170fde1c2c16792b7243a5e548d140ef8a6a096407a80ef050a65cc40b428597721a1c7e9847d2e4a0664977417784fa14d481d903d04825d7c44c83fd1bae013c38c8bb9314a173c0bb427d80a21f4c13e809f045d09f6020853511621b4a06bc0510fa61b2413680d704fa485cb2985cf320a08ba13ec05101ae475c07b82410d9214d43e981330cc61c6413e90ed26ba41448d1427d80b60324098822f13ba20c206bd1d701ee433429a92130266427c6eb80d7242e1c6422b96871f1a468a06bc0d70e1662a490e91a30c925e5206bc2af0592468cc5492168007074429a9213092e04cc06b80f70ed24334151809f213e098490b8457010a1fc43fa87fb10b60cbc001426185460b3c124d1a300ae4aaa06bc1d10a6a125c09986bb09ee176c906975f213e0a8c51980d6845f159c47d41fb8752181a0c3caa7242d04a639b921480e3175c038831b0d421e8c32f87d50bae01c418d86a10c7a1e8c2b6865f1236406c38a8129089a0ebc78b822f0bae01c43d1831b0d42197c38a8711025211341d7818710e904a62eb807106361a843d1865f0e2a18f42b6891b203604a41d78f1703f608be2b1871a83f7) (ReplayFast.packedGroup 6 0x2cc0a090cd027643b405f80470ace064c6f7403b8ace00b40c4402f921621ac12040018ace002c0168003005e46f4120803b017e00fc8d1864f00020b4c90b83cf241a18941fd800b005e090401d80030082177a000c03f234600ec02d91d7005e46f434b82410016010401680030de21cec2268471242e483431280010e72125c1a8403f80160964017824100760344001903b207a0b3401f810a807700bc8de800b008200b400190ed017600ec8d182cd0216583c48281d1089a11c490b91f9241a18947ff88d711ba212c43895db0df60d6c1d2403ba1da475c8de8697005a002c143864f2d26234c42088490c2e218494d88bb242e0ba48fc83a91ae2487c2eb842b0b0244841ad91eb02ea0cfc2fd829e805f00bc029803b2345014e0058313219a01048eb802d000640ec81e82cd00be042cb078905089a11c490b920d0c4a3ffc45d885d114e43b417b803f837a457a01dc00b005e0c4c86691d7005a193c01d90ed026e59aa01dc02f01c64adc42a91d723f200b418f929f240900be00591d70c2e485c01782cd23f2468c01d921f1ae2235c95b8a7e8077002c0208617242e47e416691a3007643b402d82f70006175c33f8377290e26fa01dc00b0e7e21044248861117635c490f85d70cfe44841ad837723d605d419f85fb142500be8eb802d00060ca4573402da3ae0a8c016909f23f20b1c15692170c3e468a016c05723ad002e8c28053005a002c017909f00b60c44151873b242e0b048fc400b807e468c1888053000602044f896e3213e002c01d4081a2b6014c110803f2346456c029847b06220c5c016903b207a020401d857b24721b3a040c567213e0204498403f80a60c4418b802d00061d042b3803f213e0206afe851d09e100fe0298003062e00b43a084ed062227ac36f8a01241a159c4ae887f0012310c38b9531242e115461c403b8622475c01691852f2a4bec0404037819208a449c818e806712fc02487e6805b46148fc802d0572475a016c053005a427c8fc80d5230a000c0199121006e00fc06b8631007609a490f8633241a594c2af835881af00b484f805305a2468c8c28833256e4c1201fc317230a00cc890803700a600b484f91f901aa016c9098003242e189c3259895003620e441e8387102a22ec333844d089e483402186430866539c17b855103a205c40cb4033a3f2035c90b80f510660c5c016909f007e014c06a805b05a20bdc8d1817102fa47ac47c884100662184b4440f581ae485c016909f00a64adc16891a301c747e453f91d681af014c016909f23f203548c286270c965aec019d18504ca09a401983832199035602d918506b6168c1b48307224200fc0be82f701a2083201dd1f9230a0944a448263241a485c7c0836908e600ea016c02d23ad02ce00180858ace22da016c07f00a611ec188831700de000c01691a3304617642e593710f5650ec2b38084805b01fc0298311230a0aec9098147005a000c2e28451241a02a602485de80ff484c0a3801300d1014e8c290ed0622475c18b8053213e00b415d80a92426137403f872910b2215441b88b90bee59e203fd1d721da030c06a921309ba04ec02a86df000601fc3f78803022a0854585869130a902a687691d700a6427c09d9185057600b402a8311062e030c00180a903a201fc3f88835010203fc90691f90c6609a41b480b2815343b48eb8053213e04ec18883170186000c56180a901ab47e400181d301671eac89040a98006004c8ad808592ba093a040c39b04a2485c173920c80a7475c188918501660214029805f23460a94b388841106a0204128920d22b60b9c25f847131060f4c90b921f22420dbc94c4081807a0202042c0b3010a0c4401e83170186475c1be918500061bac0b88717242e0af406b80a9079e074490686f904a220d442b83310022456c06a81e72241035e15e86270006113429684711ffe1f5c3f0920c81ab00dc41c88150b3a0652059d0ed23ae484c36f8311062e02ccbee8003161502ce06180d6810b0c4401e84b10103000c0804069800622da02cc44d075d00ee1d79120806b02cc576402f857e47e200bc05913fd001e30883128007159c2788017000600bc00383a7076d005e00b920d006a427c38b92170e1e475c90e873d21da056c8ad4003802e483401a909f005e019487680030e2e485c387817723ad000e01a802f00ca475c90990ed00d6005c84f80070006004c01d870b243a23c426e805701e900ee84f920d2426114490b847f05920672001c035005e01940b480030ea1005e00b802f000e00ec04283b6807700d484f8017242e475c164803b005e000c099805300ca01ac03490ed01aa14e494b9185062e00b404094f50c0a005440440d5a13e485c8eb82c9207a484c06a9185062e003c2a340d5a52e5414a99926e810b1e1401d4017805e001c1d38717007601248eb870b243a484c01a909f005e096c003801700ca0f1c87684dd1a62015e16291f8807700d4017800700ae00ec90b98a902d1015e0018539252e0c4201dc663005e001c01d90ed2d0e1c6201dc035020e05a201ac03502c6456a01ac035005e017c00383a70e3100d6017805f000e4002017d1a3005e427c4588003234600bc84f8035241a58e490b91d7056219340038133062216a4b3580d4806b468c01a9217005e427c003800323ae))) (q (ReplayFast.packedGroup 6 0x159c37b42ff8ace3d7a17cc5670d35083e2b3820e8553159c15442e98ace144a118c567046105ce2b38172845b159c11642e78ace24b2172c5670f8d0a2e2b3828a85b3159c54f42d18ace1802165c5670c450b062b3969c81cb159c07242bf8ace267215ec56729350ace2b396848557159c7ba42a58ace0cf214fc5672d590a6e2b38fe6849b159c12642998ace27da147c56713e50a1e2b389f48497159c12542858ace290213ec567147909e62b38bce84eb159c78042738ace2f32135c56718d909a62b38c6884cb159c63742638ace1f62130c56707d9096e2b38e1284a7159c70c424f8ace386a124c567173908be2b38cb681f7159c1f740ef8ace387a034cdbd05b204fa028c6cd0635012e0cd85cf034213fc94a400f801e16d42e085bb0b8e012c26586b900a21c6c18d405180961ae431f84bd00a21aec2d486850932094c383874f081a205c22092f7059a1982025c00f0fa6012c44c83110a5a1aec323804f0866159c18882750d361992025c00f0b7617042da87d300d20c5c07780fb0ace012a080c5ab062d03be034800f01de0404028813f018208bc0bd840b0ba618da117c317045e0f0419d422f862e16ec2e085b5020904060348317097e16ac28740fb840a0412077c00f01821942034c5670b521aec00784bf00921f4c034850f0eae17840ae80ef0d3501a606080fa80a30df4265831c8097092c1cb400f801e040402584bd0c7e1ae4388831d00d201420a5d05d211242141a690a080d31aec129874f081a205c12480a325ed0146025800f00d2052a025c567001e08bc35d823d067a012c29a84bb095e172432386bb0e2e090435482488097159c1178101001e1f4c02580510482209c2ff850e8097159c11786470d76040400787d30d0a012c12987750916164426a85cf102e369c1278664845f003c1884101801e16a408084bd0621040600785a90202052e80d83111236217a080c00f113a16a4034c31b0c360f0c034400f8992132c11781010296003c2d4826084a3096c14c84292565003e26584bf04a2191c31c800f062d094608084c90996052c117825104c315ec18b425189960404264822f097e1aec2dc85bf06fa1a1438c925b0a6e1d3c206951d0cb62642080c22f099612fc264810104b2191c2d48251084610044d885b90b7e143c92d96c704a71a1429b42518202191c2d486bb0c1a19c4124c04b0a6d09162b38e148203132c0248100845f132c11786a5047b152401c8816845f159c26584b70992172419e86bb2d6108a62b38c7300123c3a10ac567293902860508170841b254c09f41e18e3e1c9c1c041d3881a4ec20dac2b3058a463a0cec875032f11fc0b840a5814a05c20cac26d027d064ea2181708313254409f41878e2a21d20bbc56712fe38020bac81b26ed05c649d85671c210566342826d05bd050e2b3824e827f159c0c44139a3a6422422891d0822b129c085c455219503d684c84a720b9038e2b38342807b00f4020831081af159c7a740d58ace1562068c5671bdd01c6187871723aa0c4429c929723a201c406a801101a231d206ac56700e20c3c38b91d5062214e494b91d11dde034622a908902c61992038c311092e129403895ed005d02ee2b38e1c816b070496040b3837a06640f640818ace0202057c567049a42ba040c24b215d01fe2b38c3680e3129c18791d080d30cec038884680af271c2f04053afce078492e403f861e000201dc23d14321a7434f8f8509be172201ad1ab0606470a017c001036a4322016d0cb061e4752014c31b098a0c5a00bc38906750016b2999212c71000eaa880ae8003159c034915b00024874002895d0e1e159c001824f049a004e10a82448017011c07c85ff062d00164ae8001243a475c9098145219a04fc8768147213e456c3a9920506fa03442b38003207640f422586f9049e09348fc8215290e0fd4122870b242e0b1c13c80a5256209ac43486ef0de61c941f5827126360e2c16b4001802600bc8d191d7002600b4000909f11c60fcc034400180260004002800b0dbe000c30b87191621004e8eb80050002484c0058003028a04fc36390cd0bbe43b2002c0012426004c8668005028a475a002c0170016000c81d903d000a427c01491a3059a4af43728298805300b48eb833310b21f8c0714005802643340009213005a002c014802f2346475c2e28005089a114424b9297241900be000802d00161b7c0018ae709262c4200bc013219a0004909802d00161b7c00190ed016a137409c8017234600bc84f91d70e524a24147402f84b2010416680348027002c8eb8313237a1a5c0009213002600b436f802f213e00ec90b87190c9600fc16691a30a12624c42a88d711960ccc919850d0cd100fe009888a8077002c01682d3031100be8eb807f0003002c00191d70002427c8ad80b3028204ec86690ed017e00ec01f91a3059e00bc03291f9242e48141fa864b00a60c4c12991bd10aa1a5c26d4053801600ec01f91a3059e485c000909f23ae02cc09d90ed02824334016800306a200cc24b920d307e189422a876c807f000484f91d701660504866813b21da002c02380030bbe000484f91d7016604ec876915b007e159c4ae80e4807f475c000909f2f2a210494d800b016605048668313237a0b940169205007e0f54235403fa3ae000484f82870016) (q (ReplayFast.packedGroup 6 0x45bc07f91d102460da4bdb883b112a106c3b994f880a30a9c16a813e801700ec042802d0f2201448a385df00165c7c36c4071a0da051c8a14051805a00ec0428791017e05c4028871d0a01014601d8051010a00b43c880bf028e1c7431b4051810a1e4401680a9027100ee270803b001e00b401c95b700a100ee038802d007602bc38c8687007102be0168101007601c401680af2a0a16a435d82a30d0e0ae438c81130d0e26d4a4240b1a1120c0c84240af833a56dc308407189c214d429c803b805a00ec0249297048d0146270803b8fa600b401c803b0a6a1a140ce403b82e200b401c82a3000200ec38b870b02720c34181833100a201c4904920f22fe1a3c167919d0f1e14142858e2e80e300b422890410a01014618682a320ee0b3c0dd815320d900ee016819d02aa0584387841e805b00b401d800105c60144057817101621384baf80710e2e042c86340b1815e05c4028803b00020b8c017813908a20c3c86340af80a2032cbfa84e080a300b402880b100a200ec18885a9005a05a427086870611014601d831101b24a5a01dc0af063600ec06f8e9301be05c405780510cee0dbc121845501c9037e01d80cb805a02c629c84e080a3014401dc0af063600b418e816902de02c40658711025a1aec263814b102e060401d80c70442086c22f81b330f6037c040806300ce0f1415f927083030c6c35e81a503220c6c40b86bb009e3e1418e80df0301069618d804f0c823e1418e806300ce0cca0a5c12d015e02c418d86890b5104b605780b101961c44016816f02d20c6c096814b02e21b1478b81a504c64f3c23c8baf0ff2542416c414b805a032c057812d02e202c43e6816f075a1a243d1831b052e1fe41f881910495032e06580b10e2215ca096c8670272090c22880e5a0ba0c0484240cb81621efc0578867019603940b88139025a0a8c0a584510487431c18091b6825b039405880af0636190438887450d15039606580b10f7e02bc433831b005a113407282970ff20d6c2b58773201e14947168343025a090c3ca88670f9a224c18291d1218e46dc193834c81cb1a2405840cb816202bc18d85a9252e1a1c27040b1805a05a4057831b0c82137c7c2831d033a013c35d80e5252e5414a9992f7016206dc132856b00ee2884065820e84cb02bc18d864101ca0674a82929709be3e1401681692a6602c49b4816f0ae615b413292ad0abe517a132c0c7044204c20dbc5b30d3a108c41440e5833a036600784e0815f00b429880d9015e00b40db84c1097a14bc0b880e5143209943ed9039206211547b742659eda40bc22a903681cb00b406c80e5036e246c13282630d42130480d825084cb130419f41b781b215ccb1b87a5067d039629987cd0ae50366057802d0e2a0aea057c02d0d9a05a4028c71309c100b6042880f005a014406c83af090e25743668f85215e03943d080af077503960428051101e1c544ae84870d9a0c6c32090af063a06dc13187e5136203945d7422b828242ca028c4e1048200b40428487101e14743a08264805b021406c83af090e203c028824105fa00b433285ff019217cc2a0854504c61d7c30e8baf0456514a016c05106220904000808501b2121c407871704ca00b43a0852306c50996162800101b2203c38b82b9056e00b2028c085090e014404280d9075e09941d38572875f40340a08f8284cb0214320848704ca3e141d386d70f4a4ab4893895d015f088405743a78e2a203a1b1c171252e0dbc22a8141218d0996042880f0e2a58da06cc80f21124174171832b01b2000438a8264849f0cac1b1824e8727000431b83032e5e42121b1c133033a451c2c1852d000205c4186830306c60e4a1d2c52d02e10de6836915908aa45521b7d08906de47521b1c36311be42121b1c8df237611548db42e3a1120c3c82e42c5a0fe46340a090ba857705a4366830885730b7409f42518d2a1b6a0ddd07f2142426c0dd906283af05ac1bc80848237046c04241b58e2a098a0b2c16503ae021202bc05725010546194851105e100e615d815102ba04fc3f5861101ee058401c81b509c20ca43e9868306c60bc201cc2bb02a2057409f87eb0572195c30880ed05c60a94003863b008e0df43b880390d321c2cb5f82508073184407682e3054a011c01c82508577054409f815d05610ae64e382b185620ae469e908885730b1415c90768563424c8bb82bb2385054609f914302a2271c89782b9229905468a1813f074a41b40af84e102a21c648ac82b120a244da0a8c3a520da138409f870b22ba0544003861f23dd0546000868f02be455c0a890d90bc244f407b884d2c72214c8aa88eb11b10e968a1813f07370b148a643938c6e0f6422a917e871724548d04247848e0c5a15ac2c7056a46321bfd1f723860ac48cb41b5a3ea06d484d436f88aa47421b1c51102e10d668ab9155089e45621abd1f323ea113c8fb4351a3a6475422791d0830f1c440c3434ba142483c22a9218869314e40b843458d7e14ea1a1d20f0946433a19fc31b2036246c3ed433d86225b3418d4093812605c219cc5650ee90cde21f8170866b003c2ba433383aa10ca06dc86f01b61d02198d1b72372114422790852376185c3888316865f0104550915f0c060a94141427396ae0044139432992aa096a18fc3a90f7508ee11d85f486131c642ff8240860b) (ReplayFast.packedGroup 6 0x1eb2115d143045641b2153c593041909460a4817d06c9075e051808482f3145c178413d82d222d40b84005885e001202bc13f000f450c1cd84e120da0a8c0038057058e1c441be83170f0600f431d82a5027a1c2c38881910ee219b405696bf116904f616380070546015c3888783054a0c5c31d803d04820df438581910ee219b4c7596bf116a02ac1534007800e41b409e9137055e450a003c007027a47ba0bac0c31f41001e09e80071f663ee41568fbe800f0b1cc3582a5008204f40ba8179000e4d141ba89a0800f0b1c151804130d618ec152817502f263ac30b80070756183c3298655116a078c12882f2800f0a8c1638007008261ac152817502f263ac2ab871703ad05e616382a3015a1dc445a4175858e61ac15282a3000e010431d817503ae155c174817905c50ba6163986b00820a8c003817503ae155c174817f05e71dcc1c042e9858e61ac152863b05c70b1c1518191079104f616382e3058e195c15192bd058e020c09e42e38cae0a8c7d7413d827a05b2170c25509c10b1e8a1914d058e456216ac71509c10b3e07b826b04960212162c5110587064427042bf830609f215dc3a50e320cd40cb4039913a00e42ba4123aff6048a15cc099011a0ffa13bc48904ed0ade02f80aa856b22d42cb80ab036505660ac84e08237099408d80fe856309d40cb42a984ea1382153c0ed0dd50a663ac810e852f03dc04242958aea1382147c1190dd50a26321820e850f05a42cb4285814205b213ec167041909e619b817084ef0cdc27d4133826644fa055c1330155086e099821a814f04cc053412b826604aa126c133156505be099824c828704cc0a1408582de02120b5c16b010905b60b68084836f06dc04240998132021213ac3490109028e0518084811b023404240a18142021207bc0f7010909ae29a808484d314cc04242658a3e021212ac5290109056e0ad808482c30584042416382c602120afc15f0109025e04b8084847f08fc042408b8116021208ec11d0109047e08f808482430484042411982320212076c0ed010903ce079808482bb057404240898112021211bc2370109025604a808482af055c042425184ba09da127c2cd065d091e8328196848b17941284173840205ca02bc057215d090e38f82e0804b0974416402380460092010c009004103ae2d780ea84470bcc18a421f85fa0d52055c44d0155086e2268542842f1134216420f889a10ca0b8c47d02e1083623b817083bb11e40b841cf8a4605c20e3c46f02e107162388170838710740b841bb884205c20dbc52f02e1026604c8170836711a40b841af88ce05c20d2c46502e1064634181708147028c0b841878cde05c20c1c67302e10606239817082eb11d40b8408d811a05c2048c09102e1027604e817082d3110c0b84167888205c20aac30707d5054e13c801116b1053613e801112ed052e147801112d9051e190828682730a14008897a825b0a640088970821b148427440218022034409c82fd028e004414380b103ea00843e180ef2d461de41e8812d00360434124814b04b615d40a681710b3e54f457281850e564f820a5c1c30ec607d42a49179010a0db40c2953d2a5215bc2cf881f2a4a05c4a298012825b1d8c1a08175025a1d3c3a693e502ce51aa010c13905fa051c0fa85e904c6004414385e90a9217943c683e3259e006c0868249035e0ec41269345004216220a3c0b109c207d400887c301de1de4bbd825b0b9e003c9d285690e56061414a87988283071c0c14139802208ba09ac68902e104b634189b482471f2c058409f813e0212089c52b02e1042e38c84e082070b741064101826a03fe0b4808481fb090417b816481d716f411e84ce81bf013c21386b6805b11fc0b880df01d600b484640eb889e115c84540df88fe037c0b840e5a18e45fc18591d08197087c06540dfa3c2423c22891de8197088411183fe818b09a428a826a807f431c01f91d08183475401f90ca817f03ec1a0826081630ba462240af84c2454a054c767008200741a780ea81370dfc15a838b23a901e619c95a480ab1dd49d8959a80a30b7c161813e80770b5c0c44039801e3c5a001c09b000500b68ee845523c1007e8e190c30282424a009cc3d00220912005c02d0016004c02484cb0dc618fc21a8549003e040c10b80c1018a00ec01c85910b16110423381b70d82157c3ba403b8ae61d14211820e807300b400580130996451c37189910071004e00984e0806b09d40088c788027004c0058187039e05c2009c00b00260674019c71109c1004e00585830059002e005802d00a2011c01d85de801700cc02a802d00a200d412a836f02e2002c01d80850fda01e4296852b0552004c0a140798076451c0164055801600ec01684bf228d00ce0168051006a0954005803b010a093c01984bf01fe03f409d8392806b00b40288047001600ec042914711be177c24b84bf015218443448001005a002c25f80b10076021407e813b00a2125c05484e7006a46340ee805502e201e41ad8289152a2112054c02d049e0712028c00b00760214016831701fe014412780838e2e1382028c317005a01442d591d9001600ec07f91d122de030c31b96b10d4a00048a386cb0f56130c3d7911121c20154054836f07b20b0c0418a1c81530ac4005802d0076451c31b831701861eac88884970002)))) (q (q (ReplayFast.packedGroup 6 0x9ac02784f30482009c1768899054a191c11e82590142554401082f7046e019c9888171080e061c24783eb0e4a0aca013c04f0c8e096410785cf00da55440d18557004e07b2036c06d010a0b64125927f044a047427c406d80b602b2002c0a704da0a940278647047a096409f8005036e12ec257826901de083c2e48205084e0184125906d00fa0c12030c1c1248d001607b826d009e05ac07f800509e61f4c44c806105f1018e00280f7014e0a940278647047a0964036808900c6109c44c9311017f15e424c4063814e001404495510c8e013c07b82a5047a096442f824105da0bdc031840726210226aa88647009e09640db84bb02b6083c01381a303d101b6136813f00da056c003406d81ee029c152804f0c8e08f412c806d0b6a081c2138899004e019c2bc84990b2d01b600280a7054a013c11e825910be0224031806d0796170c1a3828f017d01b607b82eb05ee021493f82f9044e01b2031c2a50c8e08f412c811d00c6047c15582ed028e1954224408981ee029c1528647047a0964044806300ce033c17684070b2d033e152823d10be0902044c2a5047a029c42f800501ee013c12080f705d60bdc042834724fe182403682d8800b09b409f800502ae001a030c0f7014e0a940278647047a096405095510112083c0ec86eb022e173c0678938800b0a9411e80a701be09b407b80ef0226217c002804f04b2018408b82eb02161bac3dc927e822f170cbf6811680c30a9411e804f0c8e0964046805d00c2083c2e782030b91044e07b804f0c8e096410284271132023402e8061011215e4107816b080e49c412540ef82c6015a06fc26d027e037c0b1800681bf037c152804f0c8e0964077842700ba018408940ef84da03dc152800504b208f402780a701be173c077885f028d044e07b8259113215e40ea40ef84ca4fa42449389084d037e07b80a7054a013c323823d04b2083cb2981b7011a109c06f81470a36500413140a7814e0c3c27040a78c8e0964200824d02ce09b4152804f047a044c07784f30fa6061c01c80f10216196409e84ef02e2029c27f816f31d503be089864704b2100412681670b8e16cc13682a5009e08f418a8193064a060c09e8597031603ba18ac7870f1a098a089c24d0f0e1e341d2811304c509362e385b304da013c3238259041e04fc12684e10fa610ec187807b006a426c25f874f27ea08ba126c647009e083c270826d049a0c3e07b826b00710936cb9824c861b0cb403f42438f6e259c2dc85b30b7e1edc34a830d0d520e7c121430d8f6e0c343e596e0861b16e42d985c70b7e063c35487b7027e003400a87cb12ae0c3414e8950861b09740e982828487090c29b40c58002429c873868f0619002600480c4861b0024275430b80120fa2116c0090459039e00480e685cb002417240e180120382168c00905a10c260048c32860f002462a430580122d32181c009188d0c060048c3e85b700245fd41cf8322073c13c42978f66098a104c2710621049e0318126831305f431040fb89c2011e3078603060e19b408582db0cb2196c02384d306220a5c007804f01d6082410785cf09aa19142db848d0b2e13bc21480fb06ce443a023c6030cda042c32e818905ae180c3e991a70cda042c32e8189060e196c32c86b501d6011c07b80f1041200d4180420985fa08340e182f4831308240c44297852e134a180c4ef055b05bc8ab40358a1a00d214bd2b506210a1e0a19156850309ac2704255a63205ba07ed52d03d206f407e40b5816a004416e87170435094e49f8596845f050c115407f801201fa0f2c143229907261dc937481a30e942704045808a3e8204ec09d01a1062e2c981e502e1051e37f810a81df029c0b840d181221baa004c95d001102ee09a8774812b027c02b402181420a5a008c1c1050d0026008825301c608bc05d825b001246c40108177285603bc04a87bd0161025601081770392167c0e190b9128e2582004c01101a2004412980e3045e062c91688bf10420024124809501a6035ccce853c812b07d43ca801104a6038c05d825b04aa006c0c5922d117e19ac2cc8009049202540b79345030a4d64a1289db0e56103c0bb837127fe098a04ac2550036028404f8095027e0ab400380950112027c0a3816303ce055c269830106060a041b5893525b22002181c3870aaa1cacb1e81768603180c31a864105e73ebc01d42ad8aa2083cb298643276109567be81f585fa02c20c5c01104a61664071822f2a7a00240088255049102ee00480110492094c05d85030a2a144428380a109c2004c19b819102e102ee00880e3045e07d41298009049217c445f8821017604fca949179030a027c0c540bb8022094c07185f1117e20841178009049202ec037952904ab0614008818ba876034205dc01101c602ec0b780068177004400482490176455c1519035213640cc0f2915f23ea474c156919e8177004412984e104ea0954003859f0026058c0b0973d081e10448d887cb004202ec0bb80f52fb10026178818b027e00240e882118496001a0c5c2f103a20024125936f117e20842d08009002208bc0fa953d2f8208440c2818b2362034c00d802102ee0bf405d97d930561abc39586650f2d0ba632087d0852f06dc14b40b7816e05da171c2910ed500d628b8034858f059c0b8421f8c82087c18a42af897a) (q (ReplayFast.packedGroup 6 0x4ad4166801b003e0bf412c81c3012606acc06982701523fec27f8145216500ae00f81e50c8e001495a82cd05a60a8c02782590146022c3d6820f0b9e138407b84970aea5f5402382410216135424686eb0002465c8e1874721ca055c09895d10f7249d200fc00505fa4ad40278647047a096400f895d006212f425f84bb0056019c030806d036e027c107805904821d0ca9381ed0b1e06f437580cd05d6076c2f54061805600144ae806103de0f6c0f8406da56a12bc25d84bf097a191c02782fd047a05bc0df806d00b24b9c0d2817b052d01b60b781bf04b2549c0f6804b019602940ed871f0482086c13385ea80cf00ac00292b5003e00c425784bb097e12f44ae8647009e0bf411e825904d60e943e18241041e0164a93806702de012c0df80cb0d6620643ee84f880cf00ac018801f074a016400292b5097e12f44ae804f00c203f2025c16f0bce032c2e4402b800a4ad400f8031097612fc25e895d0c8e013c11e8259005609ac1d286850482083c3ba85372756163417682ef031e16240f3804a8057001495a801f006212bc25d84bf097a257417e804f0c8e08f412c802b0cea1344c3582412756066c13187710536076c06685c90b12012c11b811b0416042449c81ff2a69012e0b78221090d00c60188005256a012c0528135017616440b8404b800a4ad400f807700622574323804f05fa08f412c820f0b9e4eac025808f017a01b4044861500aa03dc03386852fce01943c8406780ce00aa044c647047a096424c9311015901de018895d003e0014323804f05fa4ad411e8259063215d42bc84c7096a022410793ab093200acc35829b04c6040498881db00ee1722044c499017500c6323804f000a0bf495a823d04b200c418c8089041e1344480980d014a05c438f81010b16542403b86b68113007c01884b5098e15e42ba831912ba013c00282fd256a08f412c85650e86549c4e28263053e076c2e480b3013e022403040b384b207b4080880f05ba06fc0de80c7023659fa056c1010f2203da036c5e70b6e05bc07b84d48063001400f80fb12ba4ad4027864704b201b410780590b9e1d0ca93805502aa03dc27f81bd2e9607b40b782d30bce521c0858031080501b600292b5003e03ec02782fd047a070c0528135301a09e40b8871f0b160ed4a8481ad02f6220cbf3810b048221bc3e1926a80cf1dc4988879080ab03ec26a848b02a9007e00292b5009e538400f8005256a191c02787ad014a015447e877500ce16442f9817080ab02940f881ed0be6062a00fc005256a191c02787ad014a541417e80b1047a09640368135003e00ac39588fd0abe07b4a9381b10b1e16540df81bd03161bac131816f0a0605840ed80cd04821abc95795bd0f3a07cc1e88907121e04bc9d182190be20e3a015d31504c5007e00292b50c8e013c3d6813500da029417e80b100360a8c05681ed11fa01549d885370eea1a342bb859102e209d4387816f01c6000447e80b30e6a0e64397802b2126007c09d872121c900ae1b0814d027247b401591e8816702cc8ed921b24420fd41a98909051502ce8fd88fd03d902b60df818b02de09d2053c2910526109c08483f707120f9a036c005256a191c02787ad00cf029409a95030eea23f40f84061800a191c02792b5081e01bc04f82cd014a1eb40338503097a0bc4476859f1182226c030845b087a450c00085fd226d019e04f80a502f2455a002c0050c8e013ca8287ad09c206444da8308800b2574002406384960b64110811909410016013800505f1009e136805680231dd40d78596800b09b4152804f0c8e08f412c80670022018c0e280a1012200140f3819903c6009c27f82b5091a02fc26a400584b2013c033801100c602440c080a1038a0014323826d054a08f4036831909fe042c0de82b503d60224248406d8022018c0c081c500ce191c027826d04b2138427984d51132122c246809d13020ddc29b406188ba15c423140058c8e013c030801100ce191c00282a5047a09640e281930366060411d886903ce1d8403681e109ca0fac351810a80db0a9412c876f07021c9427283eb0916172426a80f1233500464ae801109c1018e323804f00c365cc107401180ce191c027826d054a08f412c84f30022018c1078061016613fc37580cd0481018e008826d009e13cc00282a5047a09641d280630e1601b40b882410b2605a407b888303de0226065816e8023013c323830f0112083c03182fd002102260d1825503e100462e3826d009e13cc0338647000a0a9411e82590d461ed424f96c70f2626049fa8723041e0e9400884ff113901b61898ae90201019e00284bb0992131c2e784e100ce0904407965302162ba449040678c8e013c10780a104820404574806383220aea013d8eb00c5001627080272aa209b402784f3000a018c07882eb0481018e323804f04b21bac0e081ef013a664410740058fa609b402784f3004e55443238005014e0a9411e825902de0814441824105da0bac375806309765d12031c2a504b2018c24c88b480c7018c113810080c706fc1028af103d9009e002826d027e13843e980218286001a002c26d000a00840ab80568043008407b826d009e001403184f304820bac13587d3014e096404280270dd60b6493f40278042001403187d3023a0b3a010c26d014e03dc00280630fa6) (ReplayFast.packedGroup 6 0x7e427040c7a6f205da060d4c702ed02fe2238176817b0ea497540bb8752186a05acfb702ed02ce9f78176815f0ea498740ad87521c02055c57709c102a638784e0814f1c1c27040998dea1382044c6ef09c1020637684e080f308140bb40778aba1382039c67909c101c61e5817680d70f340bb4065a45e05da030c3a904c1016e1d4896680b30f840bb403d81ae001a00fc01909c20e94007803d0ac2082409f807b0a3a01641868241003e422202cc00f007a1584188800f007a09c409f827b0c76006427083a5090e015e15b809a807b00fc01e800f003213842ba82410456007c86c9143026e42ca01ec95d135a00f4032404781c605ba01ec7cb001e15d412087170012280c28e89ad003225740b78143007a1d8c3b0875d0212259c447801f01b6040a01ec95d0032003c2ba824100120dcc28e816f0bce00f40649311025500f64ae80190286003c2ba83110e2e0e9428e816f037e179c0048597008e00f402981e731a6258417a40538b2e07b405a8053127d00f6007895d0032050c0b785e7037e0e942ba87170622011c141803d090d011e00c87e90eea09b41bd81ed00e602aa01fc51d09c100e60de974b0336165c17a98d2804722d4055400f801600e402082590032010c4ae806f0a06008c0b78143037e003c01f80d30dce0e0c00a83ff07a2053c03f880d110a0fe2021c32b00fd00fe27087150481003e00c80390c2e25740b78143037e138400784c105d21a843208709031a010a007c01912ba050c36a84e10a3a007c007816f037e280c01f823507a200e430b895d018200641d2845305e221e403f40438d22179c082869529920814314804280730bf401486d50622246c26086a1048a25740da4023804600a436a85dc804700e401187150cc900e600c86e7018613142f040238cca087c8574019850213844d68057063a01643e98039008e01ac00784d30d861ae4038800b00c2016c020854b05d2027c04582cd05f205ac08c86cd0dd605cc24c80190c56008c2e1896680e3015c023800f302d016e02b8047001e134c03587d3063a0164005806100820ba402d809f05f205aa02dc05b02ae0464ae886ea80db0d44862920324020c2c8ff406b80b2015c3e98047001e134cc0b806100160ba404f824b01021b340b540478aea011a02cc05700b201a614a804680cf084412581d7027d019617e826280b3015c27087d3001e134c03287110636016415882a703be186c34886cd04fe0234050801d0b9e06a4033824b02d5019e27c83b9067501962708057001e605c02c82b101461b4a02bc0f700ae0574005405780ae03dc270806502da185c388839680cb03dc1c1800a80af138407b800f001605740328057001501961ac80a280c702840ee4047808e134a02bc15d00ad0186b0d80e5089e58ca02cc0990376065a02ac8b50265013e05180fe809b101c2224049a6e205da01bc46d024d00c618b83b90f7500ae0328068804b00140284009801200140e381c500a100260028025006205841888037009a0d7c0048005004a00c40b0802a8063013c026803112ba009412a81428087179c49c94c68063010c027402b8e2a0c42012c005004a00ac01b831680570094002804906350096018800500c6009402a80590c86085c3a787430f8600ac1dc83c303920b948a94059800a00c44314025800a0d7c012804900620014004c3110c7e00249e18216805708e400d874f07090096031825d00b200c44ae8005004a1bac0158693023a049410d402b800a25740188063004a00ac030801a805708e406a835b268a59840a44025804a00ac1a3817f003607ac06a402b839a006c0158384804b00941dc948680c7018c0248059000a5b24188406380b200141af905480c300ac1c34059801a00dc002804f01da0c42018c04d006e00c4026805528fa00dc002831102be014202ac00506bd013e01b8031800a0d7c0184047800a0c4201bc63f055d00c61888317009205d2015c74f0511007e064801180b604aa004c7ad00920cf2002c95d0056002400f8005028601c41434005803e002401589ad000a4ad417e82630062143c34282dd0cba00dc0278647047a096407b80ed2a0a1eb40b885930b22162c03580110dd61d0c2af815508125214213820126460b0201bc22f0482021408092750242092a018c005256a0bf44d682630d0a013c323802b0012007c11e8259063215d42bb81f7045e021408087ad00f214dc03182c704bd00ae184804f0c8e001417e801f00124ad411e8259135a098c38b82dd276200ac01880a70e865f4ca82402b839600aa018c2d1049602ba015c7630bce00ac2cb87ad034900ae0e585e7097e08bc0db826b04ca098c3b1828d05c6094a004c005003e4ad40278647047a096416982cd001259d425e84bf097612bc0e28241041e00ac116876327621d0c01885e70462072c45a96b905f200dc1a24031845a1d8c1258fc7116a04cc140402b83ca0a02004c647000a4ad416682fd003e013c004828701461eb410785cf005600c411691f4806303dc118876b0c8a098a015c24b22ad00263238005256a0b4c00f804f005608b43b187750012028c3d6820f01ee173c3a1829500a9002601580050036007c0188009073a084c28a82728063007c0a18005005608b43b1804f256a0b4c3ba8031006a452c0994031800a))) (q (ReplayFast.packedGroup 6 0x4005815d02c600240ab8617001a0904174804f12ba000c0a8400d817607ec085400185fa2574000800d046e0bc400786fd027e0b0c4d6859f01b60e84ac5400f8492003c00182f104b616842f788c1113602c433182c3135a0b1403e80db045211842bf9620801b257416d82f12ab600164d6830280030004002815d0622029c0018001000a0574188831b0212003403b80110c1e00543d680a305e500560028163002200040ae801500750046000800502ba0c4418d8109003a0c74008891322f60cea00ac3110636042400a807701560c74307854d05423ebc04f80a3002e013406d806c802f0074006811d25d2041400b80cd108e158c0d4400580a200060008005033a001412c816302ba055c0208019014202341538023003e042c05589ad014601040b1825902ba055c050808d054e007c08596cf12ba028403382b903a6016a00fc0a7003e008412040238032028c02082590c06183c008828280431a9c381833701bd007e3e487b907fe019a00cc019135a006c0ae8163000a036c0368061046e00141ab807f073a0c1200cc259002209b4307813f1542026a000c00502c60aa40b0815b05aa02a4001834b06520dbc00080c501ea045490590c7059219ec07040118022058c0ae824106361abc17e80cf000a02c44d680db057e01b40308303047e4f4c50482f08023038c00886a707d6197400c826d013604fa00cc0a702010046001801102ae058c05e810b09fa1abc17e80b10efa0ca4009807f09061e6c483890f1fbe4e8c16d823f046e0bc49b78304802300443f5813f04da00640858161062100664dc96c105aa03fa008c0ad01aa03b405480fe8013000c17e88672c36088c01740038012008c00180688013257401180090032007c01a802b01e2004414a837d01f226b40148021028604fc04984ff0d7e039c86c402980220294048809d027e06f4186803d068a0ffc0f3804702e618b400d401f8056000c00f8117005204fc7d7809a805300ac0048019005205e405240298006008c14a80290112178c015837d01e203e400c802d0ede00c407282770b0a0152018c5e3006e2a3495c402d8046007c9d880ef0a6d00ae00f8023004a002400f8003003205e40cb40098006007c0118019055a00ac0048051000a426c016813b048e089c8ab40098006007c0118295005200ac3dc80f101f20df400c82ad08da0a1c01980590012069c018833b03ce209401d96870429002601580030032008c1568295050e03c407c837d08da00a43dc803300b201e4002831305f601ac004837522720622004c023000a000c00c82ad052a0a1c07880f906fa11b44b081eb0006006401182ad052a007c14380f101f20df4236802b00521ee417e803300f20c4c00282fb00d6609c075824f0162034c11387750b220834004813f0832006c0948300806700a4011801f05fa000c080805b000a03ac12789a1276202bc4b098268057000c00c8023055a0a54143802b004603c407c837d08da00a400f80330182019403c8039062600fcb43803a807f0b5c02888250b9a079c07d40398046000c0388317000a0bea019c00301b64802015c02301e203e414a837d08da00a404c87b50066008c078801f0032030403c8071002204ac189802a806700a4040809900460a5400f8003063e00141b5819d1262223a014c003003e042c14a8023803e000c06c8029032e008c0528091027e09f414e809a8047008c4ae80190286450a014c0d9003e000c1a880238086006200fc95d0006006400f85e70dfa01cc161813f00f600a48e98517006a0b9c0649089201a00cca6b802280530c3400c401f92ba00640b78007001f1bf409f40038032000c09f80d100f60c348448019003e003c07c8003027e03440418056801301ec186814f0166203446188ed0515000e4ae801f001e1314078837d000600a401c800903e216241f296048013003c00f80f9098a0df4078801902de11b42f380390052000c00d80d1007e0bf405884b30986309437e81ed030a002491a804b00a61ddc3b18f51060d002616e801f001e03e4262837d01e211b40f68009217206843b783be807300a400f800f000613141be82fd0966130c07c80f10012006404786eb0a9e00e40b781e7009615a4a4381db0dfa1acc3938317301a09c407b80be807300a400f800f01e2131407c8003007e0bf41be808f0dd6006c01c82d306260b348a18001227a44dc8ac819f229900e62a78251229205f41ae876f007100a600f800f0006034417e84c301f2002400c80cb0266017c014813300ba30bc02f8143003609c4c53838d2c8645343ae83950459032e04180190286034400483788007003c136811f003e003c00c800301f209b4068813300be00a604182d68007003c1368029054a007c262837d098603e40788019024605bc0928003011e1bac065854f0205049600781588247003c136811f001e007c07880f9098a0df404798eb0dd5047e04182de8013003c004411d8752090c270411b8246138208cc1cf09c1045e8d384e082270ac4270410d8a4e05da084c3a92d91000e0018176820b0ea417f41038752063a080c3a9037103f6118817681f705040bb40f787521ff2077c49509c103961d184e081c713841d4855a81bf0ea441540db87520b4206bc4e1021a05da06ac3a915d1033e24284e08193) (q (ReplayFast.packedGroup 5 0x4ccc003872b059604fa004c003000a17a417e80b10002002c006800901ba0ca2006c2fd016200041ea9029208a5d5419681948017000c00282fd0162000400583d5141240a4822890927a65d54196872b0d5e0c4418b813f0f2e030c022400b85fa02c400280c7021a5ff416d40098002031c0b78026800f606c000c9ad001e000c194800905c200040039157027e144400640098026000400a810700160c740b28009000e04fc04b808b068a072c1844009802a041c000800b02d60aa40b2806f0b3e39e4460889b2f0610542028507283e189421c8483117a22a4271937b025e002400b807e801700540048507090601fc00080d300220aa473c8439117a22fc09788a926f621f4271924d080a104c20a800b002f09bc181830505b6052cad893c70531002e241850701a600040048015020e00441548e79117e21f425686af06fa057c182800b00920c22005c00100fe001c09f86bf01b6002c07980ed084a11b437582bd05221864191801a802b141c0008015003100262838001002e041c00a82a901420214069801d0bda15c4a4688ab001221f4a7b401d802a141c45e88bf115221f4a46924d086e103c03140178a0e120c000801d0b3e39e400a88bd117e21cc43e8017004212b400f815f004a008c0df98db046602d40f983d103ea1df4c5683b31ed6044480540258002007400b807f0a0e39e445e88bf10fa00849268483003e057c21c88a909c610542098405002a167c0fa830307ae35ac1c881fd0eb251840a6810e80470004a308cb280430004069801f812a059200bc59f02d6034c00b401d80020aa414240198552455a00bce791182226c45f887d117a22a42888483002a51d425681070dbe1abc0b689450215005635680868023141c8ab4001861226b41818001135a003c0088015002e0c1411b82e505fa02c428385f1117e4d9403a8019003a006c48480e90e56035c180401d816e354c0c294a50601005e0088001002e08dc059812102a5005e4d68303001e17a417e80b1002a092c00b88bf10fa22f49bd812f135a0b943bc8075293e15f408d875b0eb21b7c00c851105b6004c0a5812d270e087417086b10b4e041c25480b909fa103c208872b0b624e94180401981420b0c0128008802f000c00785f11cf20b1405093b1001223f4a1d401580060ca2008c003065200441848001001e17a40e8824b016604840094011801e17a49b788bd115200040e8824b0022021c08380b30611004600785e926de22f4454800103a2092c15482c3061217a405980fd020e095c0b8400f92ba0bc2006c0a302310026161811280030004005815d00120c4405d831a8013) (ReplayFast.packedGroup 1 0x7f001e0c2400185e905fa02c400080050012006c4d68329309e22fc46493651112)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39301 : (runProg 6 (evenMask 217) (s39301,get4 s39301 0) p39301).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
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
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2171 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [29] [40, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 29] [40] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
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
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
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
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  intro h16 h23 h27 h30 h46 h56 h64 h78 h87 h88 h92 h94 h108 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s39301 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3380,Z6432,(R u1 Z3 1)⟩,⟨(R u109 Z657 109),(R (R Z4396 u23 23) u87 87),(R (R Z7770 u30 30) u94 94),(R u109 Z657 109)⟩,⟨(R (R (R Z1672 u88 88) u92 92) u94 94),(R Z5068 u78 78),(R (R (R Z1672 u88 88) u92 92) u94 94),(R (R (R Z1672 u88 88) u92 92) u94 94)⟩,⟨(R u49 Z2505 49),(R (R Z5532 u23 23) u87 87),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z164,Z3615,Z6801,Z164⟩,⟨Z932,(R Z4574 u56 56),Z932,Z932⟩,⟨Z1890,(R Z5186 u78 78),Z1890,Z1890⟩,⟨(R u124 Z2669 124),Z5637,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R Z297 u78 78),Z3861,(R Z7186 u16 16),(R Z297 u78 78)⟩,⟨Z1098,(R (R Z4813 u23 23) u87 87),Z1098,Z1098⟩,⟨Z2048,(R Z5281 u56 56),Z2048,Z2048⟩,⟨(R Z2838 u87 87),Z5769,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4152 u78 78),(R (R Z7455 u30 30) u94 94),(R u65 Z449 65)⟩,⟨(R (R Z1356 u92 92) u94 94),Z4943,(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u43 Z2223 43),(R Z5404 u56 56),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u109 Z3134 109),(R Z6040 u16 16),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3452,(R Z6540 u92 92),(R u65 Z30 65)⟩,⟨Z752,(R Z4422 u27 27),(R (R Z7794 u30 30) u94 94),Z752⟩,⟨Z1770,(R Z5089 u78 78),Z1770,Z1770⟩,⟨(R u49 Z2523 49),(R (R Z5551 u23 23) u87 87),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z185,Z3665,(R (R Z6853 u30 30) u94 94),Z185⟩,⟨(R Z988 u87 87),Z4688,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1955,(R (R Z5208 u23 23) u87 87),Z1955,Z1955⟩,⟨(R u113 Z2714 113),(R Z5663 u27 27),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z335,Z3910,(R (R Z7261 u30 30) u94 94),Z335⟩,⟨(R (R Z1145 u88 88) u94 94),(R Z4839 u27 27),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z2080,(R Z5309 u56 56),Z2080,Z2080⟩,⟨(R u113 Z2928 113),Z5809,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z500,Z4203,(R (R Z7534 u30 30) u94 94),Z500⟩,⟨Z1430,(R (R Z4971 u23 23) u87 87),Z1430,Z1430⟩,⟨(R u43 Z2249 43),(R (R Z5430 u23 23) u87 87),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u128 Z3186 128),Z6184,(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3500,(R (R Z6592 u30 30) u94 94),(R u65 Z64 65)⟩,⟨Z820,(R Z4475 u27 27),Z820,Z820⟩,⟨(R u107 Z1818 107),(R (R (R Z5110 u23 23) u78 78) u87 87),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2555 113),(R (R (R Z5573 u23 23) u56 56) u87 87),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3760,(R Z6976 u88 88),(R u65 Z225 65)⟩,⟨Z1004,Z4735,Z1004,Z1004⟩,⟨Z1983,(R (R Z5230 u23 23) u87 87),Z1983,Z1983⟩,⟨Z2770,(R Z5707 u27 27),Z2770,Z2770⟩⟩,⟨⟨Z365,Z4053,(R (R (R Z7333 u16 16) u88 88) u92 92),Z365⟩,⟨Z1281,Z4897,Z1281,Z1281⟩,⟨Z2099,Z5347,Z2099,Z2099⟩,⟨(R u124 Z2973 124),Z5855,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u107 Z547 107),Z4252,(R (R (R Z7634 u30 30) u88 88) u94 94),(R u107 Z547 107)⟩,⟨Z1509,(R Z5001 u27 27),Z1509,Z1509⟩,⟨(R u109 Z2324 109),(R Z5477 u56 56),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u128 Z3294 128),(R (R Z6256 u16 16) u92 92),(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3555,(R Z6736 u88 88),(R u65 Z118 65)⟩,⟨Z883,(R Z4510 u27 27),Z883,Z883⟩,⟨Z1862,(R Z5143 u78 78),Z1862,Z1862⟩,⟨Z2626,Z5603,Z2626,Z2626⟩⟩,⟨⟨Z268,Z3800,(R (R (R Z7109 u30 30) u88 88) u94 94),Z268⟩,⟨Z1042,(R Z4772 u27 27),Z1042,Z1042⟩,⟨Z2015,(R Z5251 u27 27),Z2015,Z2015⟩,⟨Z2801,Z5741,Z2801,Z2801⟩⟩,⟨⟨Z394,(R Z4108 u56 56),(R Z7399 u88 88),Z394⟩,⟨Z1311,(R Z4920 u78 78),Z1311,Z1311⟩,⟨Z2199,Z5375,Z2199,Z2199⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z5982 u88 88),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨Z592,(R (R Z4370 u23 23) u87 87),(R Z7673 u88 88),Z592⟩,⟨Z1610,(R Z5038 u56 56),Z1610,Z1610⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z5513 u23 23) u87 87),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3321,Z6320,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3388,(R (R Z6456 u88 88) u92 92),(R u1 Z18 1)⟩,⟨(R u109 Z664 109),(R (R Z4402 u23 23) u87 87),(R (R Z7776 u30 30) u94 94),(R u109 Z664 109)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R (R Z5074 u23 23) u78 78) u87 87),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2509 113),(R (R Z5537 u23 23) u87 87),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z172,Z3619,(R (R (R Z6820 u30 30) u88 88) u94 94),Z172⟩,⟨(R (R Z957 u23 23) u27 27),Z4587,(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨(R u109 Z1918 109),(R (R Z5194 u23 23) u87 87),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u124 Z2674 124),Z5645,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z307,Z3874,(R Z7217 u92 92),Z307⟩,⟨Z1105,(R (R Z4817 u23 23) u87 87),Z1105,Z1105⟩,⟨Z2053,Z5290,Z2053,Z2053⟩,⟨Z2869,Z5778,Z2869,Z2869⟩⟩,⟨⟨Z466,(R Z4168 u78 78),(R (R Z7492 u30 30) u94 94),Z466⟩,⟨Z1397,Z4950,Z1397,Z1397⟩,⟨(R u107 Z2234 107),Z5411,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u109 Z3143 109),Z6078,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3458,(R Z6558 u92 92),(R u1 Z36 1)⟩,⟨Z764,Z4440,Z764,Z764⟩,⟨Z1775,(R Z5095 u78 78),Z1775,Z1775⟩,⟨(R u49 Z2527 49),(R (R Z5557 u23 23) u87 87),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z189,Z3680,Z6895,Z189⟩,⟨Z992,Z4701,Z992,Z992⟩,⟨(R Z1964 u46 46),Z5216,(R Z1964 u46 46),(R Z1964 u46 46)⟩,⟨(R u113 Z2725 113),(R Z5671 u27 27),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z348,(R (R Z3996 u23 23) u87 87),(R (R Z7295 u16 16) u88 88),Z348⟩,⟨Z1213,Z4857,Z1213,Z1213⟩,⟨Z2085,(R (R (R Z5328 u23 23) u27 27) u87 87),Z2085,Z2085⟩,⟨Z2942,(R Z5819 u56 56),Z2942,Z2942⟩⟩,⟨⟨(R Z507 u78 78),(R Z4207 u27 27),Z7586,(R Z507 u78 78)⟩,⟨Z1466,(R (R Z4977 u23 23) u87 87),Z1466,Z1466⟩,⟨(R u45 Z2311 45),Z5435,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3211,Z6202,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3506,Z6610,(R u65 Z68 65)⟩,⟨(R Z825 u78 78),(R Z4482 u27 27),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u107 Z1830 107),(R (R Z5115 u27 27) u78 78),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2575,(R (R Z5579 u23 23) u87 87),Z2575,Z2575⟩⟩,⟨⟨(R u65 Z232 65),Z3764,(R (R Z7003 u30 30) u94 94),(R u65 Z232 65)⟩,⟨Z1008,(R Z4747 u56 56),Z1008,Z1008⟩,⟨Z1987,(R Z5235 u27 27),Z1987,Z1987⟩,⟨Z2776,Z5715,Z2776,Z2776⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4067 u23 23) u87 87),(R (R Z7343 u16 16) u92 92),(R Z375 u16 16)⟩,⟨Z1287,(R Z4904 u78 78),Z1287,Z1287⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5357 u27 27),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u124 Z2985 124),Z5862,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4266 u27 27),(R (R Z7647 u88 88) u92 92),(R u107 Z556 107)⟩,⟨(R Z1515 u94 94),Z5010,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2328 109),Z5489,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u128 Z3298 128),(R Z6264 u16 16),(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3566,(R (R Z6767 u16 16) u88 88),(R u65 Z128 65)⟩,⟨Z907,Z4533,Z907,Z907⟩,⟨Z1867,(R Z5149 u78 78),Z1867,Z1867⟩,⟨(R (R Z2653 u56 56) u60 60),Z5608,(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨Z272,Z3816,(R (R Z7139 u30 30) u94 94),Z272⟩,⟨(R Z1068 u23 23),Z4788,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z2021,(R Z5257 u27 27),Z2021,Z2021⟩,⟨(R (R Z2811 u23 23) u56 56),(R Z5748 u56 56),(R (R Z2811 u23 23) u56 56),(R (R Z2811 u23 23) u56 56)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4126 u78 78),Z7406,(R Z402 u88 88)⟩,⟨Z1321,(R Z4925 u27 27),Z1321,Z1321⟩,⟨(R Z2203 u108 108),Z5382,(R Z2203 u108 108),(R Z2203 u108 108)⟩,⟨(R u107 Z3042 107),(R Z5992 u92 92),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z613 u108 108),(R (R (R Z4375 u23 23) u27 27) u87 87),(R (R Z7700 u30 30) u94 94),(R Z613 u108 108)⟩,⟨(R Z1620 u87 87),Z5045,(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨Z2435,(R (R Z5519 u23 23) u87 87),Z2435,Z2435⟩,⟨Z3327,(R Z6362 u92 92),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3399,(R Z6464 u88 88),(R u65 Z22 65)⟩,⟨(R (R (R Z695 u16 16) u30 30) u46 46),(R (R (R Z4407 u23 23) u56 56) u87 87),(R (R Z7782 u30 30) u94 94),(R (R (R Z695 u16 16) u30 30) u46 46)⟩,⟨Z1742,(R Z5078 u78 78),Z1742,Z1742⟩,⟨(R u113 Z2513 113),(R (R Z5542 u23 23) u87 87),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z176,Z3635,(R (R Z6830 u30 30) u94 94),Z176⟩,⟨Z970,Z4616,Z970,Z970⟩,⟨(R u109 Z1931 109),Z5198,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2687 49),Z5652,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z321 u23 23),Z3879,(R (R (R Z7229 u30 30) u88 88) u94 94),(R Z321 u23 23)⟩,⟨Z1114,(R (R (R Z4822 u23 23) u56 56) u87 87),Z1114,Z1114⟩,⟨Z2060,Z5298,Z2060,Z2060⟩,⟨(R u128 Z2877 128),(R Z5784 u56 56),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨Z477,(R (R Z4176 u56 56) u78 78),(R Z7507 u88 88),Z477⟩,⟨(R Z1408 u92 92),Z4960,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2238 107),(R (R (R Z5419 u23 23) u27 27) u87 87),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u109 Z3151 109),(R (R Z6134 u30 30) u94 94),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3467,(R (R Z6576 u30 30) u94 94),(R u1 Z40 1)⟩,⟨Z774,Z4452,Z774,Z774⟩,⟨Z1780,(R (R (R Z5102 u23 23) u78 78) u87 87),Z1780,Z1780⟩,⟨(R u49 Z2531 49),(R (R (R Z5562 u23 23) u56 56) u87 87),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z193,Z3708,(R (R Z6920 u16 16) u88 88),Z193⟩,⟨Z996,Z4708,Z996,Z996⟩,⟨Z1972,(R (R Z5222 u23 23) u87 87),Z1972,Z1972⟩,⟨Z2751,(R Z5685 u27 27),Z2751,Z2751⟩⟩,⟨⟨(R Z352 u87 87),(R Z4003 u27 27),(R Z7302 u16 16),(R Z352 u87 87)⟩,⟨(R (R Z1223 u23 23) u56 56),Z4867,(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨Z2089,(R (R Z5333 u23 23) u87 87),Z2089,Z2089⟩,⟨Z2956,(R Z5834 u56 56),Z2956,Z2956⟩⟩,⟨⟨Z512,Z4224,(R Z7593 u92 92),Z512⟩,⟨(R Z1489 u30 30),Z4986,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 Z2315 109),Z5442,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3236 u64 64),(R Z6236 u16 16),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨Z87,Z3524,Z6676,Z87⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4493 u27 27),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1850,(R (R Z5127 u27 27) u78 78),Z1850,Z1850⟩,⟨(R u113 Z2602 113),(R (R Z5586 u23 23) u87 87),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z244,Z3771,(R (R Z7007 u30 30) u94 94),Z244⟩,⟨Z1025,(R Z4753 u78 78),Z1025,Z1025⟩,⟨Z1991,Z5242,Z1991,Z1991⟩,⟨Z2780,Z5723,Z2780,Z2780⟩⟩,⟨⟨Z380,Z4084,(R (R Z7360 u16 16) u92 92),Z380⟩,⟨Z1299,(R (R Z4909 u27 27) u78 78),Z1299,Z1299⟩,⟨Z2155,Z5363,Z2155,Z2155⟩,⟨Z2989,Z5960,Z2989,Z2989⟩⟩,⟨⟨Z565,Z4284,(R (R (R Z7653 u30 30) u88 88) u94 94),Z565⟩,⟨Z1572,Z5015,Z1572,Z1572⟩,⟨(R u109 Z2361 109),(R Z5495 u56 56),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u128 Z3305 128),(R Z6278 u16 16),(R u128 Z3305 128),(R u128 Z3305 128)⟩⟩⟩,⟨⟨⟨Z146,Z3585,(R Z6775 u16 16),Z146⟩,⟨Z922,Z4546,Z922,Z922⟩,⟨Z1876,(R Z5155 u78 78),Z1876,Z1876⟩,⟨Z2661,Z5615,Z2661,Z2661⟩⟩,⟨⟨Z283,Z3823,Z7152,Z283⟩,⟨Z1088,Z4797,Z1088,Z1088⟩,⟨Z2032,(R Z5264 u56 56),Z2032,Z2032⟩,⟨Z2818,Z5754,Z2818,Z2818⟩⟩,⟨⟨Z406,(R (R (R Z4135 u23 23) u78 78) u87 87),(R Z7428 u88 88),Z406⟩,⟨(R Z1330 u30 30),Z4931,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u43 Z2212 43),Z5390,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u128 (R u124 Z3083 124) 128),Z6000,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R (R Z617 u92 92) u108 108),(R (R Z4380 u23 23) u87 87),(R (R (R Z7733 u30 30) u92 92) u94 94),(R (R Z617 u92 92) u108 108)⟩,⟨(R Z1624 u87 87),Z5050,(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z5523 u23 23) u27 27) u87 87),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3352,Z6382,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3433,(R (R Z6498 u30 30) u94 94),(R u65 Z26 65)⟩,⟨(R Z747 u16 16),(R (R Z4416 u23 23) u87 87),(R (R Z7788 u30 30) u94 94),(R Z747 u16 16)⟩,⟨Z1755,(R Z5083 u78 78),Z1755,Z1755⟩,⟨(R u113 Z2517 113),(R (R Z5546 u23 23) u87 87),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z180,Z3652,(R (R Z6849 u30 30) u94 94),Z180⟩,⟨(R Z983 u87 87),Z4673,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1947,Z5202,Z1947,Z1947⟩,⟨(R u49 Z2700 49),(R Z5656 u27 27),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z328,Z3883,(R Z7252 u92 92),Z328⟩,⟨Z1140,Z4833,Z1140,Z1140⟩,⟨Z2076,(R Z5303 u56 56),Z2076,Z2076⟩,⟨(R Z2889 u88 88),(R Z5798 u56 56),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z488,Z4193,(R Z7525 u92 92),Z488⟩,⟨Z1412,(R (R (R Z4967 u23 23) u27 27) u87 87),Z1412,Z1412⟩,⟨(R u43 Z2243 43),(R (R Z5425 u23 23) u87 87),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),Z6152,(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3493,(R (R Z6584 u30 30) u94 94),(R u1 Z44 1)⟩,⟨Z809,(R Z4470 u27 27),Z809,Z809⟩,⟨(R u43 Z1789 43),(R (R (R Z5106 u23 23) u78 78) u87 87),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2551 113),(R (R (R Z5568 u23 23) u56 56) u87 87),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3735,(R (R Z6937 u30 30) u94 94),(R u1 Z201 1)⟩,⟨Z1000,Z4729,Z1000,Z1000⟩,⟨Z1979,(R (R Z5226 u23 23) u87 87),Z1979,Z1979⟩,⟨Z2763,(R Z5693 u27 27),Z2763,Z2763⟩⟩,⟨⟨Z357,Z4032,(R Z7315 u16 16),Z357⟩,⟨Z1254,(R Z4885 u56 56),Z1254,Z1254⟩,⟨Z2094,(R (R Z5339 u23 23) u87 87),Z2094,Z2094⟩,⟨Z2966,Z5846,Z2966,Z2966⟩⟩,⟨⟨(R u43 Z525 43),Z4236,(R (R Z7599 u30 30) u94 94),(R u43 Z525 43)⟩,⟨Z1503,(R Z4992 u27 27),Z1503,Z1503⟩,⟨(R u109 Z2320 109),(R Z5460 u56 56),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u128 Z3246 128),(R (R Z6246 u16 16) u88 88),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3547,(R Z6715 u16 16),(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4505 u27 27),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1858,(R (R Z5136 u27 27) u78 78),Z1858,Z1858⟩,⟨(R u113 Z2612 113),(R Z5593 u27 27),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z261,Z3794,(R (R (R Z7059 u16 16) u30 30) u94 94),Z261⟩,⟨(R Z1038 u88 88),(R Z4766 u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1995,(R Z5247 u27 27),Z1995,Z1995⟩,⟨Z2784,Z5731,Z2784,Z2784⟩⟩,⟨⟨Z386,Z4103,(R (R (R Z7365 u16 16) u30 30) u94 94),Z386⟩,⟨Z1306,(R Z4914 u78 78),Z1306,Z1306⟩,⟨(R Z2177 u46 46),Z5371,(R Z2177 u46 46),(R Z2177 u46 46)⟩,⟨(R u43 Z3011 43),Z5972,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R Z587 u16 16),Z4312,(R (R (R Z7657 u30 30) u88 88) u94 94),(R Z587 u16 16)⟩,⟨Z1588,Z5027,Z1588,Z1588⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z5505 u56 56),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u128 Z3314 128),(R Z6304 u88 88),(R u128 Z3314 128),(R u128 Z3314 128)⟩⟩⟩,⟨⟨⟨Z159,Z3595,Z6788,Z159⟩,⟨Z927,Z4557,Z927,Z927⟩,⟨(R Z1885 u108 108),(R Z5173 u78 78),(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨(R u124 Z2665 124),Z5626,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z292,Z3845,(R Z7177 u16 16),Z292⟩,⟨Z1093,Z4808,Z1093,Z1093⟩,⟨Z2043,Z5272,Z2043,Z2043⟩,⟨Z2830,Z5760,Z2830,Z2830⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4142 u27 27) u78 78),(R Z7447 u92 92),(R u65 Z434 65)⟩,⟨Z1343,Z4936,Z1343,Z1343⟩,⟨(R u43 Z2217 43),Z5396,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u45 Z3108 45),Z6016,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u45 Z627 45),(R (R Z4384 u23 23) u87 87),(R (R (R Z7737 u30 30) u92 92) u94 94),(R u45 Z627 45)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z5057 u78 78),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2491 49),(R (R (R Z5527 u23 23) u27 27) u87 87),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3372,(R (R Z6414 u30 30) u94 94),Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3382,Z6444,(R u1 Z4 1)⟩,⟨(R u109 Z659 109),(R (R Z4397 u23 23) u87 87),(R (R Z7771 u30 30) u94 94),(R u109 Z659 109)⟩,⟨Z1678,(R (R Z5069 u56 56) u78 78),Z1678,Z1678⟩,⟨(R u113 Z2506 113),(R (R Z5533 u23 23) u87 87),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z165,Z3616,(R Z6808 u92 92),Z165⟩,⟨Z933,Z4584,Z933,Z933⟩,⟨(R u45 Z1892 45),(R (R Z5188 u56 56) u78 78),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u124 Z2671 124),Z5638,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R Z298 u78 78),Z3866,(R (R Z7193 u30 30) u94 94),(R Z298 u78 78)⟩,⟨Z1099,(R (R (R Z4814 u23 23) u27 27) u87 87),Z1099,Z1099⟩,⟨Z2049,Z5283,Z2049,Z2049⟩,⟨(R Z2839 u87 87),Z5774,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z455,(R Z4156 u78 78),(R (R Z7456 u30 30) u94 94),Z455⟩,⟨(R Z1357 u92 92),Z4945,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u43 Z2224 43),Z5407,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u109 Z3137 109),(R (R Z6066 u30 30) u94 94),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3454,(R Z6548 u92 92),(R u65 Z31 65)⟩,⟨Z753,(R Z4423 u27 27),Z753,Z753⟩,⟨Z1771,(R (R Z5090 u27 27) u78 78),Z1771,Z1771⟩,⟨(R u49 Z2524 49),(R (R Z5553 u23 23) u87 87),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z186,Z3670,(R Z6885 u16 16),Z186⟩,⟨Z989,Z4690,Z989,Z989⟩,⟨Z1956,Z5209,Z1956,Z1956⟩,⟨(R u113 Z2718 113),(R Z5664 u27 27),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z341,(R (R Z3918 u23 23) u87 87),(R (R Z7263 u30 30) u94 94),Z341⟩,⟨(R Z1146 u94 94),(R Z4844 u27 27),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2081,Z5312,Z2081,Z2081⟩,⟨(R u113 Z2930 113),Z5810,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z501,Z4204,(R (R Z7535 u30 30) u94 94),Z501⟩,⟨(R Z1434 u27 27),(R (R Z4973 u23 23) u87 87),(R Z1434 u27 27),(R Z1434 u27 27)⟩,⟨(R u43 Z2251 43),(R Z5431 u27 27),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u128 Z3195 128),(R Z6186 u88 88),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3501,(R (R Z6594 u30 30) u94 94),(R u65 Z65 65)⟩,⟨Z821,(R Z4476 u27 27),Z821,Z821⟩,⟨(R u107 Z1819 107),(R (R (R (R Z5111 u23 23) u56 56) u78 78) u87 87),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2556 113),(R (R Z5575 u23 23) u87 87),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3761,(R (R (R Z6992 u30 30) u92 92) u94 94),(R u65 Z226 65)⟩,⟨Z1005,(R (R Z4737 u23 23) u87 87),Z1005,Z1005⟩,⟨Z1984,(R (R (R Z5231 u23 23) u56 56) u87 87),Z1984,Z1984⟩,⟨Z2772,Z5709,Z2772,Z2772⟩⟩,⟨⟨Z366,Z4055,(R (R (R (R Z7334 u16 16) u30 30) u88 88) u94 94),Z366⟩,⟨Z1283,(R Z4899 u56 56),Z1283,Z1283⟩,⟨Z2100,Z5351,Z2100,Z2100⟩,⟨(R u124 Z2975 124),Z5856,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4257 u23 23) u87 87),(R (R (R (R Z7643 u30 30) u88 88) u92 92) u94 94),(R u107 Z548 107)⟩,⟨Z1510,Z5006,Z1510,Z1510⟩,⟨(R u109 Z2325 109),Z5482,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u128 (R u124 Z3295 124) 128),(R (R (R Z6257 u16 16) u30 30) u94 94),(R u128 (R u124 Z3295 124) 128),(R u128 (R u124 Z3295 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3557,(R (R Z6739 u30 30) u94 94),(R u65 Z125 65)⟩,⟨Z904,(R Z4512 u27 27),Z904,Z904⟩,⟨Z1863,(R (R Z5144 u56 56) u78 78),Z1863,Z1863⟩,⟨Z2628,(R Z5604 u56 56),Z2628,Z2628⟩⟩,⟨⟨Z269,Z3810,(R Z7112 u88 88),Z269⟩,⟨(R Z1063 u23 23),Z4775,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z2017,(R Z5252 u27 27),Z2017,Z2017⟩,⟨Z2804,Z5742,Z2804,Z2804⟩⟩,⟨⟨Z397,Z4116,(R Z7401 u92 92),Z397⟩,⟨Z1315,Z4921,Z1315,Z1315⟩,⟨Z2200,Z5377,Z2200,Z2200⟩,⟨(R u124 (R u107 Z3035 107) 124),(R Z5984 u88 88),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨Z593,(R (R Z4372 u23 23) u87 87),(R (R (R Z7688 u30 30) u92 92) u94 94),Z593⟩,⟨Z1611,Z5041,Z1611,Z1611⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z5515 u23 23) u87 87),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3322,Z6332,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3390,(R (R (R Z6457 u30 30) u88 88) u94 94),(R u65 Z19 65)⟩,⟨(R Z665 u78 78),(R (R Z4404 u23 23) u87 87),(R (R Z7777 u30 30) u94 94),(R Z665 u78 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5075 u78 78),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2510 113),(R (R (R Z5538 u23 23) u56 56) u87 87),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z173,Z3620,(R Z6822 u88 88),Z173⟩,⟨(R (R Z958 u23 23) u27 27),Z4588,(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨(R u109 Z1924 109),Z5195,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2677,Z5646,Z2677,Z2677⟩⟩,⟨⟨Z309,Z3875,(R (R Z7218 u30 30) u94 94),Z309⟩,⟨Z1107,(R (R Z4819 u23 23) u87 87),Z1107,Z1107⟩,⟨Z2054,Z5291,Z2054,Z2054⟩,⟨(R u128 Z2871 128),(R Z5779 u56 56),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨Z471,(R Z4170 u78 78),(R (R Z7502 u88 88) u92 92),Z471⟩,⟨Z1401,Z4951,Z1401,Z1401⟩,⟨(R u107 Z2235 107),(R Z5413 u56 56),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u109 Z3145 109),(R Z6106 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3460,(R (R Z6570 u30 30) u94 94),(R u1 Z37 1)⟩,⟨Z767,Z4448,Z767,Z767⟩,⟨Z1777,(R Z5097 u78 78),Z1777,Z1777⟩,⟨(R u49 Z2528 49),(R (R Z5558 u23 23) u87 87),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z190,Z3682,(R (R Z6908 u30 30) u94 94),Z190⟩,⟨Z993,Z4703,Z993,Z993⟩,⟨(R Z1965 u46 46),Z5217,(R Z1965 u46 46),(R Z1965 u46 46)⟩,⟨(R u113 Z2726 113),(R Z5678 u27 27),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z349 u87 87),Z4000,(R Z7296 u16 16),(R Z349 u87 87)⟩,⟨Z1215,Z4858,Z1215,Z1215⟩,⟨Z2086,(R (R Z5329 u23 23) u87 87),Z2086,Z2086⟩,⟨Z2946,Z5822,Z2946,Z2946⟩⟩,⟨⟨(R Z508 u78 78),(R Z4208 u27 27),(R (R (R Z7588 u30 30) u92 92) u94 94),(R Z508 u78 78)⟩,⟨Z1477,(R (R Z4978 u23 23) u87 87),Z1477,Z1477⟩,⟨(R (R u45 Z2312 45) u46 46),Z5437,(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,⟨(R Z3232 u64 64),Z6210,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3517,Z6618,(R u65 Z69 65)⟩,⟨(R Z826 u78 78),(R Z4484 u27 27),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1833,(R Z5117 u78 78),Z1833,Z1833⟩,⟨(R u49 Z2576 49),(R (R Z5580 u23 23) u87 87),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3765,(R (R Z7004 u30 30) u94 94),(R u65 Z233 65)⟩,⟨Z1009,Z4749,Z1009,Z1009⟩,⟨Z1988,Z5236,Z1988,Z1988⟩,⟨Z2777,Z5716,Z2777,Z2777⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4068 u23 23) u87 87),(R (R (R Z7344 u16 16) u30 30) u94 94),(R Z377 u16 16)⟩,⟨Z1292,(R Z4905 u78 78),Z1292,Z1292⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5358 u27 27),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u124 Z2986 124),Z5868,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4268 u27 27),(R (R Z7648 u88 88) u92 92),(R u107 Z557 107)⟩,⟨(R Z1516 u94 94),Z5011,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2356 109),Z5492,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u128 (R u124 Z3301 124) 128),(R Z6266 u16 16),(R u128 (R u124 Z3301 124) 128),(R u128 (R u124 Z3301 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3581,(R (R Z6769 u16 16) u92 92),(R u65 Z130 65)⟩,⟨Z908,Z4535,Z908,Z908⟩,⟨Z1870,(R Z5151 u78 78),Z1870,Z1870⟩,⟨(R (R Z2654 u56 56) u60 60),Z5609,(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨Z273,Z3817,(R (R Z7140 u30 30) u94 94),Z273⟩,⟨Z1076,Z4791,Z1076,Z1076⟩,⟨Z2022,Z5259,Z2022,Z2022⟩,⟨(R (R Z2812 u23 23) u56 56),(R Z5749 u56 56),(R (R Z2812 u23 23) u56 56),(R (R Z2812 u23 23) u56 56)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4128 u78 78),(R (R Z7414 u30 30) u94 94),(R Z403 u88 88)⟩,⟨Z1322,Z4926,Z1322,Z1322⟩,⟨(R Z2204 u108 108),Z5383,(R Z2204 u108 108),(R Z2204 u108 108)⟩,⟨(R u107 Z3044 107),(R (R Z5993 u30 30) u94 94),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R (R Z614 u92 92) u108 108),(R (R (R Z4376 u23 23) u27 27) u87 87),(R (R Z7701 u30 30) u94 94),(R (R Z614 u92 92) u108 108)⟩,⟨Z1621,Z5046,Z1621,Z1621⟩,⟨(R (R Z2456 u46 46) u64 64),(R (R Z5520 u23 23) u87 87),(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,⟨Z3328,(R Z6364 u92 92),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3415,(R Z6470 u88 88),(R u65 Z23 65)⟩,⟨(R (R (R Z697 u16 16) u30 30) u46 46),(R (R (R Z4408 u23 23) u56 56) u87 87),(R (R Z7783 u30 30) u94 94),(R (R (R Z697 u16 16) u30 30) u46 46)⟩,⟨Z1743,(R Z5079 u78 78),Z1743,Z1743⟩,⟨(R u113 Z2514 113),(R (R Z5543 u23 23) u87 87),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z177,Z3637,(R (R (R Z6839 u30 30) u92 92) u94 94),Z177⟩,⟨Z971,Z4620,Z971,Z971⟩,⟨(R u109 Z1936 109),Z5199,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u49 Z2688 49),(R Z5653 u27 27),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z323 u23 23),Z3880,(R (R Z7239 u30 30) u94 94),(R Z323 u23 23)⟩,⟨Z1127,(R (R Z4824 u23 23) u87 87),Z1127,Z1127⟩,⟨Z2062,(R Z5299 u56 56),Z2062,Z2062⟩,⟨Z2878,Z5788,Z2878,Z2878⟩⟩,⟨⟨Z478,(R Z4184 u78 78),(R Z7508 u88 88),Z478⟩,⟨(R Z1409 u92 92),Z4961,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2239 107),(R (R Z5420 u23 23) u87 87),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3153,(R (R Z6136 u30 30) u94 94),Z3153,Z3153⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3488,(R (R Z6578 u30 30) u94 94),(R u1 Z41 1)⟩,⟨Z775,Z4464,Z775,Z775⟩,⟨Z1781,(R (R (R (R Z5103 u23 23) u27 27) u78 78) u87 87),Z1781,Z1781⟩,⟨(R u49 Z2532 49),(R (R Z5564 u23 23) u87 87),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z194,Z3710,(R (R (R Z6923 u16 16) u30 30) u94 94),Z194⟩,⟨Z997,(R Z4716 u56 56),Z997,Z997⟩,⟨Z1973,(R (R (R Z5223 u23 23) u27 27) u87 87),Z1973,Z1973⟩,⟨Z2752,(R Z5686 u27 27),Z2752,Z2752⟩⟩,⟨⟨Z353,Z4012,(R Z7305 u16 16),Z353⟩,⟨(R (R Z1224 u23 23) u56 56),Z4875,(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨Z2090,(R (R Z5335 u23 23) u87 87),Z2090,Z2090⟩,⟨Z2963,Z5837,Z2963,Z2963⟩⟩,⟨⟨(R u43 Z516 43),Z4229,(R Z7595 u92 92),(R u43 Z516 43)⟩,⟨(R Z1490 u30 30),Z4989,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 Z2316 109),(R Z5445 u27 27),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u128 Z3238 128),(R Z6238 u16 16),(R u128 Z3238 128),(R u128 Z3238 128)⟩⟩⟩,⟨⟨⟨Z88,Z3525,Z6692,Z88⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4494 u27 27),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1851,(R (R Z5128 u27 27) u78 78),Z1851,Z1851⟩,⟨(R u113 Z2603 113),(R Z5587 u27 27),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z247,Z3773,(R Z7043 u92 92),Z247⟩,⟨Z1031,(R (R (R Z4754 u23 23) u78 78) u87 87),Z1031,Z1031⟩,⟨Z1992,(R Z5243 u56 56),Z1992,Z1992⟩,⟨Z2781,Z5724,Z2781,Z2781⟩⟩,⟨⟨Z381,Z4088,(R (R (R Z7362 u16 16) u30 30) u94 94),Z381⟩,⟨Z1302,(R Z4910 u78 78),Z1302,Z1302⟩,⟨Z2171,Z5366,Z2171,Z2171⟩,⟨Z2991,Z5962,Z2991,Z2991⟩⟩,⟨⟨Z579,Z4293,(R (R (R Z7654 u30 30) u88 88) u94 94),Z579⟩,⟨Z1575,Z5016,Z1575,Z1575⟩,⟨(R u109 Z2363 109),Z5498,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u128 (R u124 Z3307 124) 128),(R Z6284 u16 16),(R u128 (R u124 Z3307 124) 128),(R u128 (R u124 Z3307 124) 128)⟩⟩⟩,⟨⟨⟨Z149,Z3589,Z6779,Z149⟩,⟨Z923,Z4548,Z923,Z923⟩,⟨Z1879,(R Z5156 u78 78),Z1879,Z1879⟩,⟨(R u124 Z2662 124),Z5619,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z285,Z3825,Z7158,Z285⟩,⟨(R Z1089 u87 87),Z4798,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z2035,Z5266,Z2035,Z2035⟩,⟨Z2819,Z5755,Z2819,Z2819⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R Z4136 u23 23) u78 78) u87 87),(R Z7429 u88 88),(R u1 Z408 1)⟩,⟨(R Z1332 u30 30),Z4932,(R Z1332 u30 30),(R Z1332 u30 30)⟩,⟨(R u43 Z2213 43),Z5391,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u128 (R u124 Z3089 124) 128),Z6004,(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨Z618,(R (R Z4381 u23 23) u87 87),(R (R (R Z7734 u30 30) u92 92) u94 94),Z618⟩,⟨Z1625,(R Z5052 u56 56),Z1625,Z1625⟩,⟨(R u128 Z2481 128),(R (R (R Z5524 u23 23) u27 27) u87 87),(R u128 Z2481 128),(R u128 Z2481 128)⟩,⟨Z3353,Z6384,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3434,(R (R Z6500 u30 30) u94 94),(R u65 Z27 65)⟩,⟨(R Z748 u16 16),(R (R Z4418 u23 23) u87 87),(R (R Z7789 u30 30) u94 94),(R Z748 u16 16)⟩,⟨Z1756,(R (R Z5084 u56 56) u78 78),Z1756,Z1756⟩,⟨(R u113 Z2518 113),(R (R (R Z5547 u23 23) u56 56) u87 87),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z181,Z3654,(R (R Z6850 u30 30) u94 94),Z181⟩,⟨(R Z984 u87 87),Z4675,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1949,Z5203,Z1949,Z1949⟩,⟨(R u113 Z2708 113),(R Z5658 u27 27),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z330,Z3885,(R (R Z7257 u30 30) u94 94),Z330⟩,⟨(R (R Z1142 u88 88) u94 94),Z4836,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z2077,Z5305,Z2077,Z2077⟩,⟨(R u49 Z2902 49),(R Z5803 u56 56),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z489,(R (R Z4198 u23 23) u87 87),(R Z7526 u92 92),Z489⟩,⟨Z1424,(R (R Z4968 u23 23) u87 87),Z1424,Z1424⟩,⟨(R u43 Z2244 43),(R (R Z5426 u23 23) u87 87),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z6170 u16 16),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3495,(R (R Z6586 u30 30) u94 94),(R u1 Z45 1)⟩,⟨Z810,(R Z4472 u27 27),Z810,Z810⟩,⟨(R u43 Z1792 43),(R (R (R Z5107 u23 23) u78 78) u87 87),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2552 113),(R (R Z5570 u23 23) u87 87),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3756,(R (R Z6950 u30 30) u94 94),(R u1 Z206 1)⟩,⟨Z1001,Z4731,Z1001,Z1001⟩,⟨Z1980,(R (R Z5227 u23 23) u87 87),Z1980,Z1980⟩,⟨Z2764,(R Z5697 u27 27),Z2764,Z2764⟩⟩,⟨⟨Z359,Z4046,(R (R Z7320 u16 16) u88 88),Z359⟩,⟨(R Z1275 u27 27),Z4888,(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨Z2096,(R Z5340 u27 27),Z2096,Z2096⟩,⟨(R Z2968 u60 60),(R Z5849 u56 56),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u43 Z530 43),(R Z4240 u56 56),(R (R Z7600 u30 30) u94 94),(R u43 Z530 43)⟩,⟨Z1504,(R Z4993 u27 27),Z1504,Z1504⟩,⟨(R u109 Z2321 109),Z5463,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3263,(R (R Z6248 u16 16) u88 88),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3550,(R Z6719 u88 88),(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4506 u27 27),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1859,(R (R Z5137 u27 27) u78 78),Z1859,Z1859⟩,⟨(R u113 Z2613 113),(R Z5596 u27 27),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z262,Z3795,(R Z7060 u16 16),Z262⟩,⟨(R Z1039 u92 92),Z4768,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1996,(R Z5248 u27 27),Z1996,Z1996⟩,⟨Z2785,(R Z5734 u56 56),Z2785,Z2785⟩⟩,⟨⟨Z388,Z4104,(R (R (R Z7366 u16 16) u30 30) u94 94),Z388⟩,⟨Z1307,(R Z4915 u78 78),Z1307,Z1307⟩,⟨(R Z2178 u46 46),Z5372,(R Z2178 u46 46),(R Z2178 u46 46)⟩,⟨(R u43 Z3016 43),Z5974,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4314 u23 23) u87 87),(R (R (R Z7658 u30 30) u88 88) u94 94),(R Z588 u16 16)⟩,⟨Z1599,Z5028,Z1599,Z1599⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R (R Z5509 u23 23) u27 27) u87 87),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3317,(R Z6312 u92 92),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z160,Z3596,(R Z6794 u88 88),Z160⟩,⟨Z928,Z4568,Z928,Z928⟩,⟨(R Z1887 u108 108),(R Z5178 u78 78),(R Z1887 u108 108),(R Z1887 u108 108)⟩,⟨Z2666,Z5627,Z2666,Z2666⟩⟩,⟨⟨(R Z294 u78 78),Z3847,(R (R Z7178 u16 16) u92 92),(R Z294 u78 78)⟩,⟨(R Z1094 u87 87),(R Z4809 u56 56),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2044,Z5275,Z2044,Z2044⟩,⟨(R Z2835 u87 87),Z5761,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4143 u27 27) u78 78),(R Z7448 u92 92),(R u65 Z437 65)⟩,⟨Z1353,(R (R Z4938 u23 23) u87 87),Z1353,Z1353⟩,⟨(R u43 Z2218 43),Z5398,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u45 Z3113 45),Z6018,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u45 Z628 45),(R (R Z4388 u23 23) u87 87),(R (R (R Z7739 u30 30) u92 92) u94 94),(R u45 Z628 45)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R (R Z5059 u23 23) u78 78) u87 87),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2492 49),(R (R (R (R Z5528 u23 23) u27 27) u56 56) u87 87),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3373,(R (R Z6416 u30 30) u94 94),Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3384,(R Z6452 u88 88),(R u1 Z8 1)⟩,⟨(R u109 Z660 109),(R (R Z4399 u23 23) u87 87),(R (R Z7772 u30 30) u94 94),(R u109 Z660 109)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5071 u78 78),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2507 113),(R (R Z5534 u23 23) u87 87),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z166,Z3617,(R (R Z6809 u30 30) u94 94),Z166⟩,⟨Z934,Z4585,Z934,Z934⟩,⟨(R u45 Z1904 45),(R (R Z5189 u56 56) u78 78),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u124 Z2672 124),(R Z5639 u56 56),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R Z299 u78 78),Z3868,(R Z7205 u92 92),(R Z299 u78 78)⟩,⟨Z1101,(R (R Z4815 u23 23) u87 87),Z1101,Z1101⟩,⟨Z2050,Z5284,Z2050,Z2050⟩,⟨Z2867,(R Z5775 u56 56),Z2867,Z2867⟩⟩,⟨⟨Z459,(R Z4166 u78 78),(R (R Z7457 u30 30) u94 94),Z459⟩,⟨(R Z1358 u94 94),Z4946,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u107 Z2232 107),(R Z5408 u56 56),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u109 Z3139 109),(R (R Z6068 u30 30) u94 94),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3455,(R Z6552 u92 92),(R u65 Z32 65)⟩,⟨Z755,(R Z4424 u27 27),Z755,Z755⟩,⟨Z1772,(R Z5091 u78 78),Z1772,Z1772⟩,⟨(R u49 Z2525 49),(R (R Z5554 u23 23) u87 87),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z187,Z3672,(R Z6889 u88 88),Z187⟩,⟨Z990,Z4692,Z990,Z990⟩,⟨Z1959,(R Z5210 u27 27),Z1959,Z1959⟩,⟨(R u113 Z2719 113),(R Z5667 u27 27),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z344,(R Z3926 u27 27),(R Z7293 u16 16),Z344⟩,⟨(R (R Z1147 u88 88) u94 94),(R Z4848 u27 27),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z2082,(R (R Z5313 u23 23) u87 87),Z2082,Z2082⟩,⟨(R u113 Z2934 113),(R Z5813 u56 56),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z505,(R Z4205 u27 27),(R (R (R Z7569 u30 30) u88 88) u94 94),Z505⟩,⟨(R (R Z1437 u27 27) u60 60),(R (R Z4974 u23 23) u87 87),(R (R Z1437 u27 27) u60 60),(R (R Z1437 u27 27) u60 60)⟩,⟨(R u45 Z2309 45),Z5432,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u128 Z3198 128),(R Z6194 u92 92),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3503,(R (R Z6596 u30 30) u94 94),(R u65 Z66 65)⟩,⟨Z823,(R Z4478 u27 27),Z823,Z823⟩,⟨(R u107 Z1827 107),(R (R (R Z5113 u23 23) u78 78) u87 87),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2557 113),(R (R Z5576 u23 23) u87 87),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3762,(R (R Z7001 u30 30) u94 94),(R u65 Z227 65)⟩,⟨Z1006,(R Z4739 u27 27),Z1006,Z1006⟩,⟨Z1985,(R (R Z5233 u23 23) u87 87),Z1985,Z1985⟩,⟨Z2773,Z5711,Z2773,Z2773⟩⟩,⟨⟨Z369,Z4056,(R (R Z7337 u16 16) u88 88),Z369⟩,⟨Z1284,(R Z4900 u56 56),Z1284,Z1284⟩,⟨Z2101,(R Z5353 u27 27),Z2101,Z2101⟩,⟨(R u124 Z2976 124),(R Z5858 u56 56),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4259 u23 23) u87 87),(R (R Z7645 u88 88) u92 92),(R u107 Z551 107)⟩,⟨(R Z1513 u94 94),Z5007,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2326 109),(R Z5484 u56 56),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u128 (R u124 Z3296 124) 128),(R (R (R Z6258 u16 16) u30 30) u94 94),(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3560,Z6742,(R u65 Z126 65)⟩,⟨Z905,Z4524,Z905,Z905⟩,⟨Z1864,(R Z5146 u78 78),Z1864,Z1864⟩,⟨(R (R Z2650 u56 56) u60 60),Z5606,(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨Z270,Z3811,(R (R (R Z7128 u30 30) u92 92) u94 94),Z270⟩,⟨(R Z1064 u23 23),(R Z4780 u56 56),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z2018,(R Z5253 u27 27),Z2018,Z2018⟩,⟨(R (R Z2809 u23 23) u56 56),Z5745,(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨(R Z400 u88 88),Z4120,(R (R Z7402 u30 30) u94 94),(R Z400 u88 88)⟩,⟨Z1316,(R (R Z4923 u23 23) u87 87),Z1316,Z1316⟩,⟨Z2201,(R Z5378 u56 56),Z2201,Z2201⟩,⟨(R u107 Z3037 107),Z5986,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z596,(R (R (R Z4373 u23 23) u27 27) u87 87),(R (R Z7697 u30 30) u94 94),Z596⟩,⟨Z1614,Z5042,Z1614,Z1614⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z5516 u23 23) u87 87),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3325,Z6334,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3395,(R (R (R Z6458 u30 30) u88 88) u94 94),(R u65 Z20 65)⟩,⟨(R (R Z693 u16 16) u46 46),(R (R (R Z4405 u23 23) u56 56) u87 87),(R (R Z7778 u30 30) u94 94),(R (R Z693 u16 16) u46 46)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5076 u27 27) u78 78),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2511 113),(R (R Z5540 u23 23) u87 87),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z174,Z3632,(R Z6823 u88 88),Z174⟩,⟨(R Z959 u23 23),Z4592,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u109 Z1925 109),(R Z5196 u27 27),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2681,(R Z5648 u56 56),Z2681,Z2681⟩⟩,⟨⟨Z315,Z3876,Z7225,Z315⟩,⟨Z1108,(R (R Z4820 u23 23) u87 87),Z1108,Z1108⟩,⟨Z2056,(R Z5294 u56 56),Z2056,Z2056⟩,⟨Z2872,Z5781,Z2872,Z2872⟩⟩,⟨⟨Z472,(R Z4172 u78 78),(R (R (R Z7503 u30 30) u88 88) u94 94),Z472⟩,⟨Z1404,(R (R Z4952 u23 23) u87 87),Z1404,Z1404⟩,⟨(R u107 Z2236 107),Z5417,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u109 Z3147 109),(R Z6108 u16 16),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3462,(R (R Z6572 u30 30) u94 94),(R u1 Z38 1)⟩,⟨Z772,Z4449,Z772,Z772⟩,⟨Z1778,(R (R Z5098 u56 56) u78 78),Z1778,Z1778⟩,⟨(R u49 Z2529 49),(R (R Z5560 u23 23) u87 87),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z191,Z3684,(R Z6917 u16 16),Z191⟩,⟨Z994,Z4704,Z994,Z994⟩,⟨(R Z1967 u46 46),(R Z5218 u56 56),(R Z1967 u46 46),(R Z1967 u46 46)⟩,⟨Z2731,(R Z5679 u27 27),Z2731,Z2731⟩⟩,⟨⟨(R Z350 u87 87),(R Z4001 u27 27),(R (R Z7297 u16 16) u92 92),(R Z350 u87 87)⟩,⟨Z1218,Z4859,Z1218,Z1218⟩,⟨Z2087,(R (R Z5330 u23 23) u87 87),Z2087,Z2087⟩,⟨Z2952,(R Z5828 u56 56),Z2952,Z2952⟩⟩,⟨⟨(R Z510 u78 78),Z4216,(R Z7590 u92 92),(R Z510 u78 78)⟩,⟨(R Z1487 u30 30),(R Z4979 u27 27),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u109 Z2313 109),Z5438,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3234 u64 64),Z6218,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3519,Z6620,(R u65 Z70 65)⟩,⟨(R Z827 u78 78),(R Z4490 u27 27),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1837,(R Z5122 u78 78),Z1837,Z1837⟩,⟨(R u49 Z2579 49),(R (R (R Z5582 u23 23) u56 56) u87 87),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3767,(R (R Z7005 u30 30) u94 94),(R u65 Z237 65)⟩,⟨Z1018,Z4750,Z1018,Z1018⟩,⟨Z1989,Z5238,Z1989,Z1989⟩,⟨Z2778,Z5720,Z2778,Z2778⟩⟩,⟨⟨(R Z378 u16 16),Z4072,(R (R (R (R Z7353 u16 16) u30 30) u92 92) u94 94),(R Z378 u16 16)⟩,⟨Z1293,(R (R (R Z4907 u23 23) u78 78) u87 87),Z1293,Z1293⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5361 u27 27),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u124 Z2987 124),(R Z5871 u56 56),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u107 Z558 107),Z4274,(R (R Z7650 u88 88) u92 92),(R u107 Z558 107)⟩,⟨(R Z1517 u94 94),Z5013,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2357 109),Z5493,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u128 (R u124 Z3302 124) 128),(R Z6270 u16 16),(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩⟩,⟨⟨⟨Z139,Z3582,(R (R (R Z6770 u16 16) u30 30) u94 94),Z139⟩,⟨Z920,(R Z4537 u56 56),Z920,Z920⟩,⟨Z1873,(R Z5152 u78 78),Z1873,Z1873⟩,⟨(R u124 Z2659 124),Z5611,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z276,Z3818,(R (R Z7141 u30 30) u94 94),Z276⟩,⟨Z1077,Z4792,Z1077,Z1077⟩,⟨Z2026,Z5262,Z2026,Z2026⟩,⟨Z2815,Z5752,Z2815,Z2815⟩⟩,⟨⟨(R Z404 u88 88),(R (R (R Z4133 u23 23) u78 78) u87 87),(R (R Z7424 u88 88) u92 92),(R Z404 u88 88)⟩,⟨Z1323,Z4928,Z1323,Z1323⟩,⟨(R Z2205 u108 108),Z5385,(R Z2205 u108 108),(R Z2205 u108 108)⟩,⟨(R u107 Z3045 107),(R (R Z5994 u30 30) u94 94),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R (R Z615 u92 92) u108 108),(R (R Z4377 u23 23) u87 87),(R (R Z7702 u30 30) u94 94),(R (R Z615 u92 92) u108 108)⟩,⟨(R Z1622 u87 87),(R Z5047 u56 56),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R (R Z2457 u16 16) u46 46),(R (R (R Z5521 u23 23) u27 27) u87 87),(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,⟨Z3339,(R (R Z6366 u30 30) u94 94),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3417,(R Z6476 u88 88),(R u65 Z24 65)⟩,⟨Z724,(R (R Z4413 u23 23) u87 87),(R (R Z7785 u30 30) u94 94),Z724⟩,⟨Z1744,(R Z5081 u78 78),Z1744,Z1744⟩,⟨(R u113 Z2515 113),(R (R Z5544 u23 23) u87 87),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z178,Z3639,(R Z6843 u92 92),Z178⟩,⟨Z972,Z4624,Z972,Z972⟩,⟨Z1939,Z5200,Z1939,Z1939⟩,⟨(R u49 Z2693 49),(R Z5654 u27 27),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R Z324 u23 23),Z3881,(R (R (R Z7248 u30 30) u92 92) u94 94),(R Z324 u23 23)⟩,⟨Z1128,(R (R Z4825 u23 23) u87 87),Z1128,Z1128⟩,⟨Z2064,Z5301,Z2064,Z2064⟩,⟨(R u128 Z2880 128),(R Z5792 u56 56),(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨Z480,(R Z4188 u78 78),(R (R Z7513 u30 30) u94 94),Z480⟩,⟨(R Z1410 u92 92),(R Z4962 u56 56),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2240 107),(R (R Z5421 u23 23) u87 87),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3158,Z6140,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3489,(R (R Z6580 u30 30) u94 94),(R u1 Z42 1)⟩,⟨Z776,Z4468,Z776,Z776⟩,⟨Z1782,(R (R (R Z5104 u23 23) u78 78) u87 87),Z1782,Z1782⟩,⟨(R u113 Z2549 113),(R (R Z5565 u23 23) u87 87),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3713,(R Z6926 u16 16),(R u1 Z195 1)⟩,⟨Z998,(R Z4718 u56 56),Z998,Z998⟩,⟨Z1975,(R (R Z5224 u23 23) u87 87),Z1975,Z1975⟩,⟨Z2754,(R Z5691 u27 27),Z2754,Z2754⟩⟩,⟨⟨Z354,Z4029,(R (R Z7310 u16 16) u92 92),Z354⟩,⟨(R (R Z1226 u23 23) u56 56),(R Z4879 u56 56),(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨Z2091,(R (R (R Z5336 u23 23) u56 56) u87 87),Z2091,Z2091⟩,⟨Z2964,(R Z5839 u56 56),Z2964,Z2964⟩⟩,⟨⟨(R u43 Z519 43),Z4231,(R (R Z7597 u30 30) u94 94),(R u43 Z519 43)⟩,⟨(R Z1491 u30 30),Z4990,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u109 Z2317 109),(R Z5446 u27 27),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u128 Z3239 128),(R Z6240 u16 16),(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3545,Z6696,(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4495 u27 27),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1853,(R (R Z5132 u27 27) u78 78),Z1853,Z1853⟩,⟨(R u113 Z2604 113),(R Z5588 u27 27),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z249,Z3774,(R (R Z7044 u30 30) u94 94),Z249⟩,⟨(R (R Z1036 u88 88) u92 92),(R Z4759 u78 78),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1993,Z5245,Z1993,Z1993⟩,⟨Z2782,(R Z5728 u56 56),Z2782,Z2782⟩⟩,⟨⟨Z383,Z4100,(R (R (R Z7363 u16 16) u30 30) u94 94),Z383⟩,⟨Z1304,(R Z4911 u78 78),Z1304,Z1304⟩,⟨Z2175,Z5368,Z2175,Z2175⟩,⟨Z2997,(R Z5966 u16 16),Z2997,Z2997⟩⟩,⟨⟨Z585,Z4295,(R (R (R Z7655 u30 30) u88 88) u94 94),Z585⟩,⟨Z1576,Z5024,Z1576,Z1576⟩,⟨(R Z2381 u78 78),(R Z5499 u56 56),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R u128 (R u124 Z3308 124) 128),(R Z6286 u16 16),(R u128 (R u124 Z3308 124) 128),(R u128 (R u124 Z3308 124) 128)⟩⟩⟩,⟨⟨⟨Z156,Z3591,(R Z6781 u88 88),Z156⟩,⟨Z924,Z4549,Z924,Z924⟩,⟨Z1882,(R Z5157 u78 78),Z1882,Z1882⟩,⟨(R u124 Z2663 124),Z5620,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z286,Z3830,(R Z7173 u16 16),Z286⟩,⟨(R Z1090 u87 87),Z4804,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z2038,Z5267,Z2038,Z2038⟩,⟨Z2821,Z5756,Z2821,Z2821⟩⟩,⟨⟨(R u1 Z414 1),(R Z4140 u78 78),(R (R Z7435 u30 30) u94 94),(R u1 Z414 1)⟩,⟨Z1341,(R Z4933 u56 56),Z1341,Z1341⟩,⟨(R u43 Z2214 43),Z5392,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u124 (R (R Z3102 u92 92) u108 108) 124),Z6012,(R u124 (R (R Z3102 u92 92) u108 108) 124),(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z4382 u23 23) u87 87),(R (R (R Z7735 u30 30) u92 92) u94 94),(R u45 Z622 45)⟩,⟨Z1630,(R Z5053 u56 56),Z1630,Z1630⟩,⟨(R Z2483 u108 108),(R (R (R Z5525 u23 23) u27 27) u87 87),(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨Z3357,Z6388,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3439,(R (R (R Z6534 u30 30) u92 92) u94 94),(R u65 Z28 65)⟩,⟨(R Z749 u16 16),(R (R Z4420 u23 23) u87 87),(R (R Z7791 u30 30) u94 94),(R Z749 u16 16)⟩,⟨Z1768,(R Z5087 u78 78),Z1768,Z1768⟩,⟨(R u113 Z2521 113),(R (R Z5549 u23 23) u87 87),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z182,Z3656,(R (R Z6851 u30 30) u94 94),Z182⟩,⟨(R Z985 u87 87),Z4676,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1950,Z5206,Z1950,Z1950⟩,⟨(R u113 Z2712 113),(R Z5661 u27 27),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z331,Z3886,(R (R Z7258 u30 30) u94 94),Z331⟩,⟨(R (R Z1143 u88 88) u94 94),Z4837,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2078,Z5306,Z2078,Z2078⟩,⟨(R u49 Z2911 49),Z5806,(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨Z495,(R (R Z4200 u23 23) u87 87),(R (R Z7532 u30 30) u94 94),Z495⟩,⟨Z1425,(R (R Z4969 u23 23) u87 87),Z1425,Z1425⟩,⟨(R u43 Z2246 43),(R (R (R Z5427 u23 23) u56 56) u87 87),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),Z6174,(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3496,(R (R Z6588 u30 30) u94 94),(R u65 Z62 65)⟩,⟨Z811,(R Z4473 u27 27),Z811,Z811⟩,⟨(R u43 Z1793 43),(R (R (R Z5108 u23 23) u78 78) u87 87),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2553 113),(R (R Z5571 u23 23) u87 87),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3758,(R (R Z6962 u30 30) u94 94),(R u1 Z213 1)⟩,⟨Z1002,Z4732,Z1002,Z1002⟩,⟨Z1981,(R (R Z5228 u23 23) u87 87),Z1981,Z1981⟩,⟨Z2768,(R Z5700 u27 27),Z2768,Z2768⟩⟩,⟨⟨Z360,Z4048,(R (R (R Z7323 u16 16) u30 30) u94 94),Z360⟩,⟨(R Z1276 u27 27),(R Z4894 u56 56),(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨Z2097,Z5341,Z2097,Z2097⟩,⟨(R Z2970 u60 60),Z5852,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u107 Z542 107),Z4246,(R (R Z7601 u30 30) u94 94),(R u107 Z542 107)⟩,⟨Z1506,(R Z4997 u27 27),Z1506,Z1506⟩,⟨(R u109 Z2322 109),Z5474,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u128 (R u124 Z3291 124) 128),(R Z6252 u16 16),(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3551,(R (R Z6722 u30 30) u94 94),(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4507 u27 27),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1860,(R Z5139 u78 78),Z1860,Z1860⟩,⟨(R u113 Z2614 113),(R Z5597 u27 27),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z263,Z3797,(R Z7062 u16 16),Z263⟩,⟨(R (R Z1040 u88 88) u92 92),Z4769,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z2006,(R Z5249 u27 27),Z2006,Z2006⟩,⟨Z2786,Z5738,Z2786,Z2786⟩⟩,⟨⟨Z390,(R Z4105 u56 56),(R (R (R Z7367 u16 16) u30 30) u94 94),Z390⟩,⟨Z1309,(R Z4916 u78 78),Z1309,Z1309⟩,⟨(R Z2180 u46 46),Z5373,(R Z2180 u46 46),(R Z2180 u46 46)⟩,⟨(R u124 (R u107 Z3028 107) 124),Z5976,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R Z590 u16 16),Z4318,(R Z7667 u88 88),(R Z590 u16 16)⟩,⟨Z1601,(R Z5032 u56 56),Z1601,Z1601⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z5510 u23 23) u87 87),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3318,(R (R Z6314 u30 30) u94 94),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z161,Z3613,(R Z6796 u92 92),Z161⟩,⟨Z930,Z4570,Z930,Z930⟩,⟨(R Z1888 u108 108),(R Z5182 u78 78),(R Z1888 u108 108),(R Z1888 u108 108)⟩,⟨Z2667,(R Z5628 u56 56),Z2667,Z2667⟩⟩,⟨⟨(R Z295 u78 78),Z3849,(R (R (R Z7179 u16 16) u30 30) u94 94),(R Z295 u78 78)⟩,⟨Z1095,Z4811,Z1095,Z1095⟩,⟨Z2046,Z5278,Z2046,Z2046⟩,⟨(R Z2836 u87 87),Z5766,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4144 u27 27) u78 78),(R (R Z7453 u30 30) u94 94),(R u65 Z440 65)⟩,⟨(R (R Z1354 u92 92) u94 94),Z4939,(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u43 Z2221 43),(R Z5399 u56 56),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u45 Z3115 45),Z6034,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z4390 u23 23) u87 87),(R Z7748 u92 92),(R u45 Z631 45)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z5064 u78 78),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2495 49),(R (R (R Z5530 u23 23) u27 27) u87 87),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3375,Z6420,Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3385,(R (R Z6454 u88 88) u92 92),(R u1 Z9 1)⟩,⟨(R u109 Z663 109),(R (R Z4400 u23 23) u87 87),(R (R Z7774 u30 30) u94 94),(R u109 Z663 109)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5072 u78 78),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2508 113),(R (R Z5536 u23 23) u87 87),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z167,Z3618,(R (R Z6819 u88 88) u92 92),Z167⟩,⟨Z936,Z4586,Z936,Z936⟩,⟨Z1913,(R Z5192 u78 78),Z1913,Z1913⟩,⟨Z2673,Z5642,Z2673,Z2673⟩⟩,⟨⟨Z300,Z3873,Z7216,Z300⟩,⟨Z1102,(R (R Z4816 u23 23) u87 87),Z1102,Z1102⟩,⟨Z2051,(R Z5288 u56 56),Z2051,Z2051⟩,⟨(R u128 Z2868 128),Z5777,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨Z460,(R Z4167 u78 78),(R (R Z7459 u30 30) u94 94),Z460⟩,⟨(R (R Z1359 u92 92) u94 94),Z4947,(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u107 Z2233 107),Z5410,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u109 Z3141 109),Z6072,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3456,(R Z6554 u92 92),(R u65 Z34 65)⟩,⟨Z758,Z4432,Z758,Z758⟩,⟨Z1774,(R Z5093 u78 78),Z1774,Z1774⟩,⟨(R u49 Z2526 49),(R (R (R Z5555 u23 23) u56 56) u87 87),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z188,Z3675,(R (R Z6892 u30 30) u94 94),Z188⟩,⟨Z991,(R Z4696 u56 56),Z991,Z991⟩,⟨Z1962,Z5215,Z1962,Z1962⟩,⟨(R u113 Z2720 113),(R Z5670 u27 27),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z347 u87 87),(R (R Z3995 u23 23) u87 87),(R Z7294 u16 16),(R Z347 u87 87)⟩,⟨Z1212,(R Z4855 u56 56),Z1212,Z1212⟩,⟨Z2084,(R (R Z5327 u23 23) u87 87),Z2084,Z2084⟩,⟨(R u113 Z2937 113),Z5816,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4206 u27 27),(R Z7578 u92 92),(R Z506 u78 78)⟩,⟨(R Z1439 u60 60),(R (R (R Z4975 u23 23) u56 56) u87 87),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u45 Z2310 45),Z5434,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3209 u94 94),(R (R Z6198 u30 30) u94 94),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3505,Z6608,(R u65 Z67 65)⟩,⟨(R Z824 u78 78),(R Z4480 u27 27),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u107 Z1828 107),(R (R (R Z5114 u23 23) u78 78) u87 87),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2558 113),(R (R (R Z5577 u23 23) u56 56) u87 87),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3763,(R (R Z7002 u30 30) u94 94),(R u65 Z231 65)⟩,⟨Z1007,Z4746,Z1007,Z1007⟩,⟨Z1986,(R (R Z5234 u23 23) u87 87),Z1986,Z1986⟩,⟨Z2774,Z5712,Z2774,Z2774⟩⟩,⟨⟨Z372,Z4064,(R (R Z7339 u16 16) u88 88),Z372⟩,⟨Z1286,Z4903,Z1286,Z1286⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5356 u27 27),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u124 Z2984 124),(R Z5859 u56 56),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4260 u23 23) u87 87),(R (R Z7646 u88 88) u92 92),(R u107 Z554 107)⟩,⟨(R Z1514 u94 94),(R Z5008 u56 56),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2327 109),Z5487,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u128 (R u124 Z3297 124) 128),(R (R (R Z6260 u16 16) u30 30) u94 94),(R u128 (R u124 Z3297 124) 128),(R u128 (R u124 Z3297 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3561,(R Z6748 u16 16),(R u65 Z127 65)⟩,⟨Z906,Z4532,Z906,Z906⟩,⟨Z1866,(R Z5147 u78 78),Z1866,Z1866⟩,⟨(R Z2651 u56 56),Z5607,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z271,Z3813,(R (R Z7138 u30 30) u94 94),Z271⟩,⟨(R Z1065 u23 23),(R (R Z4785 u23 23) u87 87),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2020,(R Z5256 u27 27),Z2020,Z2020⟩,⟨(R (R Z2810 u23 23) u56 56),Z5746,(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨Z401,(R Z4124 u78 78),Z7405,Z401⟩,⟨Z1317,Z4924,Z1317,Z1317⟩,⟨(R Z2202 u108 108),Z5381,(R Z2202 u108 108),(R Z2202 u108 108)⟩,⟨(R u107 Z3041 107),(R Z5990 u92 92),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z602,(R (R (R Z4374 u23 23) u27 27) u87 87),(R (R Z7698 u30 30) u94 94),Z602⟩,⟨Z1617,(R Z5043 u56 56),Z1617,Z1617⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R (R Z5517 u23 23) u56 56) u87 87),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3326,(R Z6356 u88 88),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3397,(R (R (R Z6460 u30 30) u88 88) u94 94),(R u65 Z21 65)⟩,⟨(R (R (R Z694 u16 16) u30 30) u46 46),(R (R (R Z4406 u23 23) u56 56) u87 87),(R (R Z7779 u30 30) u94 94),(R (R (R Z694 u16 16) u30 30) u46 46)⟩,⟨Z1731,(R Z5077 u78 78),Z1731,Z1731⟩,⟨(R u113 Z2512 113),(R (R Z5541 u23 23) u87 87),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z175,Z3633,(R Z6824 u88 88),Z175⟩,⟨(R Z960 u27 27),Z4596,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R u109 Z1930 109),Z5197,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2682 49),(R Z5649 u56 56),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z318,Z3878,(R (R Z7228 u88 88) u92 92),Z318⟩,⟨Z1111,(R (R Z4821 u23 23) u87 87),Z1111,Z1111⟩,⟨Z2058,Z5296,Z2058,Z2058⟩,⟨(R u128 Z2874 128),Z5782,(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨Z475,(R (R Z4174 u56 56) u78 78),(R Z7506 u88 88),Z475⟩,⟨(R Z1407 u92 92),Z4953,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2237 107),(R (R Z5418 u23 23) u87 87),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u109 Z3150 109),(R Z6124 u88 88),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3465,(R (R Z6574 u30 30) u94 94),(R u1 Z39 1)⟩,⟨Z773,Z4451,Z773,Z773⟩,⟨Z1779,(R Z5101 u78 78),Z1779,Z1779⟩,⟨(R u49 Z2530 49),(R (R Z5561 u23 23) u87 87),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z192,Z3707,(R Z6919 u16 16),Z192⟩,⟨Z995,Z4706,Z995,Z995⟩,⟨Z1970,Z5221,Z1970,Z1970⟩,⟨Z2734,(R Z5682 u27 27),Z2734,Z2734⟩⟩,⟨⟨(R Z351 u87 87),(R Z4002 u27 27),(R (R (R Z7298 u16 16) u30 30) u94 94),(R Z351 u87 87)⟩,⟨(R Z1222 u23 23),Z4866,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2088,(R (R Z5331 u23 23) u87 87),Z2088,Z2088⟩,⟨Z2953,Z5831,Z2953,Z2953⟩⟩,⟨⟨(R Z511 u78 78),Z4220,(R Z7591 u92 92),(R Z511 u78 78)⟩,⟨(R Z1488 u30 30),Z4981,(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u109 Z2314 109),(R Z5439 u56 56),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3235 u64 64),Z6220,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3521,Z6640,(R u65 Z71 65)⟩,⟨(R Z829 u78 78),(R Z4492 u27 27),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1849,(R Z5126 u78 78),Z1849,Z1849⟩,⟨(R u49 Z2588 49),(R (R (R Z5583 u23 23) u56 56) u87 87),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3769,(R (R Z7006 u30 30) u94 94),(R u65 Z239 65)⟩,⟨Z1019,(R Z4752 u78 78),Z1019,Z1019⟩,⟨Z1990,Z5241,Z1990,Z1990⟩,⟨Z2779,(R Z5721 u56 56),Z2779,Z2779⟩⟩,⟨⟨(R Z379 u16 16),(R Z4076 u27 27),(R (R Z7357 u16 16) u92 92),(R Z379 u16 16)⟩,⟨Z1296,(R Z4908 u78 78),Z1296,Z1296⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5362 u27 27),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u124 Z2988 124),(R (R Z5918 u30 30) u94 94),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z559,Z4280,(R (R (R Z7652 u30 30) u88 88) u94 94),Z559⟩,⟨Z1518,Z5014,Z1518,Z1518⟩,⟨(R u109 Z2360 109),Z5494,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u128 (R u124 Z3303 124) 128),(R Z6272 u16 16),(R u128 (R u124 Z3303 124) 128),(R u128 (R u124 Z3303 124) 128)⟩⟩⟩,⟨⟨⟨Z141,Z3583,(R Z6773 u16 16),Z141⟩,⟨Z921,(R Z4539 u56 56),Z921,Z921⟩,⟨Z1875,(R (R Z5153 u56 56) u78 78),Z1875,Z1875⟩,⟨Z2660,Z5612,Z2660,Z2660⟩⟩,⟨⟨Z277,Z3820,(R (R Z7143 u30 30) u94 94),Z277⟩,⟨Z1078,Z4794,Z1078,Z1078⟩,⟨Z2029,Z5263,Z2029,Z2029⟩,⟨Z2816,Z5753,Z2816,Z2816⟩⟩,⟨⟨(R Z405 u88 88),(R (R (R Z4134 u23 23) u78 78) u87 87),(R (R (R Z7425 u30 30) u88 88) u94 94),(R Z405 u88 88)⟩,⟨Z1327,Z4929,Z1327,Z1327⟩,⟨(R u43 Z2210 43),Z5389,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u128 (R u124 Z3079 124) 128),(R (R Z5996 u30 30) u94 94),(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨(R (R Z616 u92 92) u108 108),(R (R Z4379 u23 23) u87 87),(R (R Z7703 u30 30) u94 94),(R (R Z616 u92 92) u108 108)⟩,⟨(R Z1623 u87 87),Z5049,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z5522 u23 23) u27 27) u87 87),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨Z3351,(R (R Z6368 u30 30) u94 94),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3418,(R Z6488 u88 88),(R u65 Z25 65)⟩,⟨(R Z746 u16 16),(R (R Z4414 u23 23) u87 87),(R (R Z7787 u30 30) u94 94),(R Z746 u16 16)⟩,⟨Z1754,(R Z5082 u78 78),Z1754,Z1754⟩,⟨(R u113 Z2516 113),(R (R Z5545 u23 23) u87 87),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z179,Z3641,(R (R Z6848 u30 30) u94 94),Z179⟩,⟨Z982,Z4632,Z982,Z982⟩,⟨Z1943,Z5201,Z1943,Z1943⟩,⟨(R u49 Z2694 49),(R Z5655 u27 27),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z325 u23 23),Z3882,(R Z7251 u92 92),(R Z325 u23 23)⟩,⟨Z1131,Z4828,Z1131,Z1131⟩,⟨Z2067,Z5302,Z2067,Z2067⟩,⟨(R u128 Z2883 128),Z5796,(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨Z483,Z4189,(R (R (R Z7522 u30 30) u92 92) u94 94),Z483⟩,⟨(R Z1411 u92 92),(R (R Z4966 u23 23) u87 87),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R (R u107 Z2241 107) u108 108),(R (R Z5423 u23 23) u87 87),(R (R u107 Z2241 107) u108 108),(R (R u107 Z2241 107) u108 108)⟩,⟨(R (R Z3179 u46 46) u64 64),Z6148,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3491,(R (R Z6582 u30 30) u94 94),(R u1 Z43 1)⟩,⟨Z808,(R Z4469 u27 27),Z808,Z808⟩,⟨Z1784,(R (R (R Z5105 u23 23) u78 78) u87 87),Z1784,Z1784⟩,⟨(R u113 Z2550 113),(R (R Z5566 u23 23) u87 87),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3733,(R Z6928 u16 16),(R u1 Z200 1)⟩,⟨Z999,(R Z4720 u56 56),Z999,Z999⟩,⟨Z1976,(R (R Z5225 u23 23) u87 87),Z1976,Z1976⟩,⟨(R Z2757 u56 56),(R Z5692 u27 27),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z356,Z4031,(R (R (R Z7311 u16 16) u30 30) u94 94),Z356⟩,⟨(R Z1227 u56 56),Z4882,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2093,(R (R Z5338 u23 23) u87 87),Z2093,Z2093⟩,⟨Z2965,(R Z5843 u56 56),Z2965,Z2965⟩⟩,⟨⟨(R u43 Z521 43),Z4232,(R (R Z7598 u30 30) u94 94),(R u43 Z521 43)⟩,⟨Z1492,(R Z4991 u27 27),Z1492,Z1492⟩,⟨(R u109 Z2319 109),(R (R Z5450 u27 27) u56 56),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u128 Z3241 128),(R Z6244 u16 16),(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3546,Z6713,(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4496 u27 27),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1856,(R (R Z5133 u27 27) u78 78),Z1856,Z1856⟩,⟨(R u113 Z2605 113),(R Z5590 u27 27),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z258,Z3793,(R (R Z7056 u16 16) u88 88),Z258⟩,⟨(R (R Z1037 u88 88) u92 92),(R Z4763 u78 78),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1994,Z5246,Z1994,Z1994⟩,⟨Z2783,Z5730,Z2783,Z2783⟩⟩,⟨⟨Z384,Z4101,(R (R (R Z7364 u16 16) u30 30) u94 94),Z384⟩,⟨Z1305,(R Z4913 u78 78),Z1305,Z1305⟩,⟨(R Z2176 u46 46),(R Z5369 u56 56),(R Z2176 u46 46),(R Z2176 u46 46)⟩,⟨Z2999,(R Z5968 u16 16),Z2999,Z2999⟩⟩,⟨⟨(R Z586 u16 16),(R Z4298 u56 56),(R (R (R Z7656 u30 30) u88 88) u94 94),(R Z586 u16 16)⟩,⟨Z1582,(R Z5025 u56 56),Z1582,Z1582⟩,⟨Z2382,(R Z5504 u56 56),Z2382,Z2382⟩,⟨(R u128 (R u124 Z3309 124) 128),Z6296,(R u128 (R u124 Z3309 124) 128),(R u128 (R u124 Z3309 124) 128)⟩⟩⟩,⟨⟨⟨Z158,Z3593,(R (R Z6784 u30 30) u94 94),Z158⟩,⟨Z926,Z4551,Z926,Z926⟩,⟨(R Z1884 u108 108),(R Z5158 u78 78),(R Z1884 u108 108),(R Z1884 u108 108)⟩,⟨Z2664,Z5624,Z2664,Z2664⟩⟩,⟨⟨Z289,Z3842,(R (R Z7176 u16 16) u88 88),Z289⟩,⟨(R Z1091 u87 87),Z4806,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2041,Z5271,Z2041,Z2041⟩,⟨Z2827,Z5759,Z2827,Z2827⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4141 u27 27) u78 78),(R (R (R Z7444 u30 30) u92 92) u94 94),(R u1 Z423 1)⟩,⟨Z1342,Z4935,Z1342,Z1342⟩,⟨(R u43 Z2216 43),(R Z5393 u56 56),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3105,Z6014,Z3105,Z3105⟩⟩,⟨⟨(R u45 Z625 45),(R (R Z4383 u23 23) u87 87),(R (R (R Z7736 u30 30) u92 92) u94 94),(R u45 Z625 45)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5056,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2490 49),(R (R (R Z5526 u23 23) u27 27) u87 87),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3359,Z6390,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3451,(R (R (R Z6536 u30 30) u92 92) u94 94),(R u65 Z29 65)⟩,⟨Z751,(R Z4421 u27 27),(R (R Z7792 u30 30) u94 94),Z751⟩,⟨Z1769,(R (R (R Z5088 u23 23) u78 78) u87 87),Z1769,Z1769⟩,⟨Z2522,(R (R Z5550 u23 23) u87 87),Z2522,Z2522⟩⟩,⟨⟨Z184,Z3661,(R (R Z6852 u30 30) u94 94),Z184⟩,⟨Z986,(R Z4680 u56 56),Z986,Z986⟩,⟨Z1953,Z5207,Z1953,Z1953⟩,⟨(R u113 Z2713 113),(R Z5662 u27 27),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z333,Z3906,(R (R Z7259 u30 30) u94 94),Z333⟩,⟨(R Z1144 u88 88),(R Z4838 u27 27),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2079,(R Z5308 u56 56),Z2079,Z2079⟩,⟨(R u113 Z2924 113),(R Z5807 u56 56),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z499,Z4201,(R (R Z7533 u30 30) u94 94),Z499⟩,⟨Z1427,(R (R Z4970 u23 23) u87 87),Z1427,Z1427⟩,⟨(R u43 Z2247 43),(R (R Z5429 u23 23) u87 87),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u128 Z3185 128),Z6178,(R u128 Z3185 128),(R u128 Z3185 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3498,(R (R Z6590 u30 30) u94 94),(R u65 Z63 65)⟩,⟨Z812,(R Z4474 u27 27),Z812,Z812⟩,⟨(R u107 Z1815 107),(R (R (R Z5109 u23 23) u78 78) u87 87),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2554 113),(R (R Z5572 u23 23) u87 87),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3759,(R (R (R Z6973 u30 30) u88 88) u94 94),(R u65 Z221 65)⟩,⟨Z1003,Z4734,Z1003,Z1003⟩,⟨Z1982,(R (R Z5229 u23 23) u87 87),Z1982,Z1982⟩,⟨Z2769,(R Z5701 u27 27),Z2769,Z2769⟩⟩,⟨⟨Z363,(R Z4052 u78 78),(R Z7328 u16 16),Z363⟩,⟨(R Z1278 u27 27),Z4896,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2098,Z5342,Z2098,Z2098⟩,⟨(R Z2972 u60 60),(R Z5853 u56 56),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u107 Z545 107),Z4248,(R (R Z7603 u30 30) u94 94),(R u107 Z545 107)⟩,⟨Z1507,(R Z5000 u27 27),Z1507,Z1507⟩,⟨(R u109 Z2323 109),Z5476,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u128 Z3292 128),(R (R Z6254 u16 16) u92 92),(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3553,(R Z6732 u16 16),(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4508 u27 27),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1861,(R Z5142 u78 78),Z1861,Z1861⟩,⟨(R u113 Z2617 113),Z5602,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z267,Z3799,(R (R Z7098 u30 30) u94 94),Z267⟩,⟨(R (R Z1041 u88 88) u92 92),(R (R Z4770 u23 23) u87 87),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z2012,(R Z5250 u27 27),Z2012,Z2012⟩,⟨Z2787,(R Z5739 u56 56),Z2787,Z2787⟩⟩,⟨⟨Z392,(R Z4107 u56 56),(R (R (R Z7368 u16 16) u30 30) u94 94),Z392⟩,⟨Z1310,(R (R Z4917 u56 56) u78 78),Z1310,Z1310⟩,⟨Z2198,Z5374,Z2198,Z2198⟩,⟨(R u124 (R u107 Z3031 107) 124),Z5980,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R Z591 u16 16),Z4320,(R Z7668 u88 88),(R Z591 u16 16)⟩,⟨Z1604,Z5035,Z1604,Z1604⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z5511 u23 23) u87 87),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3319,(R (R Z6316 u30 30) u94 94),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z162,Z3614,(R (R Z6797 u30 30) u94 94),Z162⟩,⟨Z931,Z4572,Z931,Z931⟩,⟨(R Z1889 u108 108),(R Z5185 u78 78),(R Z1889 u108 108),(R Z1889 u108 108)⟩,⟨(R u124 Z2668 124),Z5631,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z296,Z3854,(R Z7182 u16 16),Z296⟩,⟨Z1096,Z4812,Z1096,Z1096⟩,⟨Z2047,Z5280,Z2047,Z2047⟩,⟨(R Z2837 u87 87),Z5768,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4148 u78 78),(R (R Z7454 u30 30) u94 94),(R u65 Z446 65)⟩,⟨(R (R Z1355 u92 92) u94 94),(R Z4940 u27 27),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u43 Z2222 43),Z5402,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u45 Z3121 45),(R Z6038 u16 16),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4392 u23 23) u87 87),(R (R Z7769 u30 30) u94 94),(R u45 Z634 45)⟩,⟨(R u128 Z1661 128),(R Z5067 u78 78),(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R u49 Z2499 49),(R (R (R Z5531 u23 23) u27 27) u87 87),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3378,Z6424,Z3378,Z3378⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39301 ok39301)
