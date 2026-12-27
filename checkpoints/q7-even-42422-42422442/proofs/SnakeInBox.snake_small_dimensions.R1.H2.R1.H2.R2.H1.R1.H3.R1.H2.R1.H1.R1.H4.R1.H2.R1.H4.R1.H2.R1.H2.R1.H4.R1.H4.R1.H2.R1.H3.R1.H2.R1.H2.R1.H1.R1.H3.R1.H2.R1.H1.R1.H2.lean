import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s20441 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178857) (lf 90117) (lf 90117)) (node (lf 1466531) (lf 100063611633710) (lf 1466531) (lf 1466531)) (node (lf 117111747289221) (lf 8707718964792682594318) (lf 117111747289221) (lf 117111747289221)) (lf 13282196222757368004680)) (node (node (lf 110511187370119) (lf 112163273244748) (lf 110511187370119) (lf 110511187370119)) (node (lf 32438747488267) (lf 954873077803057216) (lf 32438747488267) (lf 32438747488267)) (node (lf 1062970472097415308) (lf 1044931881311469616) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 134706483601589)) (node (node (lf 26939175854093) (lf 918817891968090136) (lf 26939175854093) (lf 26939175854093)) (node (lf 11215908654132547092496) (lf 1044957720103157796) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1777815) (lf 9003083055948826001446) (lf 1777815) (lf 1777815)) (lf 3293449)) (node (node (lf 12282224791) (lf 1144001175226794014) (lf 12282224791) (lf 12282224791)) (node (lf 100067639099544) (lf 5460875833932270125068) (lf 100067639099544) (lf 100067639099544)) (lf 1827023) (lf 3375413))) (node (node (node (lf 1597579) (lf 3449251) (lf 1597579) (lf 1597579)) (node (lf 8412526040113556504708) (lf 116556286296110) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8486430125394151096454) (lf 8707601874500905631764) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 15906726059)) (node (node (lf 5033517067) (lf 837748699420655632) (lf 5033517067) (lf 5033517067)) (node (lf 24741897609229) (lf 123153356161088) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535523156041) (lf 129753110380624) (lf 44535523156041) (lf 44535523156041)) (lf 8121131113)) (node (node (lf 97316511015053) (lf 918821190502694940) (lf 97316511015053) (lf 97316511015053)) (node (lf 102816619602099) (lf 720654014831771656) (lf 102816619602099) (lf 102816619602099)) (node (lf 5973286937) (lf 8707718983484380266544) (lf 5973286937) (lf 5973286937)) (lf 3293461)) (node (node (lf 14563877001) (lf 918821193455861790) (lf 14563877001) (lf 14563877001)) (node (lf 138001528610987) (lf 87970326118412) (lf 138001528610987) (lf 138001528610987)) (lf 942147) (lf 3506497))) (node (node (node (lf 13221568645) (lf 13086752796) (lf 13221568645) (lf 13221568645)) (node (lf 22542605918217) (lf 1008905280631341108) (lf 22542605918217) (lf 22542605918217)) (node (lf 1044953874296258756) (lf 765702107344224292) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 69826438094895)) (node (node (lf 81000834017453136196747268) (lf 819734301314039824) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11879686285) (lf 1144037459111116896) (lf 11879686285) (lf 11879686285)) (node (lf 1990867) (lf 6567833613938326896676) (lf 1990867) (lf 1990867)) (lf 8523735103)) (node (node (lf 1220629) (lf 116553870065692) (lf 1220629) (lf 1220629)) (node (lf 16443154611) (lf 855771899257929736) (lf 16443154611) (lf 16443154611)) (lf 104576584825608356753915930) (lf 3473695)) (node (node (lf 1279072873654419468) (lf 918826691014000680) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 69823350956079) (lf 8560081960708442816524) (lf 69823350956079) (lf 69823350956079)) (lf 7047258181) (lf 3408207))) (node (node (node (lf 13355835527) (lf 107214866939962) (lf 13355835527) (lf 13355835527)) (node (lf 11342766217) (lf 1144014369366933558) (lf 11342766217) (lf 11342766217)) (node (lf 59928820162629) (lf 1062940782262845478) (lf 59928820162629) (lf 59928820162629)) (lf 15839592624)) (node (node (lf 43433863553039) (lf 1143993478646005776) (lf 43433863553039) (lf 43433863553039)) (node (lf 25841409253391) (lf 122606553661476) (lf 25841409253391) (lf 25841409253391)) (node (lf 729171) (lf 7010555472807673069606) (lf 729171) (lf 729171)) (lf 8120967233)) (node (node (lf 954862087250813074) (lf 8053587996) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 11437512784544503578646) (lf 7010528434717234380808) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 6510321693) (lf 3244331)) (node (node (lf 8191210140077751713934) (lf 918828887084367916) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 175926223028272) (lf 882793497424855054) (lf 175926223028272) (lf 175926223028272)) (lf 16443547813) (lf 3539287)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342697) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 99517413531813) (lf 112155286831150) (lf 99517413531813) (lf 99517413531813)) (node (lf 8412634141899923931268) (lf 747685509006147604) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 13282196222757233557544)) (node (node (lf 92919001391241) (lf 123153356161059) (lf 92919001391241) (lf 92919001391241)) (node (lf 90068884478223274941366282) (lf 927853678659469376) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100949364644900102929465414) (lf 882803394237464626) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 134706416484532)) (node (node (lf 44533509398543) (lf 83570937298968) (lf 44533509398543) (lf 44533509398543)) (node (lf 97318323159184) (lf 1004407182319927344) (lf 97318323159184) (lf 97318323159184)) (node (lf 1630359) (lf 9002803834970951778346) (lf 1630359) (lf 1630359)) (lf 3326221)) (node (node (lf 1261056275853262868) (lf 819741997895434270) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 12080971928) (lf 7010402336126691033100) (lf 12080971928) (lf 12080971928)) (lf 12986944728738600517712) (lf 3408183))) (node (node (node (lf 872488965) (lf 3375485) (lf 872488965) (lf 872488965)) (node (lf 56628540203047) (lf 918833285130879028) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535120437257) (lf 9002776801278559600660) (lf 44535120437257) (lf 44535120437257)) (lf 9224444023324234301610)) (node (node (lf 11476787339) (lf 711647910256951312) (lf 11476787339) (lf 11476787339)) (node (lf 59926672416805) (lf 1008916275747618888) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535523123217) (lf 1099008062188847212) (lf 44535523123217) (lf 44535523123217)) (lf 1007675)) (node (node (lf 97316510998665) (lf 86869471903772) (lf 97316510998665) (lf 97316510998665)) (node (lf 8929061901273753084066) (lf 639585919246123016) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 14564368537) (lf 1071953475720052784) (lf 14564368537) (lf 14564368537)) (lf 3473689)) (node (node (lf 3959676955) (lf 1144001175227400222) (lf 3959676955) (lf 3959676955)) (node (lf 1523892) (lf 6272631652368769122316) (lf 1523892) (lf 1523892)) (lf 1990885) (lf 3227973))) (node (node (node (lf 11074183301) (lf 107212987432990) (lf 11074183301) (lf 11074183301)) (node (lf 57727112241161) (lf 837769594302578742) (lf 57727112241161) (lf 57727112241161)) (node (lf 1044953874296242312) (lf 882795697656070180) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 17114718439)) (node (node (lf 95117487743109) (lf 900799095143661584) (lf 95117487743109) (lf 95117487743109)) (node (lf 130303739076749) (lf 1004399483054063624) (lf 130303739076749) (lf 130303739076749)) (node (lf 102762974726248130400632900) (lf 8707655926492527198244) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1148555359906676926)) (node (node (lf 29139004497941) (lf 1144013269854748700) (lf 29139004497941) (lf 29139004497941)) (node (lf 2007221) (lf 1098966279136378888) (lf 2007221) (lf 2007221)) (lf 2056413) (lf 3227941)) (node (node (lf 10551960982613777399830) (lf 1144006672785539112) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 34638576082975) (lf 8707718963693170966540) (lf 34638576082975) (lf 34638576082975)) (lf 7315693605) (lf 3539279))) (node (node (node (lf 40133315338247) (lf 116553870213155) (lf 40133315338247) (lf 40133315338247)) (node (lf 97318121808009) (lf 954865381221597242) (lf 97318121808009) (lf 97318121808009)) (node (lf 100344827939109294114947140) (lf 801734202898137130) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16846332147)) (node (node (lf 87420906365067) (lf 711652312061558808) (lf 87420906365067) (lf 87420906365067)) (node (lf 61026049810447) (lf 116010289201200) (lf 61026049810447) (lf 61026049810447)) (node (lf 680007) (lf 8707655927592038826022) (lf 680007) (lf 680007)) (lf 3219847)) (node (node (lf 1677910035) (lf 112158239719452) (lf 1677910035) (lf 1677910035)) (node (lf 12819292327) (lf 8560081958509419560968) (lf 12819292327) (lf 12819292327)) (lf 761933) (lf 3359023)) (node (node (lf 123705863905425) (lf 94566053576748) (lf 123705863905425) (lf 123705863905425)) (node (lf 1630403) (lf 6125057700878335901710) (lf 1630403) (lf 1630403)) (lf 7986815079) (lf 3473755)))) (node (node (node (node (lf 1335429) (lf 3342701) (lf 1335429) (lf 1335429)) (node (lf 99517413499013) (lf 8053588014) (lf 99517413499013) (lf 99517413499013)) (node (lf 5302198343) (lf 882793497827508244) (lf 5302198343) (lf 5302198343)) (lf 15638241449)) (node (node (lf 6198790635083801870468) (lf 1144037463741677664) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 837764100167843978) (lf 1144026463994478656) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 100949364644899552838074382) (lf 1098976176351641650) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 2023543)) (node (node (lf 44533509398537) (lf 927825094175735832) (lf 44533509398537) (lf 44533509398537)) (node (lf 32439284424723) (lf 1044957721042681906) (lf 32439284424723) (lf 32439284424723)) (node (lf 6510288981) (lf 8707718980185845383210) (lf 6510288981) (lf 6510288981)) (lf 3408145)) (node (node (lf 10268893333) (lf 9371783745845017919518) (lf 10268893333) (lf 10268893333)) (node (lf 11585104751532957909034) (lf 666609716033650700) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 1013431976714764448) (lf 3391803))) (node (node (node (lf 2483134469) (lf 3383707) (lf 2483134469) (lf 2483134469)) (node (lf 127004935774343) (lf 98964100087860) (lf 127004935774343) (lf 127004935774343)) (node (lf 99135164195684672269221896) (lf 7010564470111323176980) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 15906726093)) (node (node (lf 42332338626571) (lf 7527046280379342618640) (lf 42332338626571) (lf 42332338626571)) (node (lf 11879686315) (lf 1008918474770874444) (lf 11879686315) (lf 11879686315)) (node (lf 53331750395921) (lf 747687703466000420) (lf 53331750395921) (lf 53331750395921)) (lf 17114816699)) (node (node (lf 792721505079378060) (lf 92367030124572) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 29140480991253) (lf 6567707497755597504520) (lf 29140480991253) (lf 29140480991253)) (node (lf 1008925627771322520) (lf 9002866889763781591090) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3391773)) (node (node (lf 12550627475) (lf 810740296198815784) (lf 12550627475) (lf 12550627475)) (node (lf 1564735) (lf 9002749775282748817420) (lf 1564735) (lf 1564735)) (lf 1892547) (lf 3293511))) (node (node (node (lf 1105927) (lf 918828892922937388) (lf 1105927) (lf 1105927)) (node (lf 57727649128457) (lf 954863182198341686) (lf 57727649128457) (lf 57727649128457)) (node (lf 15772262603) (lf 1071946882005975076) (lf 15772262603) (lf 15772262603)) (lf 16040960177)) (node (node (lf 7527046280383705464964) (lf 1008885487811166224) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 34637904994347) (lf 87970326142988) (lf 34637904994347) (lf 34637904994347)) (node (lf 134704738771093) (lf 8707718976887310499876) (lf 134704738771093) (lf 134704738771093)) (lf 1040481)) (node (node (lf 46732801187861) (lf 100063611633692) (lf 46732801187861) (lf 46732801187861)) (node (lf 12148056213) (lf 738665111048454152) (lf 12148056213) (lf 12148056213)) (lf 2056403) (lf 3162407)) (node (node (lf 88521357615247) (lf 6862999537914772619308) (lf 88521357615247) (lf 88521357615247)) (node (lf 69823216607263) (lf 720657313769357326) (lf 69823216607263) (lf 69823216607263)) (lf 15906709733) (lf 3424597))) (node (node (node (lf 40134926082057) (lf 123151745286179) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104447385737) (lf 900822188109135930) (lf 128104447385737) (lf 128104447385737)) (node (lf 130305886871693) (lf 1044928582776586282) (lf 130305886871693) (lf 130305886871693)) (lf 2007157)) (node (node (lf 711647915559436422) (lf 83567179055128) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1450033) (lf 116011228725310) (lf 1450033) (lf 1450033)) (node (lf 778263) (lf 8707718977986822127654) (lf 778263) (lf 778263)) (lf 3318163)) (node (node (lf 3691241495) (lf 123153356161052) (lf 3691241495) (lf 3691241495)) (node (lf 16577388711) (lf 8781505937789120135176) (lf 16577388711) (lf 16577388711)) (lf 15101305037) (lf 3211569)) (node (node (lf 123156108083344) (lf 954857687056285740) (lf 123156108083344) (lf 123156108083344)) (node (lf 97926681079912863791333380) (lf 8707610878401625505806) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15638257863) (lf 3408225)))) (node (node (node (node (lf 1335431) (lf 3277173) (lf 1335431) (lf 1335431)) (node (lf 6641602578041397330052) (lf 112158239719470) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15503794375) (lf 1098966279941685268) (lf 15503794375) (lf 15503794375)) (lf 7449976939)) (node (node (lf 1138699) (lf 684626312492679184) (lf 1138699) (lf 1138699)) (node (lf 1417261) (lf 1144027563506122816) (lf 1417261) (lf 1417261)) (node (lf 1071978770998051014) (lf 107762877595716) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 16577880247)) (node (node (lf 10035389090457605750792) (lf 1143997876692516888) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 92487031319406406334308386) (lf 5239505895649074839560) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 6510288969) (lf 9003083058147849257002) (lf 6510288969) (lf 6510288969)) (lf 3522833)) (node (node (lf 119307280490633) (lf 954849988058808350) (lf 119307280490633) (lf 119307280490633)) (node (lf 12819325099) (lf 765699906978791436) (lf 12819325099) (lf 12819325099)) (lf 876645) (lf 3375425))) (node (node (node (lf 4630814725) (lf 107212584779800) (lf 4630814725) (lf 4630814725)) (node (lf 8486322021408760414342) (lf 900818889574252596) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128106595147913) (lf 9002893894868871446548) (lf 128106595147913) (lf 128106595147913)) (lf 15906480301)) (node (node (lf 42334217707533) (lf 79172890640400) (lf 42334217707533) (lf 42334217707533)) (node (lf 130303739125925) (lf 1008919574282502222) (lf 130303739125925) (lf 130303739125925)) (node (lf 942163) (lf 6494019616045590200356) (lf 942163) (lf 942163)) (lf 958573)) (node (node (lf 82814444134824463330082835) (lf 100059182383132) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1387172460461703188) (lf 747685508200841224) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 680011) (lf 9003074055346641010738) (lf 680011) (lf 680011)) (lf 3522845)) (node (node (lf 10478164980977407000588) (lf 900812289283194920) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 69823350956091) (lf 7010528436916257636364) (lf 69823350956091) (lf 69823350956091)) (lf 8929278100447367282850) (lf 3375437))) (node (node (node (lf 79187223900077411688054791) (lf 13087211566) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 92919941079177) (lf 918834387595395126) (lf 92919941079177) (lf 92919941079177)) (node (lf 1679437) (lf 801732003874881574) (lf 1679437) (lf 1679437)) (lf 130857723297968)) (node (node (lf 1171471) (lf 918813496874467344) (lf 1171471) (lf 1171471)) (node (lf 26941189316623) (lf 81369431146516) (lf 26941189316623) (lf 26941189316623)) (node (lf 8117540287063797563540) (lf 9003074047650059616292) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 8523620417)) (node (node (lf 117108257235077) (lf 112155286831132) (lf 117108257235077) (lf 117108257235077)) (node (lf 1499191) (lf 747672310303211528) (lf 1499191) (lf 1499191)) (lf 9224371956932425629850) (lf 3326247)) (node (node (lf 8191075032088930599054) (lf 819749698234925100) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 140200551833759) (lf 765699907113009166) (lf 140200551833759) (lf 140200551833759)) (lf 16443613413) (lf 3359063))) (node (node (node (lf 79791760605869319544422404) (lf 13087211584) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8560081976655523119240) (lf 1008908579166224442) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1062970472097464516) (lf 801737501433020464) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 8121131061)) (node (node (lf 927828394321764486) (lf 819738703118647320) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 26941189333009) (lf 134154579869812) (lf 26941189333009) (lf 26941189333009)) (node (lf 1777875) (lf 1044926379995037734) (lf 1777875) (lf 1777875)) (lf 3547567)) (node (node (lf 10268893319) (lf 819741997224280094) (lf 10268893319) (lf 10268893319)) (node (lf 12282405033) (lf 1062924286098538504) (lf 12282405033) (lf 12282405033)) (lf 778319) (lf 3227955)) (node (node (lf 417827) (lf 98964099989550) (lf 417827) (lf 417827)) (node (lf 125907840344261) (lf 792711605111881742) (lf 125907840344261) (lf 125907840344261)) (lf 16577781927) (lf 3228003))))) (node (node (node (node (node (lf 155653) (lf 3211625) (lf 155653) (lf 155653)) (node (lf 88255274378863047984037892) (lf 102258876825646) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125907840311429) (lf 9002866869972572291086) (lf 125907840311429) (lf 125907840311429)) (lf 13282196222757368004648)) (node (node (lf 84122371432581) (lf 113262784872526) (lf 84122371432581) (lf 84122371432581)) (node (lf 58827831894059) (lf 1008916274136809536) (lf 58827831894059) (lf 58827831894059)) (node (lf 44535523139655) (lf 1062946279820984368) (lf 44535523139655) (lf 44535523139655)) (lf 134705544077493)) (node (node (lf 44531361898509) (lf 927825091357048856) (lf 44531361898509) (lf 44531361898509)) (node (lf 11879686313) (lf 950356289538883622) (lf 11879686313) (lf 11879686313)) (node (lf 1728711) (lf 792726998274670634) (lf 1728711) (lf 1728711)) (lf 3178765)) (node (node (lf 1253401) (lf 810734798640676894) (lf 1253401) (lf 1253401)) (node (lf 12215287976) (lf 720654015100207116) (lf 12215287976) (lf 12215287976)) (lf 2089183) (lf 3391797))) (node (node (node (lf 1597587) (lf 3473785) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 123153356161070) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 6494001592850987663380) (lf 1646665) (lf 1646665)) (lf 16846282987)) (node (node (lf 9597722763) (lf 79169132396560) (lf 9597722763) (lf 9597722763)) (node (lf 59926403964965) (lf 1144037459110920256) (lf 59926403964965) (lf 59926403964965)) (node (lf 53331750412365) (lf 130852622024784) (lf 53331750412365) (lf 53331750412365)) (lf 13872496543863466164312)) (node (node (lf 88520417992841) (lf 927828389891653660) (lf 88520417992841) (lf 88520417992841)) (node (lf 133603213615283) (lf 6272532570977943535624) (lf 133603213615283) (lf 133603213615283)) (node (lf 8120901657) (lf 9002866888664269963312) (lf 8120901657) (lf 8120901657)) (lf 3375385)) (node (node (lf 7969714099905612644488) (lf 927828392710619166) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 9224227823600260169882) (lf 1044923083876270092) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 106994141370981130044981282) (lf 3547567))) (node (node (node (lf 10000375941) (lf 123156241842204) (lf 10000375941) (lf 10000375941)) (node (lf 57727112241189) (lf 9371954894725486215220) (lf 57727112241189) (lf 57727112241189)) (node (lf 972888033719779464) (lf 792723705108496420) (lf 972888033719779464) (lf 972888033719779464)) (lf 13503516619794991923246)) (node (node (lf 81000834017453136398098436) (lf 819734305072136208) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 15906250925) (lf 630578720192692232) (lf 15906250925) (lf 15906250925)) (node (lf 1728659) (lf 7010555471708161441828) (lf 1728659) (lf 1728659)) (lf 140204310388927)) (node (node (lf 15944596496403) (lf 8053440540) (lf 15944596496403) (lf 15944596496403)) (node (lf 12148170917) (lf 87970057682952) (lf 12148170917) (lf 12148170917)) (lf 1827037) (lf 3522847)) (node (node (lf 1302559) (lf 954855488033030184) (lf 1302559) (lf 1302559)) (node (lf 69823350956063) (lf 8707655913298387664908) (lf 69823350956063) (lf 69823350956063)) (lf 7047258149) (lf 3440975))) (node (node (node (lf 11208417415) (lf 109964249595968) (lf 11208417415) (lf 11208417415)) (node (lf 15637749927) (lf 900822184887844922) (lf 15637749927) (lf 15637749927)) (node (lf 44535388872717) (lf 1071947981517602854) (lf 44535388872717) (lf 44535388872717)) (lf 1990771)) (node (node (lf 43433863667727) (lf 83567178907672) (lf 43433863667727) (lf 43433863667727)) (node (lf 61026049810471) (lf 116009618112550) (lf 61026049810471) (lf 61026049810471)) (node (lf 729159) (lf 7231916401692590342182) (lf 729159) (lf 729159)) (lf 3162371)) (node (node (lf 954862087049461892) (lf 139646432968732) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11437512784544503480342) (lf 765686708812726280) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 6241820749) (lf 3309867)) (node (node (lf 88521357598865) (lf 927836086473326636) (lf 88521357598865) (lf 88521357598865)) (node (lf 565315) (lf 87970460336142) (lf 565315) (lf 565315)) (lf 15369543845) (lf 3359067)))) (node (node (node (node (lf 1106053) (lf 3178861) (lf 1106053) (lf 1106053)) (node (lf 95119098552453) (lf 113254932676654) (lf 95119098552453) (lf 95119098552453)) (node (lf 8412670170696942895236) (lf 765699907515662356) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15638257865)) (node (node (lf 110511187435657) (lf 123156242038880) (lf 110511187435657) (lf 110511187435657)) (node (lf 90068884532266470469812234) (lf 954875276826345536) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 100948774286038799349235726) (lf 97867272945714) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 1103514964915290292)) (node (node (lf 26939175837705) (lf 1143997876692058136) (lf 26939175837705) (lf 26939175837705)) (node (lf 1466419) (lf 1044951123838697520) (lf 1466419) (lf 1466419)) (node (lf 2023575) (lf 8560090984400371990570) (lf 2023575) (lf 2023575)) (lf 3293455)) (node (node (lf 10330573011789929414664) (lf 819742001653530654) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1531963) (lf 639588118269378572) (lf 1531963) (lf 1531963)) (lf 123709890961569) (lf 3424567))) (node (node (node (lf 1409359877) (lf 3391869) (lf 1409359877) (lf 1409359877)) (node (lf 88859811120685952419553314) (lf 927840484519837748) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 57729259970569) (lf 6567833605142233874452) (lf 57729259970569) (lf 57729259970569)) (lf 1941613)) (node (node (lf 13624270987) (lf 711647914015047696) (lf 13624270987) (lf 13624270987)) (node (lf 59926672416781) (lf 1144024264971583560) (lf 59926672416781) (lf 59926672416781)) (node (lf 53331750412305) (lf 6494001601647080685604) (lf 53331750412305) (lf 53331750412305)) (lf 8523833403)) (node (node (lf 6493974569610265067656) (lf 1144001175226662940) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 8929043885775664726162) (lf 8781289765007005958152) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 15101272265) (lf 1098975073886928944) (lf 15101272265) (lf 15101272265)) (lf 3490073)) (node (node (lf 10671579283) (lf 774711499179786280) (lf 10671579283) (lf 10671579283)) (node (lf 1523884) (lf 6493992581253686394892) (lf 1523884) (lf 1523884)) (lf 1876163) (lf 3260741))) (node (node (node (lf 13221666949) (lf 107212987891742) (lf 13221666949) (lf 13221666949)) (node (lf 26940786647049) (lf 900819985864589366) (lf 26940786647049) (lf 26940786647049)) (node (lf 1663051) (lf 90170691551268) (lf 1663051) (lf 1663051)) (lf 16040911055)) (node (node (lf 112711552868493) (lf 918813493921579024) (lf 112711552868493) (lf 112711552868493)) (node (lf 15906218125) (lf 116007604191240) (lf 15906218125) (lf 15906218125)) (node (lf 102762089264516544363790356) (lf 9002803831672416895012) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 1148553160883421374)) (node (node (lf 46731190542357) (lf 837769590141796380) (lf 46731190542357) (lf 46731190542357)) (node (lf 12148056213) (lf 6125057697579801018376) (lf 12148056213) (lf 12148056213)) (lf 1810587) (lf 3260709)) (node (node (lf 10551960982613777399822) (lf 810742494416715820) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 69823216705583) (lf 882782498147827724) (lf 69823216705583) (lf 69823216705583)) (lf 7852564549) (lf 3244369))) (node (node (node (lf 22541666230281) (lf 116559171977280) (lf 22541666230281) (lf 22541666230281)) (node (lf 128104984289445) (lf 1008908577555349562) (lf 128104984289445) (lf 128104984289445)) (node (lf 100344237589254090412032012) (lf 855777398426681386) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16443662515)) (node (node (lf 87420906365063) (lf 756688304577249304) (lf 87420906365063) (lf 87420906365063)) (node (lf 61027123585039) (lf 122607358967856) (lf 61027123585039) (lf 61027123585039)) (node (lf 974931) (lf 9002803832771928522790) (lf 974931) (lf 974931)) (lf 3252619)) (node (node (lf 2080579607) (lf 954876376337989660) (lf 2080579607) (lf 2080579607)) (node (lf 12819292311) (lf 801715505831755784) (lf 12819292311) (lf 12819292311)) (lf 6241755165) (lf 3408175)) (node (node (lf 88521290481808) (lf 1144008871808335916) (lf 88521290481808) (lf 88521290481808)) (node (lf 1663171) (lf 6567779558648170446862) (lf 1663171) (lf 1663171)) (lf 7047274535) (lf 3539291)))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 1597573) (lf 1597573)) (node (lf 125906229502117) (lf 139646432968750) (lf 125906229502117) (lf 125906229502117)) (node (lf 4899528711) (lf 87970862989332) (lf 4899528711) (lf 4899528711)) (lf 15638012073)) (node (node (lf 7379382255801213173892) (lf 139648916504696) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1053936882281627786) (lf 954876376337989696) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 113813078204559) (lf 882809991307231294) (lf 113813078204559) (lf 113813078204559)) (lf 8121147447)) (node (node (lf 10035244958226898321416) (lf 8265096191712208519192) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 63225878470707) (lf 1044957721847988286) (lf 63225878470707) (lf 63225878470707)) (node (lf 5973385289) (lf 8560172049193664806954) (lf 5973385289) (lf 5973385289)) (lf 3440913)) (node (node (lf 10805780631) (lf 900806791725056030) (lf 10805780631) (lf 10805780631)) (node (lf 11585104751532957909018) (lf 9002677717688710758412) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 123709958095008) (lf 3440955))) (node (node (node (lf 4630618117) (lf 107212047908880) (lf 4630618117) (lf 4630618117)) (node (lf 819747502366670982) (lf 1144013269854847028) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 99135754527527676485877768) (lf 8707664924895688933396) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 15906726061)) (node (node (lf 15944059559941) (lf 774698308798349328) (lf 15944059559941) (lf 15944059559941)) (node (lf 97318390292621) (lf 9371954907919625748556) (lf 97318390292621) (lf 97318390292621)) (node (lf 53331750363153) (lf 8560036937906308562980) (lf 53331750363153) (lf 53331750363153)) (lf 16846315707)) (node (node (lf 792721505079378056) (lf 94562295316508) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 64324987412517) (lf 666607517010395144) (lf 64324987412517) (lf 64324987412517)) (node (lf 1007709) (lf 9002893911361545863218) (lf 1007709) (lf 1007709)) (lf 3440925)) (node (node (lf 12550627467) (lf 7527082322370501181480) (lf 12550627467) (lf 12550627467)) (node (lf 35738356244535) (lf 6494001588452941152268) (lf 35738356244535) (lf 35738356244535)) (lf 1990891) (lf 3408201))) (node (node (node (lf 1006706695) (lf 107213927415852) (lf 1006706695) (lf 1006706695)) (node (lf 10920940892388331929608) (lf 1008906378532094006) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 13758980235) (lf 1098968479770247204) (lf 13758980235) (lf 13758980235)) (lf 16040927409)) (node (node (lf 918828891648401546) (lf 79172890787856) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 26941189349391) (lf 122606285078542) (lf 26941189349391) (lf 26941189349391)) (node (lf 134705007206549) (lf 9002866882067200196644) (lf 134705007206549) (lf 134705007206549)) (lf 1040449)) (node (node (lf 83418980840614172431630340) (lf 102258876825628) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 16443154597) (lf 8560027915313891016712) (lf 16443154597) (lf 16443154597)) (lf 2056395) (lf 3211559)) (node (node (lf 88521357582479) (lf 810742495222071340) (lf 88521357582479) (lf 88521357582479)) (node (lf 105015911309471) (lf 6051198666989325418510) (lf 105015911309471) (lf 105015911309471)) (lf 16443580645) (lf 3473749))) (node (node (node (lf 79790579942186610048679940) (lf 123156241842240) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11879653513) (lf 918836586618650682) (lf 11879653513) (lf 11879653513)) (node (lf 130306960629957) (lf 1062942981286101034) (lf 130306960629957) (lf 130306960629957)) (lf 7852679253)) (node (node (lf 7600770206283894702214) (lf 83570937151512) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 35737416622125) (lf 122608298491966) (lf 35737416622125) (lf 35737416622125)) (node (lf 581655) (lf 9002866883166711824422) (lf 581655) (lf 581655)) (lf 3326211)) (node (node (lf 3691175943) (lf 139646433427484) (lf 3691175943) (lf 3691175943)) (node (lf 105015642841255) (lf 882780299124572168) (lf 105015642841255) (lf 105015642841255)) (lf 14832804045) (lf 3244337)) (node (node (lf 303139) (lf 1008900882584829996) (lf 303139) (lf 303139)) (node (lf 97926681115941660810297348) (lf 8781397854696597929998) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15638257831) (lf 3514795)))) (node (node (node (node (lf 1597575) (lf 3252619) (lf 1597575) (lf 1597575)) (node (lf 8412526040113757855906) (lf 1008919572671741998) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 13490512007) (lf 6125057704176870785044) (lf 13490512007) (lf 13490512007)) (lf 7315742763)) (node (node (lf 1006739467) (lf 684626316250775568) (lf 1006739467) (lf 1006739467)) (node (lf 26941055131685) (lf 1008922871206674496) (lf 26941055131685) (lf 26941055131685)) (node (lf 999912930287337614) (lf 1062957274937262148) (lf 999912930287337614) (lf 999912930287337614)) (lf 17114783975)) (node (node (lf 10035389090457605734408) (lf 819741997224149020) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 92487031301390908245950482) (lf 720652915320127496) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8120967257) (lf 7010564485504485965872) (lf 8120967257) (lf 8120967257)) (lf 3358995)) (node (node (lf 14563877013) (lf 1008893184392560670) (lf 14563877013) (lf 14563877013)) (node (lf 12819325083) (lf 792721504743063564) (lf 12819325083) (lf 12819325083)) (lf 942181) (lf 3408193))) (node (node (node (lf 9463472261) (lf 89620399194136) (lf 9463472261) (lf 9463472261)) (node (lf 1035927981061849222) (lf 918833288083767348) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128107668906181) (lf 1098959680724140052) (lf 128107668906181) (lf 128107668906181)) (lf 1067481769849749676)) (node (node (lf 42334217805837) (lf 810727102059282448) (lf 42334217805837) (lf 42334217805837)) (node (lf 11611234445) (lf 1144027563506466894) (lf 11611234445) (lf 11611234445)) (node (lf 679955) (lf 7010528450110397169700) (lf 679955) (lf 679955)) (lf 1711434936395595868)) (node (node (lf 10403094675) (lf 102258474074140) (lf 10403094675) (lf 10403094675)) (node (lf 1387172460461588500) (lf 765699906710355976) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 679963) (lf 1098986069003206724) (lf 679963) (lf 679963)) (lf 3359007)) (node (node (lf 1279072873654468628) (lf 1008898681950699560) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 35738356211759) (lf 8560054939110678544396) (lf 35738356211759) (lf 35738356211759)) (lf 1876069) (lf 3391821))) (node (node (node (lf 9597689991) (lf 107214598504502) (lf 9597689991) (lf 9597689991)) (node (lf 11879653543) (lf 927841586850152502) (lf 11879653543) (lf 11879653543)) (node (lf 44535388921925) (lf 855775199403425830) (lf 44535388921925) (lf 44535388921925)) (lf 130857723297968)) (node (node (lf 25839664226311) (lf 927820696129224720) (lf 25839664226311) (lf 25839664226311)) (node (lf 61026184060967) (lf 90170691575844) (lf 61026184060967) (lf 61026184060967)) (node (lf 9003002018649834406036) (lf 7231889380094826070054) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 991329)) (node (node (lf 117110136316053) (lf 113254932676636) (lf 117110136316053) (lf 117110136316053)) (node (lf 34638307680295) (lf 8560036922513145774088) (lf 34638307680295) (lf 34638307680295)) (lf 6510321749) (lf 3457321)) (node (node (lf 8191210140627843104918) (lf 837764092986343468) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 105015844192414) (lf 792721504877281294) (lf 105015844192414) (lf 105015844192414)) (lf 15906676933) (lf 3408215))) (node (node (node (lf 84122371432583) (lf 139648916504640) (lf 84122371432583) (lf 84122371432583)) (node (lf 1400875) (lf 1144016568390189114) (lf 1400875) (lf 1400875)) (node (lf 990904631520952460) (lf 855780696961564720) (lf 990904631520952460) (lf 990904631520952460)) (lf 66528305913909)) (node (node (lf 927828394254614662) (lf 837753097870065688) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 35737416622097) (lf 134155385176180) (lf 35737416622097) (lf 35737416622097)) (node (lf 1827033) (lf 1071947978161913894) (lf 1827033) (lf 1827033)) (lf 3490055)) (node (node (lf 12282175639) (lf 837756396002197534) (lf 12282175639) (lf 12282175639)) (node (lf 12282405017) (lf 1071931485487497224) (lf 12282405017) (lf 12282405017)) (lf 1040479) (lf 3277107)) (node (node (lf 1351843) (lf 1144013269854748718) (lf 1351843) (lf 1351843)) (node (lf 125908377215173) (lf 7231979438893234110478) (lf 125908377215173) (lf 125908377215173)) (lf 15503777959) (lf 3260771))))) (node (node (node (node (node (lf 155655) (lf 3228009) (lf 155655) (lf 155655)) (node (lf 88255274414891845003001860) (lf 102262634922030) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8412670172896167502018) (lf 1098956382189256718) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 13282128667113555558440)) (node (node (lf 92918464454789) (lf 116559172272212) (lf 92918464454789) (lf 92918464454789)) (node (lf 90067113590792198824411146) (lf 109959216431168) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535523106831) (lf 1071953479075741744) (lf 44535523106831) (lf 44535523106831)) (lf 134706416615636)) (node (node (lf 26939175854089) (lf 954846689523925016) (lf 26939175854089) (lf 26939175854089)) (node (lf 11879686289) (lf 91265035796518) (lf 11879686289) (lf 11879686289)) (node (lf 2023635) (lf 8560081977201117233194) (lf 2023635) (lf 2023635)) (lf 3244301)) (node (node (lf 1261021641035644936) (lf 810734802398773278) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12215287960) (lf 6493893502061884063756) (lf 12215287960) (lf 12215287960)) (lf 1826975) (lf 3506485))) (node (node (node (lf 7158066364012550996100) (lf 3187075) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 30239724216359) (lf 139646433427502) (lf 30239724216359) (lf 30239724216359)) (node (lf 40136939708425) (lf 6567788569145960087572) (lf 40136939708425) (lf 40136939708425)) (lf 16040943819)) (node (node (lf 11476770955) (lf 927820693310242832) (lf 11476770955) (lf 11476770955)) (node (lf 59926403964941) (lf 139646433427520) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535523155985) (lf 134151156957264) (lf 44535523155985) (lf 44535523155985)) (lf 2056315)) (node (node (lf 97316511015049) (lf 954849988058529820) (lf 97316511015049) (lf 97316511015049)) (node (lf 133603213631667) (lf 6493893499862860808200) (lf 133603213631667) (lf 133603213631667)) (node (lf 15101272277) (lf 8560172052492199690288) (lf 15101272277) (lf 15101272277)) (lf 3408153)) (node (node (lf 2080612379) (lf 954849990474891294) (lf 2080612379) (lf 2080612379)) (node (lf 12550840493) (lf 1062937482385784844) (lf 12550840493) (lf 12550840493)) (lf 1892581) (lf 3178821))) (node (node (node (lf 11074117765) (lf 13087211548) (lf 11074117765) (lf 11074117765)) (node (lf 26940786663433) (lf 1144013269855305780) (lf 26940786663433) (lf 26940786663433)) (node (lf 1044945627757707400) (lf 801730904363253796) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 17114718443)) (node (node (lf 95117487743115) (lf 837748699823554576) (lf 95117487743115) (lf 95117487743115)) (node (lf 11611185293) (lf 1004392885984198664) (lf 11611185293) (lf 11611185293)) (node (lf 1744981) (lf 792723699739787300) (lf 1744981) (lf 1744981)) (lf 1148555360443678942)) (node (node (lf 46730922074131) (lf 98960341893148) (lf 46730922074131) (lf 46730922074131)) (node (lf 1482917) (lf 1062937482117349384) (lf 1482917) (lf 1482917)) (lf 1810643) (lf 3178789)) (node (node (lf 34636696838159) (lf 1008898683561574440) (lf 34636696838159) (lf 34636696838159)) (node (lf 34638576148527) (lf 8560090967907697573900) (lf 34638576148527) (lf 34638576148527)) (lf 7852630117) (lf 3457359))) (node (node (node (lf 13356032135) (lf 112163272884288) (lf 13356032135) (lf 13356032135)) (node (lf 128104447402121) (lf 918836583665762362) (lf 128104447402121) (lf 128104447402121)) (node (lf 59928820162573) (lf 1098969579281874982) (lf 59928820162573) (lf 59928820162573)) (lf 7852679219)) (node (node (lf 81604190059559036492267526) (lf 83570937004056) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 34637770743823) (lf 122606687879206) (lf 34637770743823) (lf 34637770743823)) (node (lf 974937) (lf 792724799251415078) (lf 974937) (lf 974937)) (lf 3187075)) (node (node (lf 954862087250813060) (lf 927851479636181020) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12819292339) (lf 8781415865796572561416) (lf 12819292339) (lf 12819292339)) (lf 761941) (lf 3326251)) (node (node (lf 123705863954585) (lf 954857684640202796) (lf 123705863954585) (lf 123705863954585)) (node (lf 581699) (lf 1062937482520002574) (lf 581699) (lf 581699)) (lf 1892455) (lf 3391835)))) (node (node (node (node (lf 1138821) (lf 3244397) (lf 1138821) (lf 1138821)) (node (lf 125905692598437) (lf 116553870213166) (lf 125905692598437) (lf 125905692598437)) (node (lf 8412670172895966150788) (lf 792721505279934484) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15638257833)) (node (node (lf 110512261177481) (lf 123153356161091) (lf 110512261177481) (lf 110512261177481)) (node (lf 90068884532267569981440010) (lf 1008918473160097856) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 100949364644900102929465358) (lf 1062947379332612146) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1103514964915290292)) (node (node (lf 44531361882121) (lf 900803496411463704) (lf 44531361882121) (lf 44531361882121)) (node (lf 32439284441139) (lf 1044957720908464176) (lf 32439284441139) (lf 32439284441139)) (node (lf 9076798002143725928598) (lf 9002812842170206535722) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3326223)) (node (node (lf 1261056275853262856) (lf 837756396404949022) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 34638576115755) (lf 8707502790911056789516) (lf 34638576115755) (lf 34638576115755)) (lf 123709958095064) (lf 3506487))) (node (node (node (lf 2483101701) (lf 3416479) (lf 2483101701) (lf 2483101701)) (node (lf 88859811084653856798556166) (lf 954862082686713908) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729796874249) (lf 7010555462912068419604) (lf 57729796874249) (lf 57729796874249)) (lf 7315497005)) (node (node (lf 1155085) (lf 756683906530738192) (lf 1155085) (lf 1155085)) (node (lf 59926403915789) (lf 927853681478058060) (lf 59926403915789) (lf 59926403915789)) (node (lf 53331750395977) (lf 6567788577942053109796) (lf 53331750395977) (lf 53331750395977)) (lf 17114816755)) (node (node (lf 720655664502898824) (lf 92362064068636) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 8929061900174174208146) (lf 720657313366704136) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 15101272217) (lf 9003056039848619868208) (lf 15101272217) (lf 15101272217)) (lf 3522841)) (node (node (lf 10671579275) (lf 774711502937882664) (lf 10671579275) (lf 10671579275)) (node (lf 12483723436) (lf 7010501415318493364236) (lf 12483723436) (lf 12483723436)) (lf 1925351) (lf 3293509))) (node (node (node (lf 13221798021) (lf 107213658521640) (lf 13221798021) (lf 13221798021)) (node (lf 57727649128485) (lf 918834384642506806) (lf 57727649128485) (lf 57727649128485)) (node (lf 5302231115) (lf 1044925284241702948) (lf 5302231115) (lf 5302231115)) (lf 17114718415)) (node (node (lf 774698310208405636) (lf 927820693310537744) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8707655931444491223180) (lf 122604673957896) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 102762974726248130400632852) (lf 7010564478907416199204) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 9408965512754617893054)) (node (node (lf 46730922074117) (lf 100059853537308) (lf 46730922074117) (lf 46730922074117)) (node (lf 16443154597) (lf 6493992579054663139336) (lf 16443154597) (lf 16443154597)) (lf 2056415) (lf 3309861)) (node (node (lf 10551960982613777367054) (lf 918828887084220460) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 69823216705567) (lf 1044912086343876620) (lf 69823216705567) (lf 69823216705567)) (lf 7852564517) (lf 3375445))) (node (node (node (lf 40133852274697) (lf 116553870237760) (lf 40133852274697) (lf 40133852274697)) (node (lf 11342749833) (lf 102262634971194) (lf 11342749833) (lf 11342749833)) (node (lf 100344827939109294114947084) (lf 882798996190953514) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16577880243)) (node (node (lf 113810124972175) (lf 774702703086764056) (lf 113810124972175) (lf 113810124972175)) (node (lf 91276186993368266130636814) (lf 116010423418930) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 679959) (lf 8560090982201348735014) (lf 679959) (lf 679959)) (lf 3285391)) (node (node (lf 1677910023) (lf 113257751363612) (lf 1677910023) (lf 1677910023)) (node (lf 16577454263) (lf 9002812823478508863496) (lf 16577454263) (lf 16577454263)) (lf 761885) (lf 3440943)) (node (node (lf 123156108132504) (lf 900814491527741484) (lf 123156108132504) (lf 123156108132504)) (node (lf 1613893) (lf 9002749776382260445198) (lf 1613893) (lf 1613893)) (lf 16040927463) (lf 3318163)))) (node (node (node (node (lf 1138823) (lf 3342703) (lf 1138823) (lf 1138823)) (node (lf 125905692565637) (lf 918844280247222318) (lf 125905692565637) (lf 125905692565637)) (node (lf 98531217785703672605851654) (lf 1062937482922655764) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1049465172316979368)) (node (node (lf 7379454313395251101828) (lf 139651063988344) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8633913990596238000266) (lf 1008919572671742016) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 131405532717199) (lf 104464342712382) (lf 131405532717199) (lf 131405532717199)) (lf 7986896951)) (node (node (lf 10035389073414974177288) (lf 954846691940007960) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 63225610002451) (lf 1099005866588143720) (lf 63225610002451) (lf 63225610002451)) (node (lf 8120901717) (lf 1044928579018293290) (lf 8120901717) (lf 8120901717)) (lf 3457297)) (node (node (lf 10805780629) (lf 918821190502973470) (lf 10805780629) (lf 10805780629)) (node (lf 11585104751532957843482) (lf 738678309214519308) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 123709958062240) (lf 3506491))) (node (node (node (lf 2483200005) (lf 107212048367632) (lf 2483200005) (lf 2483200005)) (node (lf 1035927981128999074) (lf 7527172400960118521908) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 99135754527527676485861384) (lf 9002866873271107174420) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 15906676941)) (node (node (lf 24740957921293) (lf 810727101253926928) (lf 24740957921293) (lf 24740957921293)) (node (lf 11611234469) (lf 1144026463994839116) (lf 11611234469) (lf 11611234469)) (node (lf 12396576851988690042896) (lf 8781397866791225835556) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 16846250171)) (node (node (lf 792721505079361672) (lf 954857684640038940) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 64324987412501) (lf 9002677715489687502856) (lf 64324987412501) (lf 64324987412501)) (node (lf 761883) (lf 8781695112063214223410) (lf 761883) (lf 761883)) (lf 3473693)) (node (node (lf 15944730714125) (lf 7822230227550390878248) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356244527) (lf 8560036924712169029644) (lf 35738356244527) (lf 35738356244527)) (lf 1925315) (lf 3424585))) (node (node (node (lf 2617319431) (lf 107214463729710) (lf 2617319431) (lf 2617319431)) (node (lf 97318121824421) (lf 100063611715638) (lf 97318121824421) (lf 97318121824421)) (node (lf 15772278987) (lf 765703206855852070) (lf 15772278987) (lf 15772278987)) (lf 15906709681)) (node (node (lf 918828891447050372) (lf 1143993478645547024) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 61026184060971) (lf 116009215361044) (lf 61026184060971) (lf 61026184060971)) (node (lf 134704470204565) (lf 9002893903664964468772) (lf 134704470204565) (lf 134704470204565)) (lf 8523817057)) (node (node (lf 83418980840616371454885892) (lf 102262634922012) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 16443154581) (lf 9002749773083725561864) (lf 16443154581) (lf 16443154581)) (lf 1663131) (lf 3227943)) (node (node (lf 105014166282383) (lf 7527082324569524437036) (lf 105014166282383) (lf 105014166282383)) (node (lf 140200551866551) (lf 6124985643284297842702) (lf 140200551866551) (lf 140200551866551)) (lf 15638241477) (lf 3490133))) (node (node (node (lf 79791760533807327459983364) (lf 123158389325888) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15637815465) (lf 927843785873408058) (lf 15637815465) (lf 15637815465)) (node (lf 121509793800333) (lf 1071950180540858410) (lf 121509793800333) (lf 121509793800333)) (lf 8121131109)) (node (node (lf 927820697673220230) (lf 810731500105793560) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 26941189365777) (lf 10738098256) (lf 26941189365777) (lf 26941189365777)) (node (lf 974871) (lf 8560172046994641551398) (lf 974871) (lf 974871)) (lf 3350935)) (node (node (lf 10268893331) (lf 774706001621647390) (lf 10268893331) (lf 10268893331)) (node (lf 105015642742935) (lf 8560172030501967134728) (lf 105015642742935) (lf 105015642742935)) (lf 123160135106764) (lf 3162419)) (node (node (lf 319523) (lf 1144008871808794668) (lf 319523) (lf 319523)) (node (lf 97926681115943859833552900) (lf 8560054940210190172174) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16040911047) (lf 3539297)))) (node (node (node (node (lf 1204363) (lf 3408249) (lf 1204363) (lf 1204363)) (node (lf 8412490009117514285188) (lf 113257751363630) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15503843527) (lf 6493992585651732906004) (lf 15503843527) (lf 15503843527)) (lf 7449960491)) (node (node (lf 2885787659) (lf 711647907975233552) (lf 2885787659) (lf 2885787659)) (node (lf 26941055131661) (lf 116556286296128) (lf 26941055131661) (lf 26941055131661)) (node (lf 1071978770998050958) (lf 1071964474192019524) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 17114783927)) (node (node (lf 79724190736521) (lf 86865713807388) (lf 79724190736521) (lf 79724190736521)) (node (lf 92487031319405306755432466) (lf 6493884492663606050824) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 6510288921) (lf 8560090987698906873904) (lf 6510288921) (lf 6510288921)) (lf 3178773)) (node (node (lf 10805780617) (lf 86869472182302) (lf 10805780617) (lf 10805780617)) (node (lf 12550824107) (lf 855771899526365196) (lf 12550824107) (lf 12550824107)) (lf 942183) (lf 3440961))) (node (node (node (lf 10000343173) (lf 107212585238552) (lf 10000343173) (lf 10000343173)) (node (lf 1384489) (lf 927840487338524724) (lf 1384489) (lf 1384489)) (node (lf 128106595131529) (lf 9003074038853966594068) (lf 128106595131529) (lf 128106595131529)) (lf 1957999)) (node (node (lf 81000834017446539126980612) (lf 7527082309176361648144) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 15906218155) (lf 1008922872817385556) (lf 15906218155) (lf 15906218155)) (node (lf 1745107) (lf 8707628904894762926116) (lf 1745107) (lf 1745107)) (lf 2089087)) (node (node (lf 12013707411) (lf 4295344156) (lf 12013707411) (lf 12013707411)) (node (lf 1482931) (lf 792721504474628104) (lf 1482931) (lf 1482931)) (node (lf 614427) (lf 1099005860212703312) (lf 614427) (lf 614427)) (lf 3408159)) (node (node (lf 1279072873654468620) (lf 92367030321192) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 35738356211743) (lf 8707628891700623392780) (lf 35738356211743) (lf 35738356211743)) (lf 7315726437) (lf 3457357))) (node (node (node (lf 11208302727) (lf 102265520652346) (lf 11208302727) (lf 11208302727)) (node (lf 97318121824393) (lf 954863184614424630) (lf 97318121824393) (lf 97318121824393)) (node (lf 44535388921869) (lf 882796797167697958) (lf 44535388921869) (lf 44535388921869)) (lf 15973843120)) (node (node (lf 25840603766799) (lf 954842293893496848) (lf 25840603766799) (lf 25840603766799)) (node (lf 34637904994319) (lf 116009483894820) (lf 34637904994319) (lf 34637904994319)) (node (lf 9002984002601856041108) (lf 765703201487142950) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 991297)) (node (node (lf 810731505810817156) (lf 116553870213148) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11437260579116744491030) (lf 8707610875103090622472) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 6510321741) (lf 3162411)) (node (node (lf 8191210140627843104910) (lf 837764096744439852) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 139650796044446) (lf 801728704132038670) (lf 139650796044446) (lf 139650796044446)) (lf 15906676901) (lf 3424599))) (node (node (node (lf 92918464454791) (lf 139651063988288) (lf 92918464454791) (lf 92918464454791)) (node (lf 32438747504683) (lf 918844280247222336) (lf 32438747504683) (lf 32438747504683)) (node (lf 1062962225558880396) (lf 882802294725836848) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 7852433461)) (node (node (lf 1187857) (lf 837753101628162072) (lf 1187857) (lf 1187857)) (node (lf 35737416572945) (lf 950356289404665892) (lf 35737416572945) (lf 35737416572945)) (node (lf 1777863) (lf 8781695105466144456742) (lf 1777863) (lf 1777863)) (lf 3178761)) (node (node (lf 10671546515) (lf 86865713938462) (lf 10671546515) (lf 10671546515)) (node (lf 12282306713) (lf 1098953083654373384) (lf 12282306713) (lf 12282306713)) (lf 778271) (lf 3309875)) (node (node (lf 1368227) (lf 837769590141796398) (lf 1368227) (lf 1368227)) (node (lf 117111478853765) (lf 855761999895183374) (lf 117111478853765) (lf 117111478853765)) (lf 1908841) (lf 3309923))))) (node (node (node (node (node (lf 548871) (lf 3309929) (lf 548871) (lf 548871)) (node (lf 88255274414894044026257412) (lf 1144016568389681198) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7822338331541218279556) (lf 738678309751390228) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 13282196222757367775272)) (node (node (lf 110512261111941) (lf 116561319755860) (lf 110512261111941) (lf 110512261111941)) (node (lf 90068884532267570048622626) (lf 1144024264971190336) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 61028331806735) (lf 1098975076840013872) (lf 61028331806735) (lf 61028331806735)) (lf 134706416615604)) (node (node (lf 44531361898505) (lf 1008889885857677336) (lf 44531361898505) (lf 44531361898505)) (node (lf 11879653521) (lf 93464059052074) (lf 11879653521) (lf 11879653521)) (node (lf 2023623) (lf 8707655929791062081578) (lf 2023623) (lf 2023623)) (lf 3293453)) (node (node (lf 10330573011789929414664) (lf 6863008537417445982238) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12215189656) (lf 6567680478356856487948) (lf 12215189656) (lf 12215189656)) (lf 1843297) (lf 3359031))) (node (node (node (lf 1089541) (lf 3219847) (lf 1089541) (lf 1089541)) (node (lf 30239724199943) (lf 900818886352961588) (lf 30239724199943) (lf 30239724199943)) (node (lf 57729796874309) (lf 9002758786880050085908) (lf 57729796874309) (lf 57729796874309)) (lf 16040943787)) (node (node (lf 10403045515) (lf 79172890492944) (lf 10403045515) (lf 10403045515)) (node (lf 26941055082509) (lf 954873080219074632) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750412361) (lf 1071986464424575084) (lf 53331750412361) (lf 53331750412361)) (lf 1040507)) (node (node (lf 97317584773263) (lf 1008893184392282140) (lf 97317584773263) (lf 97317584773263)) (node (lf 6863008549520194945170) (lf 7010402333927667777544) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14564368585) (lf 1044931877553176624) (lf 14564368585) (lf 14564368585)) (lf 3424537)) (node (node (lf 3959660571) (lf 1008893186003435550) (lf 3959660571) (lf 3959660571)) (node (lf 12483723436) (lf 1071944681640542220) (lf 12483723436) (lf 12483723436)) (lf 1925349) (lf 3195205))) (node (node (node (lf 13221601413) (lf 139651063988252) (lf 13221601413) (lf 13221601413)) (node (lf 57727649128487) (lf 837769590544482358) (lf 57727649128487) (lf 57727649128487)) (node (lf 1044953874296258696) (lf 855774099891798052) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 16040943823)) (node (node (lf 112709673787531) (lf 837748703581650960) (lf 112709673787531) (lf 112709673787531)) (node (lf 15906218149) (lf 950356287525617672) (lf 15906218149) (lf 15906218149)) (node (lf 64327135043605) (lf 8560081973902582349860) (lf 64327135043605) (lf 64327135043605)) (lf 1148555360443547838)) (node (node (lf 15944596496389) (lf 98964099989532) (lf 15944596496389) (lf 15944596496389)) (node (lf 1482901) (lf 1071944681372106760) (lf 1482901) (lf 1482901)) (lf 1810635) (lf 3195173)) (node (node (lf 10551960965571011592206) (lf 9371954888128416448552) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 34638576148511) (lf 9002812825677532119052) (lf 34638576148511) (lf 34638576148511)) (lf 7315693637) (lf 3490127))) (node (node (node (lf 1122313) (lf 113262784528448) (lf 1122313) (lf 1122313)) (node (lf 11879653541) (lf 927843783054721082) (lf 11879653541) (lf 11879653541)) (node (lf 59928551661581) (lf 792727003643379754) (lf 59928551661581) (lf 59928551661581)) (lf 16577896691)) (node (node (lf 81605370723237347941498886) (lf 711652308303462424) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 61027123585067) (lf 96767761342512) (lf 61027123585067) (lf 61027123585067)) (node (lf 729111) (lf 8560081975002093977638) (lf 729111) (lf 729111)) (lf 3195139)) (node (node (lf 1237015) (lf 109959216431132) (lf 1237015) (lf 1237015)) (node (lf 12282388647) (lf 792708306576998408) (lf 12282388647) (lf 12282388647)) (lf 6241820701) (lf 3457325)) (node (node (lf 123705863954577) (lf 1008900880973955116) (lf 123705863954577) (lf 123705863954577)) (node (lf 1614019) (lf 1098966279539032078) (lf 1614019) (lf 1614019)) (lf 7449944167) (lf 3440987)))) (node (node (node (node (lf 1204357) (lf 3309933) (lf 1204357) (lf 1204357)) (node (lf 125905424130181) (lf 123151745286190) (lf 125905424130181) (lf 125905424130181)) (node (lf 1630279) (lf 801728704534691860) (lf 1630279) (lf 1630279)) (lf 15638241481)) (node (node (lf 110512261243017) (lf 123158389522528) (lf 110512261243017) (lf 110512261243017)) (node (lf 129205167038635) (lf 112158239719488) (lf 129205167038635) (lf 129205167038635)) (node (lf 100949364644900102929432590) (lf 1071954578587369522) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 134705476960436)) (node (node (lf 44533509398541) (lf 918817894920978456) (lf 44533509398541) (lf 44533509398541)) (node (lf 63225610018867) (lf 1044951123972915250) (lf 63225610018867) (lf 63225610018867)) (node (lf 1777753) (lf 8560145027595900534826) (lf 1777753) (lf 1777753)) (lf 3375377)) (node (node (lf 1261056275853246472) (lf 837756400163045406) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 11584834533905444192282) (lf 9002650696090946486284) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 1013431976714764448) (lf 3359035))) (node (node (node (lf 4630585349) (lf 3539325) (lf 4630585349) (lf 4630585349)) (node (lf 88859811120682653817520134) (lf 1008905279020466228) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99135754527527676485877828) (lf 9002803822876323872788) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 13429720636300764741676)) (node (node (lf 15944059559947) (lf 774698305040252944) (lf 15944059559947) (lf 15944059559947)) (node (lf 11068532859376786292748) (lf 954875279242330188) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 44535388905489) (lf 7010510435711887654948) (lf 44535388905489) (lf 44535388905489)) (lf 17114816747)) (node (node (lf 792713258540826760) (lf 92363272028188) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1482805) (lf 6051198663690790535176) (lf 1482805) (lf 1482805)) (node (lf 14564270233) (lf 9003083061446384140336) (lf 14564270233) (lf 14564270233)) (lf 3375389)) (node (node (lf 12550660251) (lf 92363272077352) (lf 12550660251) (lf 12550660251)) (node (lf 1474732) (lf 8707601870102859120652) (lf 1474732) (lf 1474732)) (lf 1990887) (lf 3342661))) (node (node (node (lf 7231862348606289805445) (lf 107213926957100) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 57727112224777) (lf 927841584031465526) (lf 57727112224777) (lf 57727112224777)) (node (lf 13893214411) (lf 1062939682751217700) (lf 13893214411) (lf 13893214411)) (lf 16040960233)) (node (node (lf 918813498284261508) (lf 954842291477413904) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 26941189349415) (lf 1044957718224109576) (lf 26941189349415) (lf 26941189349415)) (node (lf 102762974726246480931749908) (lf 8707664933691781955620) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 1040505)) (node (node (lf 46732801155093) (lf 954863182198259740) (lf 46732801155093) (lf 46732801155093)) (node (lf 16443154581) (lf 6567779555349635563528) (lf 16443154581) (lf 16443154581)) (lf 1826971) (lf 3326245)) (node (node (lf 86441664369572064459407374) (lf 94566053429292) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 34638307647519) (lf 9003056020057410568204) (lf 34638307647519) (lf 34638307647519)) (lf 6778560549) (lf 3391829))) (node (node (node (lf 40134926016521) (lf 116561319460928) (lf 40134926016521) (lf 40134926016521)) (node (lf 15637749925) (lf 1144016568389730362) (lf 15637749925) (lf 15637749925)) (node (lf 130305886871749) (lf 93469226434602) (lf 130305886871749) (lf 130305886871749)) (lf 9224480056519836713138)) (node (node (lf 113810124955783) (lf 774702706844860440) (lf 113810124955783) (lf 113810124955783)) (node (lf 91277957943850287122137102) (lf 122607493185586) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 974943) (lf 9002812839971183280166) (lf 974943) (lf 974943)) (lf 3293443)) (node (node (lf 3691192343) (lf 116556286296092) (lf 3691192343) (lf 3691192343)) (node (lf 12282290327) (lf 855758701360300040) (lf 12282290327) (lf 12282290327)) (lf 15101305045) (lf 3178801)) (node (node (lf 123156108132496) (lf 918828890037256236) (lf 123156108132496) (lf 123156108132496)) (node (lf 46734412161093) (lf 8560036925811680657422) (lf 46734412161093) (lf 46734412161093)) (lf 16577798375) (lf 3375457)))) (node (node (node (node (lf 1204359) (lf 3482023) (lf 1204359) (lf 1204359)) (node (lf 125906229436549) (lf 109959216431150) (lf 125906229436549) (lf 125906229436549)) (node (lf 13893181639) (lf 1071944682177413140) (lf 13893181639) (lf 13893181639)) (lf 1925227)) (node (node (lf 7379454317793297612932) (lf 684626310076760080) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1053944578863022218) (lf 113257751363648) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 131405532684431) (lf 1062953976402378814) (lf 131405532684431) (lf 131405532684431)) (lf 17114783987)) (node (node (lf 10035389090457605750796) (lf 1008889887468552216) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 92484965266054652776169490) (lf 1099005867393450088) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 5973385241) (lf 9003056036550084984874) (lf 5973385241) (lf 5973385241)) (lf 3490065)) (node (node (lf 10268876937) (lf 927828389891932190) (lf 10268876937) (lf 10268876937)) (node (lf 12819325107) (lf 747685508469276684) (lf 12819325107) (lf 12819325107)) (lf 843877) (lf 3350935))) (node (node (node (lf 4630683653) (lf 89620398735384) (lf 4630683653) (lf 4630683653)) (node (lf 1035920284480454790) (lf 7822320306140008218676) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 128106595147973) (lf 882786896194338836) (lf 128106595147973) (lf 128106595147973)) (lf 15906676909)) (node (node (lf 42333143965709) (lf 79169132544016) (lf 42333143965709) (lf 42333143965709)) (node (lf 95119232770189) (lf 954876378753957966) (lf 95119232770189) (lf 95119232770189)) (node (lf 696403) (lf 9002758795676143108132) (lf 696403) (lf 696403)) (lf 1007733)) (node (node (lf 3422724115) (lf 94566053412892) (lf 3422724115) (lf 3422724115)) (node (lf 64324987297813) (lf 738678308946083848) (lf 64324987297813) (lf 64324987297813)) (node (lf 778267) (lf 9003056040948131495986) (lf 778267) (lf 778267)) (lf 3490077)) (node (node (lf 1279038238836817932) (lf 810740299956912168) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 35738356244511) (lf 6494019602851450667020) (lf 35738356244511) (lf 35738356244511)) (lf 1990851) (lf 3457353))) (node (node (node (lf 2617368583) (lf 13086752814) (lf 2617368583) (lf 2617368583)) (node (lf 11342766245) (lf 1144014369366474806) (lf 11342766245) (lf 11342766245)) (node (lf 8634004080183119200394) (lf 792724804620124198) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 15973843176)) (node (node (lf 918828891648401540) (lf 7527172381168909221904) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 34637904994343) (lf 122606285127700) (lf 34637904994343) (lf 34637904994343)) (node (lf 9003002018649834406084) (lf 1044925280483409956) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 8523817025)) (node (node (lf 117108257235091) (lf 109955995140124) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702322458773) (lf 6494001586253917896712) (lf 134702322458773) (lf 134702322458773)) (lf 2056347) (lf 3309863)) (node (node (lf 105014031999119) (lf 819749694476828716) (lf 105014031999119) (lf 105014031999119)) (node (lf 140200551866527) (lf 738678309348737038) (lf 140200551866527) (lf 140200551866527)) (lf 15638241445) (lf 3539285))) (node (node (node (lf 79791760605864921497911300) (lf 10939727936) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 15637749897) (lf 954865383637680186) (lf 15637749897) (lf 15637749897)) (node (lf 130306960629901) (lf 1098971778305130538) (lf 130306960629901) (lf 130306960629901)) (lf 8121131093)) (node (node (lf 927828394321764490) (lf 819738699360550936) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 35737416622121) (lf 130856850292846) (lf 35737416622121) (lf 35737416622121)) (node (lf 103367511432038938879508502) (lf 8781532975879558823974) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3514795)) (node (node (lf 10671562903) (lf 774706005379743774) (lf 10671562903) (lf 10671562903)) (node (lf 9076653868811560468630) (lf 1044909887320621064) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 794719) (lf 3195187)) (node (node (lf 352291) (lf 837768490630152238) (lf 352291) (lf 352291)) (node (lf 117111747322053) (lf 7010555459613533536270) (lf 117111747322053) (lf 117111747322053)) (lf 16040911015) (lf 3162467)))) (node (node (node (node (lf 1335435) (lf 3424633) (lf 1335435) (lf 1335435)) (node (lf 8412526037914533249156) (lf 1144027563506122798) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13893165191) (lf 7010501419716539875348) (lf 13893165191) (lf 13893165191)) (lf 16040960235)) (node (node (lf 2885804043) (lf 79167924437008) (lf 2885804043) (lf 2885804043)) (node (lf 59926672416811) (lf 1144030862041055296) (lf 59926672416811) (lf 59926672416811)) (node (lf 1071978770998018190) (lf 1098986071956291652) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 1144050111280365750)) (node (node (lf 88520417992845) (lf 900806791724777500) (lf 88520417992845) (lf 88520417992845)) (node (lf 92487031319406406267060242) (lf 630578719991365640) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 8120901705) (lf 9002812845468741419056) (lf 8120901705) (lf 8120901705)) (lf 3277077)) (node (node (lf 14563942553) (lf 1144001175226941470) (lf 14563942553) (lf 14563942553)) (node (lf 105015911211163) (lf 882793497290637324) (lf 105015911211163) (lf 105015911211163)) (lf 942187) (lf 3473729))) (node (node (node (lf 11074084997) (lf 10939269148) (lf 11074084997) (lf 11074084997)) (node (lf 26940786663461) (lf 954862085102796852) (lf 26940786663461) (lf 26940786663461)) (node (lf 128107668906121) (lf 747687708834709540) (lf 128107668906121) (lf 128107668906121)) (lf 61029808201775)) (node (node (lf 81000834017453136398098442) (lf 810727105817378832) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11879686309) (lf 1144030862041350228) (lf 11879686309) (lf 11879686309)) (node (lf 1728707) (lf 9002776810074652622884) (lf 1728707) (lf 1728707)) (lf 8523800639)) (node (node (lf 7748434236364146507923) (lf 113254932529180) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12148170917) (lf 801728703729385480) (lf 12148170917) (lf 12148170917)) (node (lf 1007643) (lf 9003083092232709718120) (lf 1007643) (lf 1007643)) (lf 3440927)) (node (node (lf 10478164980977407000588) (lf 1144006672785080360) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 35738356146207) (lf 792710505600253964) (lf 35738356146207) (lf 35738356146207)) (lf 7852597349) (lf 3359055))) (node (node (node (lf 11208351879) (lf 107214866481210) (lf 11208351879) (lf 11208351879)) (node (lf 128104984289447) (lf 1008906380142968886) (lf 128104984289447) (lf 128104984289447)) (node (lf 59928551710789) (lf 91270203179046) (lf 59928551710789) (lf 59928551710789)) (lf 15973810352)) (node (node (lf 43432789811215) (lf 1008885489422041104) (lf 43432789811215) (lf 43432789811215)) (node (lf 34637770743847) (lf 90170691674148) (lf 34637770743847) (lf 34637770743847)) (node (lf 9003002017000365523092) (lf 9002776811174164250662) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 794689)) (node (node (lf 954846693886673028) (lf 123151745286172) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11437512784544503578662) (lf 9002758780282980319240) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 794717) (lf 3195179)) (node (node (lf 8191210140627843072142) (lf 900814488306450476) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 139650796011678) (lf 855771899660582926) (lf 139650796011678) (lf 139650796011678)) (lf 16443547845) (lf 3473751))) (node (node (node (lf 92919001325703) (lf 109964249989192) (lf 92919001325703) (lf 92919001325703)) (node (lf 25841543503883) (lf 927851479636181056) (lf 25841543503883) (lf 25841543503883)) (node (lf 1062970472097464460) (lf 96767761317936) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 112434528969722038816768052)) (node (node (lf 9346855575561) (lf 900803493190172696) (lf 9346855575561) (lf 9346855575561)) (node (lf 11215841098488869093392) (lf 1004399484933111844) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 2023641) (lf 9003056034351061729318) (lf 2023641) (lf 2023641)) (lf 3227913)) (node (node (lf 10671546503) (lf 86869472034846) (lf 10671546503) (lf 10671546503)) (node (lf 12148088985) (lf 9003056017858387312648) (lf 12148088985) (lf 12148088985)) (lf 1843423) (lf 3326259)) (node (node (lf 1400995) (lf 100059853537326) (lf 1400995) (lf 1400995)) (node (lf 125908377247941) (lf 8560145012202737745934) (lf 125908377247941) (lf 125908377247941)) (lf 66527500509225) (lf 3342691))))))
set_option maxRecDepth 524288 in
private def p20441 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d9615a86f0841b0cbc10b8b6703f608343b28299043608642ee804516f21fe61558b1e8ecb0cbc10681fb0eca1774163821a8ecb08341078b7d0de20ad45b1830f16f21714197870716e61d543afc2c5163d1d5604e84671aee0a2a383c1fb009a178c10f46f1841e2df45bc832f042e2d9c0fd8d85043608645b985a5001601140248b1f08fa2ccc2338335139a2dac1b3823a861f2de419781fb0c2e186c5b182b504320034149420f96f20cbc0fd85e10436087c0138045009a012458f8b7316660c3c30d820e861f2de42e3846707c618bc406880f0dd61bc43d4870707ea0544060809d041f0ad45b1420d841e0834164c2b904de085c330420d841e35ec1378b7704ae2d642f58d43041a2dac11e8b631b260b24187875f0dd21d4c11680070eaa2de42de87648eab0b1c107cd7b04de2ddc12b8b590bd6350c1068b6b047a0cbc10b8b6703f61d54006800f004e0114026820f00922c7c5b98b3307c6170419a8b7d10a22d8c6d08d9f1afe0c3c3b0845908ce1bac5bc87f90b46185c31d4851826e2dcc2e083e30bd6214431082950c760e6422c8b6f06b608ac3a887530dca1ba43d2877707ea0c7c331c4c50cc61a2a428cb73163e2de423e846710a11d566bd826f16ee095c5ac85eb1a8608345b5823d065e085c5b381fb0442169c2dd85dd0bc617845bc8b7316fa0f8c332876516c622c40528295019a0e6407e8b6f05fe0d6c3b9822b0dd61d52458c1fb0442178c5b985dd16f2085c5b38b1f08fa119c6c088b08ecb0a1c30d87650fff168c37a87fe9af70cbc10b8b6703f60a646bd8da316c535ee6bd826f042e197a6bdc32f1b520a640fd8d7a9b530a6410b8b6703f600340528221163e17741558b789a87085c6a1825716a5369e317845908ce188c5b94d43842e2d9c0fd825704de2d6416d82d916f62ca431385f581520a4c15c8660865b0fa403084970bea1082106c32f03f6083459980491b4e08842d48d43027a0cbc19642878c360a1a6d3c20d16660cbc15a8d9306b236965a1819507090b2614c821705922d9a1b9cb6316ce2d4c168837316dd364e5b18299047a085c6d28b66865b0df40ae420d841a2d8c15a832f03f6364c2d385a9073a0cb400e82949b270cbc0fd8221001a003c1ce832d0b660a526bcc045163e003410b8b6703f60aac5bc839d1b250836197821716ce07ec1068d791b470a7414f8b1f16f201142ee82209af30cbc6d18359041a09bc5bb827b042e095c5a98b59047a2d9c0fd8da70b5217742f1820f1af20cac5bc8b7308b2007430d8467050e2c7c3ae80d10dca03f43b782fe9b4f0cbc6d38b7d0b7e17ac0fd8221001e009c022804d06562c7c5b985b307c635fc22c84670c762de26d3c1fb0bc219ac110800f0655083613d823d065e085c14c820d04ae09bc5ac8b5316ee17ac1638b790c3616f4143875d0dca2004301867916fa19ac3434da384f608f410b8b671b460a646d2c25704de2d645a98b770bd608ac3a986e90ebe0b266cf8287163e186c1648b789b470cbc6d0c27b047a085c5b381fb04ae09bc5ac8b5316ee17ac11587530dd21d7c6cf8b1f008a08842ee8b790c360a7c1434d9f813a0a741424217857e085a6cec7531b37209c3af4d99826e0c5a6cbc3e7009a178c2044d9587ce01342f1840a9b27188414a47218de21c82240c8250eb911f6240854708f93646229847e9b1f203c6c6c7ed0e0d362640d87a8842f099c0fd8d8516e6362410b8d8b868a086a10bc0491666011458f8027001a0f8c0fd85a70b7617742f0821716f22df423384c707ea1e94372875d05262d8c0fb861b013a0a9414583ad87160eb26c4c2671b0f07ec1a282189b0b07ec02685e30439360e406874990361d225a8c5c9006a081a428c9d510a20cc45a88d8304362d9c12b89cc9b07360c5998267043608642d385e1001a2df414a8335073a2daa6c1c04904ce08626c0c0a910a208842d382929aff027438186e50ea21d74115828506b20c341c5832716d51c0e38187a5018205441fa49cd96b2214417889cd16a635f616c82db16522dec0548d7b8c4e0a4a6bcc5bb0bba2de430d82871aef18bc3ae8825101522c658f82f1165204bc08088b096e315bc292858e96cb07dc02b82e104592d863878b2b90621cea07cc4f70e7e20843ee40f781ee005407c4b2780aa17ac1164b23964e2c8c59582e516c92c8e17582e716452c9e5b08b2705d22dc25aac57f0d8a154c24c47b7902e1eda5a9cb5916ce0b3c5b14b35848e08fc5a94b2f965e2cd41988b54965f0cd41998b2e9acb15fc6b24d638b02358a21bc43b086e14326bac6b50d6616e2312c1ad0049106620c841b047511262f5822e888b112427e84448c470f9c26a85df0819182631286230ab1181e41687ce8b2f18242cb86069ae7159c2658d71837235be3e888210e6535b6398882d0fe135ae226846a9ad331241338c7c8f8f2e541338b9a8def1bdc3e34d678a5615fc6b085470b193596227849a9ac7105c24f4d61882e15fc24d4d5f8d621b226aec57f0ae216326adc44f08f1356631382969aaf1cec41887228c87069c1c945e78bce18743214d5582fa06ac0f04d538afa06946a54d51835e076a6a7c3b3061a0d826a6c30d0671352e1de8d469a93068c04483829a8f05c40e44d458aee15e455c4d43827a0caa6a0c1f30405) (ReplayFast.packedGroup 6 0x12dc37347f98c8a1f4632485b88f6720c43f747ad8e7607223d5c18103b506b60d680e903b11bb628b84b70dd91ea61e981811aa1166e1ea859a8ef706a4354857d02e20c341e383930f2220b439e81c88eef105c2234775905a20aa3a8c57d076e06a40e447478f9e20b43d9473190421f42395c349075d1bb626681890dd31f3c41687248dcf1334372c7d110421ccc0dd45ed8bda1b12371c82d0e6118ee39d88310f31188e0d28d530c4306ec30bc73b10621cba2fdc1771aa117e62bf8b70840700e410145f58ae60fdc26c459f8bf617e4286459b8d6211de34e86c6841707f42fd820a867f07f41c183710a1a17ec19f447380860352238c7f30e5511263838744886f175421b8614850f07cc1c682a3050d0fd609080cc87430d241d3439f85320eaa1b9c3730e8d035e2ec863a814b029414840d381a6003406b436b8bbe1a1a12fc5f304be0eb21abc4fd09fe2d521a0c56f09b50cfe0328236864f0f8c23383f486330a641d742d984020d04335832a85931fb43d642b988e211dc2ac42b785860eba14ac41b0049030604e80c0845b0f8c26383f2842f149c286420f86ce0e0a106c6330b71082e03282388367012c3114005841e095c00241b190362012003c1b303620092002c20b000a085c5a980068417083c1378217058e19820aac6e30011001e0aa820d068a272a002c2b5000e189c1a28005071605540fd8295001a02944584007868a001a0ebc6e70011001e107826f042e00141c581fb000e196c2ee86210442003414a40078572082a002c20f04de085c32f800516d60cfc107825716b208b400382b703ad08b6313820f04de085c0fd85f48417085c107826f0cb5075e58f820d042e2d9c594812f02020b6445a400782aa083410b8b6703f635f44e54005800e082c107825716b200141ad8b6f056a075a105c20f04ae2d640fa820d069a0d2c5be8b330cca04dc18e41d782aa08341cc89d0800b001c107826f16ee095c5ac85eb03ea055411e820d03f60c646cc83170b36167c3328b33000a2df40248357045e1784110875105720adc3728b79163e202c6d34007841e09bc5bb825716b217ac0fa823d042e2d9c3bb86e90ea6001c5b782d706b608aa003c20f047a095c5ac826f16ee17ac3bb86e90ea607d410b8b6703f62b2c566800706b20df41b5836d0456112419382d905b601441d0839f07a62ca45bd80a90c4e03c407d8293092a125c15b85590a1a04d42c581ec800f083c12b8b59042e2d9c0fd800705b20b6c5948b7b0152189c164829280af060c1c24007841e08f412b8b5904de2ddc2f587770dd21d4c3ba86e50ede0c2c0fa8155041a085c5b381fb159608b40288057165202a40038b7d069a27dc42a89cb073e082c0128da505fe04fc07e81d701e1001e107825716b21ddc374875303ea08f41378b770bd608b402b8b290152001c3bd86ed0ff607ec2df86650b46185c15a829282ab085c5b381fb053205542d385dd16f20aac14f8b1f16c602941494155853207ec0aa802708e5055614c821716ce07ec0aa8b7905561ea20aac29903f605543d4cb1f008a11ca3b2c1fb08e51d7e1f185cb098e0fd20aac2990eba2ccc0aa8b7d06a60eba3aec1fb00920d4411041558532085c5b3829d16c607ec310815508e70d14110446f88e611bc2ac4155842e2d9c14e8b63053208340fd800d009a35e414a8b7316d60e2c1f185cb098e07e43328137063a1dd4372871d0f4a055405d83f4841f07ec10782991b16083c10b8b670bba2de41558b1f0e5b0d143784707904a1dd237cc6f90e591bae2a9847e881b0f9c206430f80ca143210ac7ab10262062107c345061e2df4106870716e6172c37585dd16f21bc458f847d08ce275415a8b63041e0852378c1fb008a0b1410c42158c3607dc04e846704291bae1878b7d0e0e2dcc2e583e303f6086c10f82b5058a0b1c013804916c6083c58f8b79166607dc04e861b08ce131c14483f50eba20943d2430f83f617841878353056a086a1d6c05f046d0dce4138770864f085c5b381fb05b60b645bd8b2901523562187c5e103f60c3c1a6821a861f2d8c1638b790c36083c0fb8353058a1c1c58f8b73013a119c2e382159aee0a22107cb63042e2d9c5a982d3041e017c594420f96c6085c5b381fb16a60b5411b85f716f508361d686f1053208345be82c7041d083619783ad03f6085410f80491666011458f8027001e1bc414c870716e60f8c428820d0716085c2e5833516d60c9c15a82c706e62d8c5bc830f013a119c14484810e050856378875f0de20a641d685dd0eca2d8c10b8b790bc22df418782150b761694197870716e60f8c42881fb00660274233862f1016203437286eb0eba1ea414483f516a6131426382371666005c0b146f1875a0cbc10b8b6703f6086c10c85dd008a2de43fc86f0875b0cbc4088851075a0832408c23d10a208341c5832f042e07ec14c82b516c6350c5b5825704de2d645a98b770bd60b141638b1f16f2027430d85bd10220a241ac875d06521b94335880116fa19e43014d43856a2d8c14c8851041a0c3416282c7163e2de404e861b10232d8c11e821704ae09bc5ac8b5316ee17ac1158d9d05111bd637a8810939b20943a8485183ea2d6412b81f716c60cbc0fd88510eca177415c821a90a307e45b581f716c607ec14c8d790431)) (q (ReplayFast.packedGroup 6 0x1d562e38754901336e46dd47fd8afa20623fdc5670ff51fde25b8d728f5b14743d647f38ada2d4a159c5771651080e2e78202814b0acc05243278b8e0c9a122c24516691fb60fc8d988fd7092459347e983e62d423f3c1e51239072e2be81ca863f07e418f431b83f20c6a18ec1f906390c5e0fc8316845707d4115428983ee0a22142c1f705090a2e0fb828a851b07dc14643f187c60fc21f9c3e307e5081e0f98206891715e424544cd896e1332264c4b70991133e25b84ce839f15f40e741c78afa071a0e6c57d039912462bc8490891f15e424744898af21222246c579091908160f9820480b31fcc02c47178fe61c5a39bc7f30e6d1bfe40d86fe83af209c0eb47a7904e1e9a3dec8170f791d9e40b87668e2b205c38a475b902e1d6a37dc8210df51f96410881e8f6320b43d847bb905a1eea3c1c82d0f051f6e41887da827320c409c478f90621e3a3b4c8310ed11e5e3cb88148fc71e5c40447af8f2e1eba20ac7ed08291c2e3f6870a8e031fb4380471f90261c7a2d1c8250b45055641281548b471fdc2d147e18ffa168a2a0c7eb0a811f7e3f485408fbb1f9c2a047db8fc615023d8c7e50a8113de3ef84f68e371f8427b46fb8fba13da379c7db09ed10563d8841482731c6c09c40598df60162004c6f30011379e2f5822f83ea08ba6f2c171039315f40e44dc18a3a16262bb858889af149c2b984d69a9715f46a545ed8b0617b26afc52f1b811d7e01b875e875b07f41d6441983fa10626acc5831abd08860ff8d5883f707ec110421f83f6087a202c3e70809102e1f3840a8cdf1304337413f898604fa10dc1fb043508760fd821c843307ec10c423983fa08e211dc1fd04750a460ff82908b2715fc2c9458f8afe163a11bc1fd046d08d60fe8234846707f411944df897a137a26cc4bd09b1137625e84dc88af0fac22b440787ce101a204c3e70811126e2c0849a88430fa4210429783fe0a5a149c1ff052512762c0849c8933160424c449f8b02127a366c5830d991b162c186c48d93160c364432b84020caa194c2010651077e2c281de83b316140ec41db8b0a076a0eec58503b91b1e2c186c68d97160c3654de38a56213a6bbc3d31aed275634b89d484bf07f412f4de18a5635726aac5851aa9377e0ba81a283c316140f04ddd8c56195a6edc1c70a7a122a6ecc44f08fd150e1ec85429baf05bc1b145ed8d3617b26eac56f16e5373e0d689749b9b1e4439e41ad8b0a06b2566c4390a1926ae0b786ec8e771cec4188d50909f15fc56648058ada21523e7c67d0dcd16562bf85948b3726ac4f4884f11da166c3e789e50a4a373a3e7c7cf13be14ac6e747cf80e217fc3e7459b9ba2213c4768dcd0b0627a46ea859b13b6069c4028b730ade20744f248059b9a160c6e889ab13d2213c47689df00e217fc3e7880513c91f3e291814b16fa1e243e784f5105a1c940c54dd5909e0e1a3c4c5230cee2df43c486a2979b03a4075802496fb148c2b68b7c909f27a4427852d1b9d213e4f48dd1135637342c6856f0ae227842a385830b2a07940f48975115e034c05b884f1596278c25280df01ee2e2a427c9e113ca213c4ef85ff07de12bc5e68bcb0baa1012373c56d0dcd374e0bb8b589ba327a46e7c6db13cd37364f486cf13d5372e42881849b9307943d445fb8afe07942fd4dc78afa05ac0e44dc58ace052c42a4b3383f62cca3dac8210f69132e25b814b10aa35bc26547a39b660f8239cc7a30e71370e2b3814b030a20ac42a4dc182ee078c04581a28ef3206c3bc4dbf8e661c9c0c24dbd8afe079c2c94dbb8b06193436286c90d3a0f6a23bc58507b211da6dcc5850c9a03b43628507093d36de25b84ca9b6b02dc0de458d8afe16326d9c6e30f3510ce20884329b63063c38746e782a21b9a6d7c151037536b639f878b06c536ae3be86ef80121fb43774da9815a04ba6d3c06b031936962c1859a9a8f15f41e78d469597105c5654da38a12068a3eac6e30e211efe3f987d48e331e8c38c418f90621efa0c2c18f09ce06122c8c57f03ca16426d0c7270f39367e27384e506c5364e25b851502a219ec2b384cc89af12f426b4d8b816e129408b45f5897a17d26c0c2f707760f826bfc3f908f926b628b89ac9afb08941b14d7b829606ea26dc4bd09b535e62b6814916a620ac0c44b7d896e052c5be4d778b0a06040d781e09aaf113c2ac4d518e5e06f26a1c567029605ac3764b7d8cee13323d4c5850f5120762b685230cee1fea3d5c3470711150e2a585430f551e26303881c80f7020c03d802486c30d841c9c3930f121e46416879096f712dc1f784c88f0f20c43c345918a5a16423ecc8310fb213da5bcc6970d3616e25b9c57f0a5616323e2c8170f892dc60a586770dd92dae036818c935b052c0c449ab935a1b744d54b67861a190a5acc58507ae354226dc15b09b52d56260855896a705240dd4b338bae086a594c519096616221a0c4bd06811d0e3d18742959b15c42c7478b90421e2a393c8210e4d2b2e32684988f5b15dc0d485890fde20c40b583c90f591ece3d9873a93ef1abc35685b893ab1304356866e93a312f42b984da939712f426d44d787ee135a45acc8518ce0b8c62b48b1897a135a42ac1a7037521460dd882b8dc61c9240cc1a502d618840e448119aae0622405c73b10621e641f048058ade16323fdc14b0dcf) (q (ReplayFast.packedGroup 6 0x16144c8897b078226321dcc5830b0a0f344c083cb077225f24c0c583079a16144c083b5133d0f361e683b70792284a72cc0a9044138462888e108eb3181427ac7e30eb10d7e2fb83ac86bb0d7c27a835c9caf00b46a04e559b0618ba3b8c09d0ee1394e0188d408ee3187416a82ff0ee20a22728c09d059e0a22727c52d03d2213a1bac50b0d8a1b1c2fb837504751076325841d093138062b9844f0c6a0ffc23c4041887a1754020840a8873142421c81a2969b29ac551899b16b20f5c7004b4b80be3902351c6930bfe1a8a041c529010605640d149d793ae093412382511695275e4eb824f04862d5a4ebc9d7169907460cb8160814f074405380f09c9b1c643fa41658a220592725c5e1043535b66b681bc91db1b8c4764cab854630524ebc249195514d61348218802300440098b78837f15ac05d81be838317dc4eb41b7836e14d40e04e49888209dc22147778c261dda29cc5390df5391e40386049c8b012426f4e438092013426c4e4184761a6c2fb86cc9c7f1d043e2873f0afa037c20886fb179b14e424546258bb21a1a2fac59f0475045605b84af0229077e29385f483bb010c02384d882fb05f45e6817d03be07740bf8624810b2de4365407d810a01f40124e3d814603d271dc64d089e197c24c860d0c22141c7044e398c9a197a71bc7e30e9d36660d781dc83b702346cc417d835605f40ed459b8b360fc26d4c1ab1b51002605980089c6b181403b8701100d38ce226848c9023053c40849338a5624ca6cdc16f1b351e160a58517034a1e1248dc16f02d6246a718c5710b251e2634987889c5f06946e34e2d8a4601b440f445788ae1562408c5650dd91e160b888111bc90ce62668785067138ae3a48704922717840fd451b8a36244a714c16b1022371a025c04b0819244e28a85231225389e2f885ef0a19389648a851d1579388e0b781889c430fbc6db4d9b82d6262a4f3c3ef13cd1efe14785b88f0b1efc3c247719b361dc26e7c1a70ada06f23d9cb831642042c5ed47af8c9a0dca3cac16b0f5e373a39bc7370f2905963d98e1082c3059400781608f5f209439f4009816e02bc1f887af0011189e31382929c3f151c2c64e1d8c26198270dc727030d38661f585589c2f038c0e34e1580de0462709c3ed08f538462ad85889c1f193424c4e0d8a160782705c3cf01ba0732704c9f70d89381e1e481ca9c0b01140fd461f8bb2187c2dc4dd181be071a6e7c1a91b9d166e3d7874e807b00f46e8852d0b2a37445a8859a9c071a4c3514e018a161b1a6ffc52d1ab937f606c81d89bf706940e44421884214324f4c0df069d279e2b18d6b13ce13224f2c6a90fb522be3978b2b031e22bc0e349d39656072a4bac5af0d0d24ce30984468b3700f46e889330b3627940f28975034a0dfc4f489d31bf314543e74df7814603326fac6b10d9937ce20b849880ff01fc0bc81a29be306940dd4d73889a1f6a4efc4110911276e20585db08fd275e02f823a8cdf1ecc2c44325864a19ba476c7f10b1122be279848a81ab0f1c0d48de4807b374401e80d50bf2279206ac93311da0354457803d029637c44ef806d13d22df46b987d702de05ac39c89d712ea20144ed4df19ba200f46f7c52b0b2937b61ec81da9b9f0f346e349db8f52276a068c0a301a12d4e5a984cc979715940a7867d09992e463de873493d70f5c4f0c6b10d8d26ae3e28740905b053c376481781b2045201ecdcf01aa22bc476893303d620b44f080d3016e2d444f2814b007a27a4367881713d500f64f289e101aa22bc47689df00da12bc1f78b1f17222f2c01e8406902f15b42958b73102e15244f28477029619dc4d589d6905b24cc06a88af11da15c44f486cf0b1a2dcc4f5852513be2794036814b16fa35cc3eb816f0e72275c402882c8de712dc2238445081e0fb43798607099137ae0d781e09bd300740ae4435886a1d1e3a384c89bb7063c24748138e7e1f0c4094dcf81aa07c26b8cb790d891256304849508ad2cd620b849a93c7114c23d481f82de06321a7c411091503566f489e1069e207c59a88ed1ba217e44f283071ae2277c25089e313d224cc5be87cd1656376c099813100ce02146b980d502ce05ac6e74d71860e023430981350266111402380a301a92cd640f83071ba2079c4ba8933034a23b40b58d710ade279459a89e89bd337442b885931ba215c40f38975126635c66e889e9103e0c1c0d288ed02d6163429289e5166b2df46b98d710f9a019c5958b35038d35c62b6814b1ae22df26edc0d901da25d461bc16b034a071a4f3c7bd0fa510262ef84088d1f0fbc61b4373889e12621a7c37313ce37442fc8c1313d2279433b8ca5069e1a2634785a90d110dce4f38dd10bf22794476814b12650c066a08373060136ee226848a9b7314f42454da982fa04fa418c74708611f862b5814b10611bbe37787e09b33184c2224d738a46052c5be8b538dd2061a4f3c93311da27a44f389e51ba22d462b785250b192cd606c8da893cf15b40a58b7d0cee181c37687f102d62ca44ba81e713cd1c760aa871c891311342444b298ac23702593c8b100961022418c3ef1b6e1f5c37c89ac905b36944ed482782de26b2412c727135920862ea8404903f166c499481b882e110240cc03d0082136240bc56f0b1920560c787b8856f0d2415b470387c61c0a409c5791bb5) (ReplayFast.packedGroup 6 0x1bf43d2842b0b82015403c814f07e502c60248c0d026e07e40268c7d008a2e6c01f8b3d004e003415a821b047a09bc12b8c8118ae10ac2e080550162379c1ad8c7b07320a42058c3e30ea61d5c3d381d70e020fc405880769bcf08f41378de719013b1e0268c7d07c600fc59e8049181a009c0fc813702aa095c02a8c568e07171c23387029d8b00a42de84671d8710ac1f84ebd84ae08ca70ac14b0ff90bf617e8e149ca31b7c75e46a383ce394234cc51f0d45156e288855a864b1a641924e218a2638820bcc52f02f11c0e01987029c7f12a471f44358a2610d23f0c5170fc12d4e28b8b528eab07dc3aa445188a218a250ec0df01ba2872760c3bd077e28021ffc6350cc107ee48983ff03f53afe5c5810b17f13af63688aa49b73006c01083e901e2126a279c18f1656037c0e681cb09e636e2305c60f0c15291e1e48a468c17182c2dc4e19897e38626adc64d1ab53aee31c847e9d7323242558a7e9c0312cc25388cc8ab7156c2644d5b889e12726abc4bd0b02113c20e8e0089b316046ab4401880213625aac581089e10746ad86350c622d52703c1a91c0d3a5e2c0841d16a938067008e9696ab16e46ba8b549c0f03747034eb7889e080a75ac3cf034a37923fcc9d50ff13ace0a584cc9ce739cc36349fd877a27f2758c5e30815013e2978159009d3abe10081fd06ed3ab61bc81c08ea32cac3a8492f8c2624ba755c141100910c620884a108610c8e36283230ff135f60b883cf1af936b60b883cf1a8e08946d64ea59d4a0632754c3db0d8d3a163098e849d4f02b4752c06702693a8e0448307026937366e6839493b7276c23d4e838ad602ec0de4b6196c2072a6c7c0bd1b1e18ba721c2fb023127f61df89fc89bf1a0c1ffc3ff09bd206605a81bc87fb0efc1de893883bb0fbc74189de809f0ff440c81dd1c86013a1abc3570c9a151c2a484990a0e1b124efc4a113bd2e462268b9108d5274e4e987989d4305ac408436b89b20dac4e54e9f87da3a3a457c0df089a22bc0de4d79834a05ac2918d78865b0cb428646f78dee1e8233dc5150cf61b9e0d286e69b77128c6dd4df58c9a37d2741ce831d353a761f78e9a9d2b113474a4e9b8a2a158c2644a1b8c9a286a6fac69d07aa37d2202c5db08093a662528d6a9d2f35d42ac49ab81be11342b4857d03520edc35481cb13561cf427687b09d2b129424549e9895e11344f44e938a0a1b121a0c52506813a46295841708850a561f482949d1f05041c84b6196c2045a1abc64d06ae16324d5c57d13552cd65438b3515313a3634e86c49357113406f84a51356071c2748e8b8f621cf2353c6a70d5229ba744c44d1ced3a1e16483f29d0b02342234e838f8a1f4a3efc7c50fbd1226226818f0fb613a424449758c9a12723eec07103191a7e2d28974819316c42db869f0191177e37d87dc8b67028c078441b846608d4031859e881314941a084090721085e20d82168b4f169c2d98684881b177c023840c9d0305ac6e84e7f8d3a1b2a27dc4fb0ab127962be89e49c8f2cac6f64d718c9a35c2220c5df088138e62f18e0487cb0f947234d71840638e42a984550c1e35c2567c3c9159d205e033881688db18b405c846c9cfb03740e5427d84fa0e5273dc00b001a03c24d5c44d01be071c4d5848a9cf3183430889f69bbf19e433b8a2c81930fa425f850c818b031406480248b5b14a40ab8dde82eb169c2d68614827f05d409f4da389fa368a73bc4b70ac61ec23a3c747085d27960d489e482f305e404081a29ceb1a7434b832a9ca3163c27e8501093615540ec4e218ac63882408c67d102136d62b58db49c4b148c6d34e038a46380a705c29d1ca110e627e84389be3146c7124ded82e2382a40fc523103d10562b08df0827312ec09c43e587ca10521bac06306e914d601f8534979706046f64acb8a2e2f2a101c583159507ce0f98202814b07fc052432780660c9a1c8c52507210c8e19189d496e315b45b84e738d361a5c4fb87f90d91085e25e8216892b15640558494998f06bc0ec4cb38dbe1b6c43c48b18a4a15bc4584b5b87ce16dc2d5852909b222c40ad868693af144c28f8886848b275c66382451966092c5ad4e718d3a39c2707c3e707d2022c29784428dab1b5437086d911291b5643c86d510f9339e1f583e91c1d331e4eb8b69198e09046734d6d8ab635b47084e7182f614320b2c1650391188e0a885670c4538de6078333180d2b263d18dc48a7f21941f7886e872315bc26c438f872214fc1c747fb8a2e1fea3f5c0a90c4d19065528641152d07d60fa87ea84a3094456446039c6e180a096c05d025939be09380f69cdb0da4735c5f304690c76332831c9b8f1b644e24b018ba61852567c1a91b8d2b1604481ec843b175c138803f043909961328ac480e71d3438080728ee30a743b8425184a22b3c1258b0084a309341284b0d8da22a8257fc19503d92b2657f8ac9049e2c32734c5f30471399e36e86df0da62b02732c1a71039398e19e83769cc3199409b831a958b17cc02e823884a309445624e5f8bee08d272ec05f0465396e2068440940f282c06f88b69323017411b498180ba08ca30ec5f3046d13560298076879b26fc36889ba8797015411743c386d20f7a1e0c61d0511012e26a804a8773160c1dc83c10786281c1df8a6e87870f041dc83c307a2280a1e0c3b90b06)))) (q (q (ReplayFast.packedGroup 6 0x5ec1b28e7f18b61b0414383a1066e31942e9866b09861852143c52d0b29099619e8389070605ec10bc52f08721432105c20b04c90856263822d042a19fa0bcc5f302f22bb2105c5f30caa32340bcc367046902966078c0906ce39aa04ccec9006602c410f8099180e302405286551829029612f8bd115aa2b5c2f9820b0b9208dc02e8b2d005a10dc6098c110852041c23083f11b121f2c1488653182d026676480330162087c05285f3087e02642e98615042e05e473442178be6174c30a865304be358c1ac83690d96085c11b805100ba0a2401584b5050e0d3418b8bd918d60bac63a4317866204dc0fc8e150e8a1c1c18b831b050216840aa434d97ae311c1728c40850f10ec1438bd7188e0d34628443b97b231ac1a68c7485132cdc59d8b23050f0cc414342178be6174c32983690d96097c30a8d63046e017410b8b41168e2d0c2f78b20842f17cc11b8065002a0da4365836f06b2174c30a8d63084612d4144843b042e186456985ef15ed085e1b785f30ba6185410b8d9d09821a1225acc4b192a2f8c651833105d61b041a489fa85131b2c1448c93193a17bc5f042898056171c23083f11b121f2c1448bd718a2041c148c48709690a26164874d0f4a1c1c09b83310fd20c5c14c838b0521026621f825f0be604dc0fc866305122be46298be715f6082c21b80350b92327c1f18ca508c219945a4805308520fc43d282c90e0e05543a68099013e1fa463b8299052208d41c583590fd919962f9899085131ae421f420b8a020dbc10542879c2a186c151874509020a1c144809f17bd198e198833518a518665798af10a1917be175834d890e0d3221fc43f0be616ec2ea85d30ba2326c6548c4f066e131c01b8137046a08dc1ac805d0cca2d143be870705921c843a283f302a601c4102443f84be17cc32a8be50c2a194c6b18ca71942121c7368c970d960bac1a6c6c1143d0cfe1b7833e814b02c405282658caa3182052c0b11d9200cc10f8c3f06620c2c35c8c650ba60d241c1838906b2060c0bd837704ca38543f48c55055a0e640528b9684cb0cc401a81370e8a1d2c383871f0636198c0a9421f8bae081e15f8345043502c60198ec9181a315c103821f06ce02c463c421f8be6175c30a823902f305e41c340b18bae02c42f9861508462bac574835906de10dc132843f159902c619780b1043d099663e8037026e09941a68c870cca172c2638e870ef9099659e8c7f18fa087c10d8045173604d40868463117a087631c847c8417082c11c80630a19081e6068c4318ae17cc0198ec9040e08e410e8386840f17cc5758ae906b20dbc1b48367086e31ec63c8c7d0662099464385d30c2a108c63f82071906193c64286cb1bde1b041a483a0887b1b6c55143a1948a28cc3708a42840f173c198803508c20fc43d282c90e0e1d343f6820707160a641d042658b9e04dc1988035098e19943be870705921d143af83f3040e108c31686150ba2320a10ec1790c2a174c2e88e0c80673b2427f850b00660dc413281a3070d00ce28584ff1d92315c32a8c610066068c1c483490d723192019cec918ae18642f7843d18ba195463085fd01fa04940948b970ca60c14019821d055a30fa30ccc090c32194c63146198bde10f462e865518c2171c01b8618901b360c10346198612195414c8c6118be1864230862f101a36241f8875f08462c046324ec984ea098c62b4ec799663af643a86dd111d10f621e89e29c9b393451186dd141d393636f8e418db6284270ac2a30fd1383664386b91905382600a800d0129379e00a800d012109961b8826482a704dc0a946658cca0c6a102c5cd066e00d41024d9d8be60dc421b4d8f8b86081267ec55703c10736071817103992dae3268b791c11278e2ea8614852b14845b540818a5e0a540128081088504ce0768132809f022c297857307ee077c027844302ae0a5406389e299ef005c00e80f484a3106c11a85f304a132d6054829697e7393408b428587ae06bc4f08d590a161fac0f0422b850a36741154bef807e1a2e2eb821e8987389c294868a8357130c25e8162826705dc0d681d9026606ac03d4bd5835205c41e381ce91db15a405b88ed1b9d203e6c981510eaf1f5c384c739036d1c1602d8093001a03d237ac4951c19136e0f38dee82ff39045a5817f03c10c9e29484da827f06ac09f41d18aca385204dc499093a107c07840338b8e1d5c13b8033007e175c1a2821e806709dc2e3846700661bd430c862f101a203c3a48d891b1a0c9c05e80c3098a026c5f48207065e05440e88bd48deb171c233803317de1c1437a8d89065e0c9c1f8867d0846075c68046f58e0a1c243a486f5040e18bc30c8cb497df33dc5f9803308ce026c05e475799fa2fbc67a8619013600cc2338d8e8843167c210475382921ff2381c44d094a03842468db11b1504ee09d815c8d1b12f4260868c8d9b1a4c6be46a38d3a1b3224dc0ed0d46079c2a3854b0936142628481d88dfb174430a435b8a76073a145c6b10d89075e2e9869f0c2902c6197804d18fa0f8c0228b9b007e2cf40248c0d004e002c0fc8335026e321c2f080b118ce02740eb821b05320b1c641861b0e0612040aa828b00aa0e3462b8c7b06d23af20ebc04517360cbc0248c0d066a321c2f080b118ce02740268c7d007e2cf4013823d04de095c7638c8118ae) (ReplayFast.packedGroup 6 0x296621825718ad01e61338033009200ec03bc25b187d012611e80450b8e003c152803305322d940248803100e1e9c38083f108b2029403c805300ee03f4068825501a62e52068c0d3172d029611e800f053e00cc6218c5715de096407e84d51679012611e804880f301e459c8255166d01e612e8269187d01162e38758807708f403c802b001e0a9414f8033053201140528269172a2f5c01d81291bed029614c8c4317362f6c01f811c80f308f42e3800f054a186c14f81f700660a6413f82e105c60134022860510061e9c1f8845908c231fc1348b9517ae00ec09480d0808b0a6459b8b3d16362c8402283f4809b171c1f18055009220044018807139a168c0aa87a70e020f2c25c80a510160fcc03c807702de0c5434a845f0a2e051408b870f0e2a063c09c848d0a6e0f9427b40498b8e1812015c5eb0856171c3ac81f4801f013463685c703f600cc620862b05320d142cb800f04da099c1378b3b15d631c40158ae9059214d2007cc77068a171c21182190de2086c005800f009200fc5cc85a50b52175c6058b3b08ce31c4263822d0f4a2734383822f18ee0c741248c5504720d641b38e6118d10c764d984d713690b264018c0b008a0c72116c037045901360198c41009a0a642f1876483f700cc62081fb04ce0b2218ec7a708e50b260fd803318820a641648c71068a09aa164c03318820a64164804906960862164c31d167600cc62082991b0a31b42158c0b05922e642338ec50f4a27346c3800f068a392c10d8c770b52131c1a8822f866a31a4195835906ce315402a85eb049208ba1a8ca37146a15cc56a42c9808a361a0fdc033188218ac14c8aeb15d201146c38299006631043158aeb15d201141a98c770b8a0c7459d81fb0eba0d442eb85e318e231b41648473805e10ac1f9880b098a11640b1801d08e507ee14c8033188218ac5758ae9008a0c7459d8c0b005631b46cb8eb108ea0d140fd402b853200cc620862b15d62ba4022835318ee171401582c98592201c29a45dd8bae381229ac23d04ae09bc62a8c710bd610ac302402b80560a640198c410c562bac574804506a631dc2e2822d085609bc638431d80663104136831c823b04746fb431d853200fc6c3403385320aa415182ad18ce2e640198b3b02520ada103c03b1c120332019c2990c560aa4151803315e6081c3958535066e08143a2870706320cf4634824107160eaa120c137063900ce0198347075d00ce1278241006631c21fac0a307e9165e14c8e4b0bc238142cb826715d5165e1338ae88a6b31dc1518ca8840f32ac605402985320ebc1a480290c020a8448982ad18e61954638859718ed00a601489130532081c2ee83450a6917765a282a51675081e48985dd040d18060148913166e0a6415bc273061100a64898af100520a941508c4f0caa0ada2dfc5bf0d42180215bc2a1054a313c62682b718a6165e3508aec80532bc4014891318820ab46398af318160adc63b85970caa31c22cbc337049e1a846c7874f0fc6165c2168c6e91af118c08688d695e70d1c18c4aed95da02d405c896895e3244c14c826706112bb646c80bb114d244e4898aef15da2bc45cc829b17292bc6153829d18812bbe4898c6717360a846218aed85320d141d749138532034a1a9c35312252bae57582ab054a319a575cc73053a320a574cb9b174a0a7c5cc4ae583ce1ea2571cda107c12b5e2958e1f1be527266e389c8946728cc7104ad5809a3912569cbcb0aae11da566c1f103de05dc6f54785877a1e121dbc56702960edc3fe448f882212a4247446d889a11b2551c2f307c1290e0a58db694671f340c789de943f159c75949ff9b7e06da4fec015019d06e62b3814b037127ee254834e93cf15ac05b8e98939f01b46e1499183d20a1a4c3c51f0cee279a1e8c0dd07a2072a4bdc7a3037925e63cd83e0915f069405b84a5115d237670384b10cdd233e1df8e7c8e2f1c5c3d048bd889a27943e64825904a1cca405c5c11d851fb62b983f708f114e63a087c50e7e15f420880e30a7212423bec3bd076e29223afc20103fe0e8a3a8c72113091d2e05580f48e4319e433e89a48e3f2e6c07f8b3c8d8315a4236466b8cd61b044c383b512f11b061d983bb12f519fe2c18e708cd70edc4fe4665854a32e2321cddf153a19f4518463b940625f41e389fe8c4f273c30cc6dd007909ae1358b32886b12bc1f784348bdf191c6f945a1834a1f3c2d084e70ea21cba2d0c5671b5d163e0f18dd28987079414344b583aa39ba21fc19f03261432103c267040d10ee15f8534867f0cfc20d443982ee0794663440b8822148c38d86f905290a2614488ce874f19c435d43a185d6122a13ec1a704f90d6e354827c862f1aa432142eb8afa1f0c3e486fb0e860d6a144c6dd11b909961a882cc84bf079429685430b1d087e0328236842f0eec1f0863b0399083e4058de4841718d42dc41798d620e9a058c5d508150296230842907e100ce76480330162087c04c80a50416099412f832f02f2083c6224179865e05e42f9833707120e0c0bd836715de32442e982170c29097e2f9823502f2097c2f9836706de2bbc6228bdd086e00d42e48c8b1912118411b801500ba2cfc214810707e20b246c4874d0f961fa470a8291053231a43138c8e84cb029462c821f187e2b8c572865318c60cf413283890706)) (q (ReplayFast.packedGroup 6 0x22041a6884a86a71b7441e435196a2264436e856b13ae20f4443834b87de132a18ec1a70af2004c010801b019a033c36e8881106a11342b580b71b6a22bc39786a910960b7c3ed81e5012620f40368ac2843b012436e887e82bb032c10e40958092025404bccb3111d02563708ebc80930a3400985b10b56006c43c815d109a0124419809710c6025430a84a90bfe01bc5bb4097812e01240ae831d07ce004c1f4801b0a56130c048c0910885025e424831d009220cc1468841019a01d4432404982ba21e46598875012e21244c880491071025e0f3884d10f20f9c00985b10b56006c4c884db1c6217e441c88630c2a025c29f85ff00e22dd20edc6cf10f905760ae883303b620e44c8831c83b705744198879051a0f9c0ed8863196621d41a58865069a0124424434d8ae236f21a5c87907ce16dc2d584590942012442481e70bf221bc29f86850cee34ea194c0ad1b9d0c7e0f385f8863b32cc43a40498a462d44420886f0296215c1e4804884e70f9c1f4827282bb03f414683e707d232cc43a80cd02ba09ce2958e4882bb210443280b7094a21e41f38863130e21bc139839111620d540ae40cd87ce004c1f580210ae235746f0852513b611e431c80cc862b0f6423b818119f90b9e3f7802685cb1464253815485bf03f42bc8459089a15ac6da80b7019e1cbc56887da859305bc28b829500da0fbc39487b70861009e2518026856f0bec1f042918ae218e423c428d91061b74433427f8b0a06bc70c42738ade2d6a138c27117dd09b65f9858884d709ac7288ac084d71b7421e420d8c6e0832134c44d0fb61cbc6da425d82022c6a12dc1a70a420fbc05b814b0fed09665a286b91691095e31c865c84ab38fc06a424981b235da11cc5670a4220c4521422f9c7e1bec29d8dd0845b0f6473f421b8fb21f3474e421983523a2c5ea4207840e0b4c16e8d0e840f2ffc1688bf483f7159c6bd41f78ad602dc0d2873b1a9507d60ea80f6839b0dd418784208393144c1f784a108221d1a0aec0230026057420441c5834a105430b81c8824b159409241b18cc2187c32f41879056061a0c4c7871a9d05e63c68471103d05562b081a50cde351a0a2c8251b8904e605b8b60826f1914314412d8c1e0ffa094cae30529049628984cc823b0f3c0e640e7879e01e206bc16f1b4d027e2b98d5680f315b43a9403b87260d72019c0330075014e2d380d6807f01bc04f40338066014c01f8287070d00ce01e80330dba24da019c03d006600fc0298387033e00f40f481e51aba01e40d286dd13b222cc4f78d5301cb15ac052c0b70e75027e2b1843480ef274c1f04053807a014c6d283aa807f00fc1bc803d00ee01e4029817908ed014e369805280ef00ec01f837d007a189c1df86dd11de2d4449b81d113e100fe03b803e80f31b744bb407786fe0eba03ac56b115d014e36e89f4807f186401d89d911de05bc02989f1007a1b4c4fa893702961e144d689770e4a00fc37188b31b8a06dc4ee80b713d627bc27f8d5c80a72d4401d404d904e20ac6e24049834a38a2022c579081500fe5a889f103ce136c71889ed0fc227ba01dc03d00671b7c36e89f280571bdc1f040278aba1622007c397067a0ca2001c027001e0a9414f80330532000c0158b9f0f8e3612015c3451c0a1bc42f18d68800700ec6218b951892312c0158003056e2cda001c02b008e16f430d807700ce036404f8053020e000a015c5bd0c3603f40948121166e2f5c625809f00a6000e0018c5105d2121c2f3804501cd000e59b8bd7085a00fc61f825b00a6027c56d8adf15c22b742fb8e5f046e0d641b8836706de0da40328c45188e0d34286838d0a1e0a343b087630ef206c437f870b01ce039424281c5005616742f4831f0fb2000c09b8723031201d2015c5bf005500fe2f582490c0a13d45b2403b807e00ea022c7970e1900fe1a2803f18fa38e45cd4027801e0a9414f80330532009c01d8345007e2e6c2ee8c80807f0d14133826b0de22e8a01dc6b900571cac6294027801e0a9414f80330532009c211842b084e00ac1a2803b0de2086401f8b1a8077099c024402b98862e5459b802b04e6081a015c1291685009e00782a5053e00cc01d802718861cb45cd4027801e00ec01382a5053201143968345043210ec10d800b1636169411b8b97049200aa022c27f054a186c14f81f705321cb41848045172e17ac17082e31706049458d802f04920132022c045173a01e45c182e9174e17dc096823680f30da472e404585be0b9c1728b97174e0d7c5c14027807617f400782a5006618ac14c8b95004e30fc0228bd700f20294174834d18a203461b48e5e814b17f41f683090252312c2228461142901e622c800f00660a6431585fd00760a945ca8027187e01145eb809f0c3601e407e8129166e312c017880b0f4a362424087cb0522314472f836907560d341c5828c80f30a6401d8308808b0d7c32b4027801e0a9430d829f03ee00cc2f5802700f22cdc124804500562d9413f82e3009901e6019800f054a2e5401d829902520c2203bcdf717ad009e019800f054a2e5401d8299004e00bc01b8b37180e04a406681971bcd00ee0078033007600bc03b807904e62cda03cc26700ef0a7c621804984da2cf201dc00f053e00cc01d85eb014a099c019803b0bd601da01dc00f053e00cc024803b00f2) (q (ReplayFast.packedGroup 6 0xf9e4c783b512fd0f9636e89a487bf1b7449443dd8d620ea21e5c6dd14bd0dae0cf819506d50f063c8897887430b8c1ca43938b922034317438d8b9239543f44375857a00ca1b6c2b500650d9e1d2803c86cb083416643538aa23a4a192c5f71d5a0eb2163c2c700650aae16a83c085530d4c19242a786920d9214fc2cd0065010e02181aa853b13e427d429b85360a9c155829d19790a6e14f8baf05362ef214fc29f05522ea200fc01f15210d962ec868c86a71b3c13543518a262dea1a6c6df134d0c967338b0d1549003e09381d503d607540938325001e07ba192c1d5024e12d42c081ef064a14b42c685470a9209d43628497087d0bf636f8aa884eb141c3618498843b1a6c34b820c81e310a446b403f8b02140c2498558803f1b7455a40198dba1b4c522400f96a207541ef836d07ba049c10e800f096a16040cf837d06f6163418486890a8a151c10a843f083a018424b80f10cae007c106400f896a049c17881d5076203643298019001e07ac0f7835716a22b5c1ef827506f600fc1f0879f0e2a1b744db8a39147622fc25782fc807f17f413a837b136228b45148643117600fc5134247953a028e3678a9e81371b4c470401d95621b74546401986e613f46ae81ee801f0cbc0ea8127096a194c32a834d0d12006473d868b003a0bc41d880d903d607bc0b1852d06ae2b5c2c683dd07be101c2a3838b042a026c05180a9001e091c321872100ee069436e867d12dd0d365a881ee81572a3c36d8a8c8033087430686110d1200641ed83dd1d1a154c73c801f0135006610e80ab01e2026c00c8455069902ae00f80a9015635d4314834d96d616e410a83de848f0d341a883311a66343469c8247178d0d465c98c291872091c61e434d997e335466c82471761007600b801d01e10c962a2812703aa07ac0f7852d0b190c8e33b8e9c863b19ac31d41cb896223b201cc03903950bd62918e22824315a409041c98ac6072209bc6af026d0b9e28b8a42848f0a941234241866a0902007c365001d0b8628b8a1e85bf11542f7426384c639b210ec3eb04390ae6673800285270bec17a803c851b1ac4191400987c6002213fc5790911091e30d8754843b36e4001421b833a09e20bec1a51031020e0bb808302f9085635983248397173c2cd81f2837315cc20041b5836a06e4662824719ad06e6121823f1a4d06d667c8ce5049a32c20c2c5cb0429059e2e48e56824312942364095812a318c16a8c54812b0b6c1678c74800732cc001409381c60efc0e5401b8ace052c42889ac8007000c00d809502ce04840498b51107221bc33b8d4282cf000c090828d0006006c04a852d13221b740b3413985f6129409c4167906601d46ae88648193145425b85790822086a04ac0931081012629681ea804305c422680e30822147c25083a080370124659801b0242000a00dc003012a0324010801a82bf142c4f5402182ce1b7441c884116e221bc2b7827f0d62076a00dc0950042006c0af83d716b237ac0f380f482bf000c04981da819302542c281770092057c0c2852d1b9203220c2c15f1966000c10e887482bf02540248cb300060f5c2fd81218dba21d2024c00300921b7442f40f38d2605bc3ec4097959a366204ac84901271b74001409193be1f043dd856b089a15e41f78a331cee06d423540238a32277c0c782e680270bec38140038122004c425800303ce025a001c09301220f9c0ae804910c2004c42580910126008c0018e31111d000e01085b50526214c00d85b10f5208ec42c81af0b0a000c04a8c7318c20b841678be50242320a04ac4bf05be0ae2011c09307d60f9c23d8571012d004e422818501e620f40b5809307ce004c1f58023034a0254447884f0ae217e46f1850f08f6221c0af887f015a052c3fb81b918261ccc2148e1a812b03cc41e828d063a03cc049883d034a158413981bd110e02b404a418581e620f40e18093051a21140f681a507ce0fac2b8847b015a061418ec72f1656033c42c418587ce06e44438e8f036d03ce0498091009221841468e4f1c1e223c43f8519094e21e442285610b121fbc59586d51aa6369442d4093812e024c4c88090819f05ac0d28e1681270a340488097108a22042b5883d07ce0fa45a888870a2e052c04984a110fe14ac2218067030a1c943718607036e118c5214093907a2d44443814b0026008c0af856b07ce0fa40498c1310fe079c29584431096019c0d28dca812720f41f380130046221c0af814b0d1d0246079828d012e20d441e88450026008400d80cd01222204067887f012602dc252806d163d0b7e35882de81e70a34010801b063a03cc1a6884b03de223c41a84ab01be2f8a1a6c835063a212c1468845019a01d4440431d80922184010801b063a223c07a8438863b01244308177035e008400d831d112a0f5c07a81e0863b1b6443c42df8da22252139c5611af502561f383eb0ae611ea024c0950dba0122048c3e700260fa400d852b04e6024210ec6d71121025604b828d0092025410e883d108a069c00980211c1e033441a888106a21aa40f282de843b0a3404a821d110e21142b286a9096e15e40d38dc50e5e1f6c2268de1110108766598dd5111d0256024828d012a087418e834c86a3220441a89ab10950d3636e8844863b0c745a8899106a20d4c1a686dd110d0d360d383b7103a) (ReplayFast.packedGroup 6 0xcb62c184c508021a740c0822d08ee2b4c7578ec70c9215442ab89f703e2078419681230c1e19842ed844488031004026c6df14f2013452f4401898a10ec4f5833902be0b4427f85070d2219340f881230dbe35140a584b714be2ae40b78e2308021c8c1f687d90886104455444138f0a269a196c531065910062b389ad0dd20b9a1d3c47707090e8609381f0871f0ed41d98a0086bb057c0f8812705a10ce61eb8d5885a327ac1eb850b1bd50a7e1eb81af07450a6e14d829e81b70b0c019406987ba11da02cc173044e036c034841300b10a061ae82cf071d06261868d4d06721e0427384e5031107662a581d884ff21546d98d80805703841d9802b091d051e2ba8494803705ac0d2801a81cf1e8c42a40cf8126028e156873c80ef033c0a38915014628844d283bf09122cac3cc827f00ee369455189f1074a039a03bc0cf029e033c53b80a3122a051c4d2827f1442122439f87270e7a1e4437183bf034a15b403c86a9062e0d6c6e78a3f072a0c2c4f880ad04f628841ab8ab701c61dd40b583bf110e221403b82f1097e0824166822909c218ac1d387f884ff033c27b80a2845318dc3088660828f028c0a380cf1442053c3698abf07ae0d5c0af89eb1ab22adc27f81e70c7a357414480130909051e05180cf122a29dc0a3814e838302dc4bd414f88422af20a3ca210da62afc1ab8ab7076a069c2b686a9028e0a2417d80e1029e12146da87d51b15053e1ab8ab701c2069c2b88de1154e01b420884a902321c3c388878f031e1b8c1ad848b1b9e27c42258400828f0d5c55b857903ce16546de84db1c6214042a58aa7090a0764208844d094203642458af50fbd050e03684a90231033e36e80a3953a28340e089990286028c213890502d6069429183571b4a2a4c52880cf079e1a4c39e8e290dc6053c5168147090a0e94741803c828f0d5c5498de11aba2a0427f85390c7a0a2a0a1ca0d14d21b3c54f890513322b3c39f878b0e7a1e4437183c9034a15f443688690ada35e436d86a91b9e20141ad8317072a2a6c0568147028600f413d828305020d5c54980e304520d6413f84851c62091c0f5427f8e821f1439e87750e8611342a084e90972122c248831b08ca18fc3bf84f50d75091e1828de102ba18e424f422994d226640b58a0d10da21a4437886b07b629440428693062616ec11441c18382109a114c3c506c6089c11486ee8383091c5068a9d10de21ac4828357152607041eb815f1b4a35644f0847303ce294431e84ff05123574070848508ea1c0c54082f1099a0a4a0e0ca69034e091c1ab8a93141a2a74482856d0d52070414480e104fe29440c083d9045a11dc31e86450a92155c5b981e1150232d4382806d0952123c3e4871916c62dbc168811884ff0d5c54980e1034e05bc34983c508ea2a046f08485094a36d439787870f1e09fc1d0836288eb15e42918e2d09521044391818f179a03ca0e0ca690d520d5c5498579153a24142918a0d10da21a40f38dbd09b638c42ca85490a96150c540848509fe14045288411089a128436281ad03b205bc34985df075219140e08297097212ec5828b07070e0d241a28347044e08a41418281059e0c1c6958cc508ea2b62270c7750af2221432f865d0c56174431c86330d7612145bc8671089a1b144ea87b11cf2182c27089c30fba2a9a27bc6d3157d13d633a87fe89ab069c0de409787ae025a22ac4550c51133631b860f0cc1131e00589fc890f1934243425582e21a4c12a40478cc211e4023847e810b021473944b5836e1f5408d4265860a032c0f18135032e12d2020c639060a057406581e30082099425ac639060a05740f18d5f096912fe4e182f7144112d624f8041826a04c40208e590cb5127e6ca82cc893b18e40ae80410cc112663c78b66892f069c40c449387b2021423b41538e3a054a151c2a3059912363c38d9e841718c4105448982d60efc6fd40e7947e29744b789a501ce2882210c6df0841057e0af8b5888db1ac42364485890a2a2a236c1af0b0a0f5c4f5846d1ab1121636e8aae885714b40f28177034501862b884d8807f01842818559007e1d2a0a7c42b029e238a1e6c3cd090a2722243c0ed093a127c2aa8508890b1b8436b89c688f70cdc68f44579cba2604095405580aa17ac71a43518ac60d42156c5791d110a8e0978e590cb9058e00b800b02c50a86076849c85370a6c15082a3055a1992151cbab05462eda058c1a91b9a0352023c047016110a61788111020a3afa09dc4290276115a23ac5cd006a1bba239c6b11ce50a8614d8cc91a0e0a845e144718efa262c1d9898e863b19ac18e8471078a0f3c4c64471948e2622152c47108e632ec1528bac88e70ab41518bb888e32f2466882a11a2111b628286f488d735bc71040a9815203d222cc459021204445904459967a041c5ed44478ca6111a21fc5c3049e350221eca21142e22e44a188f3139e281221dcdf10a36144428b8916810b1ab43578084887337dc0058e3c80770f14112803a886b18e4065847e8863069c3108e06885b14443e7442b82a205244824429801a37a2213ca9b08431b6c54e441d8db62952205c14900da27fa204c6db12bd053e0a7895c880f141c3654401815a3aea1ffc6dd14810fd636f8a40810b1f4404243f3957a07944d243f1900a1cdc18b43eb8dbe25c21f4c07b0345))))) (q (q (q (ReplayFast.packedGroup 6 0x79c71880131322165428786d3001e159c53d8919003e0d2c555401383c2079c71884db15ca2644369800f1232007c555801314c107e61f681f8843f15e46b941f9889611e20f0c00f1ccd0706318847c831302dc09c416d860600ca004c5c7001105a636986df156504e623581b6824b1f5c0568708814314342cf821e80d31b94710401382de1f82007c169001e04940098069026614b41ab8d5d1b4a04e431180a0827322ac4c589a312fe26841dd82fb01c20f8438b8d8a801f04940098069026614b40078985117e06941ab8d5d1b4a28f450e89f91d8204e451d41258026264403440d190aa1cbc3c3878f050101a6007856700d200bc092816d07ea05441a68e4d1b4a10c4068416d801e0f7423b8125801e070436f8069005e003c1ee8e4d05f60fd40a884c50d12159c52f83bb0cfa0f840c4879b01a21b8c3c18607012e0f5c0db833b024a133c5a58cf3016a02dc112803880d3003c0b68069069a0fd46d285a101a101a6007806882db003c0b681c1869a06941fa8623085a297a0b6c0130b1e05a61d4800f80260dec00741478c9a358a068c6df14f1003e009800f0a5a159c25b80d102d229240d386a906ae26446ae8a5b1186051c52c4169801e03440b681c103f2078412381f706ae05a2123c8ab118e06946a986a906ae1cf415688da83c3003c0fc84710ace268446c8a731aa60d5c39e8b2b155a1b8c3cc80df092e00cc07b83db14320bec6c081e117ed07e66ff80128383130c009416d82da003a068c013001e04cc29681c101a2262a0e0c013026614b40b681c1002605b42b3852d034a354c39e86e3037a357421041e1860627020e0c97f11560bec1ab8d5d13462684070844d094a362c38887bb0d82104a0b6c991002505a62b384b7131e268c4d081a70d52051e2bc8268826707946e940d186ae26446ae80a194b6230c03a8a58801f1b7c52f800f134e354c59587990026024e0498a22808f12c405b8d6c80830704558400f8026159c02380a10dbe3b1c7268a5f14f2069c3548143028e27cc020802f026627146c0827f12f61e6405680b70f1e0e5413d8283068a27cc558863914be2714112888b065e0b341a48169001e03441318656801f27cc558863902da003c63286b918c105b64f98ab10c72356c55c80e117d20e345f84169810a169411a8caf071a33c2099c37f0025010653c81a71116004c26281e300820c140998ab115720ab43cd80939b02024a0a3c1a707820d6a0a1ca2305ee024a050c38f14920eec502409386fe2712026ca5f076629e2023c3a507ae1ac40d7875f002605dc6f5858f0b06131436f8ec71c9a00cc4f08339050a297c28286970d36193414f83bb028e10e41a1820b054900be36f88de802700bc00988e90afa0edc47e8567009a23cc1da81a7096e1aa41ab89110126033c39e890f0dc61e443d88571037a0d6c22580ad1d7623ba009c02f076e23f4009804d0d5206041ec88f3107620f42628357092611d423b8e7f122216942d4889b0a92154c2ab863d05f61c0c5b981e1121e082c23f8047058210e2017c013098a00bc1db8069048e1cbc3998b2b0e620b8414e8750805f004c02683571b4a00bc2b384b7048e1cbc3998b2b0f1e1cc414e82e7131e25fc1f389a307da069c354827d0af225dc3ed844b089a0a444d0402f809a0d5c0098da515a6079c116863d08ee15245b983d90302155c0f080d90d4a0cbc1ac814b0a2e159c26284b7087a050c0d38dc5099605146e183b50ff61cbc1f184f102d205b401783f10ce61e3c3ed81f906360e540508daa8287231c5388a7505f6123c6d88142876f3694009429d876e122450242478296159c6e281bb034a263a015c1e715a5004e1c2801311f200ac4748d530e7a1b8c1de81a5009a0d5c4888567098a06f40568401053a23f435480b1055a09ec487824707550a76026801311f200ac4748d530e821f1439e86e3034a0d5c48888f301c60a72200c8e906ae24440f5889b1c6201d4487429d853a243c74183a511dd0a763588357122215c46f08d5d121a13fc208828b13c218f4248844b07360a72015c04d11e610ec47e81a706ae24442bc8567096e1aa423a889b08020d5c48880e105f610ec47e85711bc238c46ae890d09fe12a4015863d0d8a1b2c2a981d517f20eac1608eba88eb0d5c48881e71b7a136c2ca8e310a92243427f890f0d8a128431e809088770d5c488815f13d60ce40f384ff0c7a226c6ae82fb0e06243a200c269121d004e009840108ea10ec4c544758296145c3c28e2312fe1c9c1dd879d15460e944bb44019b3611c40e8840088773b040e840138a2e01342b384b706ae004c21d8a491402296c0d38dc509960e3c39783ed0f1e15e4354835b0fb600cc225844d0522296221dc14b0a2e05bc71181450e4e28143ce83bb07c20bec46381e709b638c40a5851702de388c0a2872514e629c43038e20802701341ab815f13d60ce40f384ff0c7a357421d8a0114b6230c0098a58887701340af81e713d613fc6ae814b0a2e388c39286e3036e10865768413874a00ca196c30304510136196804d0876104a200c145131d013602683a108020cb21d0c69d07b20604363855717960e840f0404d865a0134210843b9b4a1b7c53c83b7134d108602684138dbe104c52f404d809a0cb636f8916809b0cb41eb83d90099) (ReplayFast.packedGroup 6 0x76606e80df143506e619e828501d5068e19e8da8830b19c434c4157844e055a0bec305019604d20b9c08905d2277a0abc17306c5054e07089fa829f079c0af41438c72127406582a2827f07642c8413985e6085a092cda50709047e2ae88dc806f00dc0c240c7818e3642079c3071c3903b608f8df681d71ac414f40e5805a10fa068c56705cd02ce2948124815f1924322864d000616e2048c64d06720a842a988088107148c079405989420242026c4a1130d00fe2b6817c804b1ecc38f810504b900660ef835509ad003e36e800f004a00fc00c828700ed00fe012800f003200fc026848514ba01dc2c383f303d207dc144404d9bfe01da020c34706920d0201fc019001e009403b852d007e3574557403f807e0094007801900ee269412f84f6807f003c0128a21034a00fc14480e5119d00fe007802500ee264400c402596a2006636f8a230dbe006417d802500822aa401f80eb009a29e42b68a5f01060cbc007888d1112060c068885509aa02cc05783e10f321e843c78059062e0c440a940d18dbe00fc00c80eb009a0bec3d140418dbe00fc075804d01a215b453c81a70032003c55e81df008103ae041837b00490346154803f0dbe29e4354800f157a00940ad8a410ada050442a872f0f1e03ac1ee80d081d700fc36f8a7914be01345b340d18e5e2cac01f86df14f2069c00c8a23119e11dc1a640c581b2051a03cc0790fd9006646f8019010700fc1d44019804a0dec01f8a791446009452f8019134e354c59587991b02271452f877b06fe290200cca230ada297c012800f157a14a401f8a79010629040dc81410031020e01281e3007e29e40078abd01060dfc3c889c50f36360201fc03f01273694154404f8c8e0a3c22a403f8da61b7c01f804f14be237c4d383bd034a0314107403f809e00fc135407988a6077c1fb8157010100fe36f809701b20094068852900f2297c46f8a2307760bec1f0879f0e2a00fc55880b71b16044c08b8ab900ce12bc5548777070500fe6e986b1035e05dc2c28529097a15cc01f850d0d2e0daa027c6df004a0344294888f11162b0452f858f134e06946a983bd041e1d0459582f10f8a1e645118aa305ee27cc4e280e91572024c55880cb009d03a6326828b043a1972049c0e3089a022455486131d0a197c20780928113113409c404f8112222c4478573009e18e471d812f05fa11fc32e8ab901b2104422580938c7a124203cc6df004a01e44d3837b14be354c595879901250346007814e80f301e435e82a880f31b7c03c407d82ee078c0d683e880f300940078abd111e222c560852902b60f5c2c788df067211cc51181430c7a19343418ab913a21c0c55840259cce1b7c01289a7122e288c2448b2b0f320efc1f08917004a269c03e8a2305ee27141df807906f2290203ec025134e297c1de8d5316561e641f0807d11be031617d8a2280fb297c01289a71aa62cac3cc83bd07c2288c17b89c5004a269c48b81ed1aa62cac3cc83bd07c20bc439f87270e7a1b8c0b581a50ada081406281bc804b01f40128a2307420f64445888f001e01dc0688a79076a0ea41d584930c6e1a0c69086b91a4503466d2802480fb009451183d9027d009648b800f00ee297c0b78a23077600940f888df02be0bec53c81a707c21e6c3ce86e30e4e36d414a8ab115523aac0ef4025870a297c0688a7914460eec03e83e10f361b8c3cc878f034e222c447856d0d520d6c18b88051b9e0e54019830b028202b413d83051b52039c04281a301d603a407681d5004a2ae45738211043e0b3431c8ab083471e74393891714be05bc0978205070d039e31b80e680fb288c179803305ee271417880d114f2297c1dd891702de222c447813f034605040f080eb01d2075403e87230e5e08146e780c5815a04d203ec2f10f1e0c5c1858da9018a01f409a41e18d5215b4179803305ee271417881a70776245c0b7800f00ee0784391872f1b9e02b4097820580ce02340c6852105f907863c3878f072a0b3c1b184ef09d61f6c22589751572087c55885730869068e354856d034e0eec42a872f0e661e1c3c78727072a388c1678d9e827f0bc4445888f027e0212068ca5f14460eec445888f07161ac41eb81af06ba11cc0bf813f01a20e1209fc2f705e62714114803281a333841a48345067a0d1c1128d231986346c616824108920812041c88b111e020c1d88177035a14a40ad81a3062e01ec185813e80330c341da80d1003106e60bb81e31a91056631484510a8e2c9c4e5413989420d3a092c1590371039e10982cc814b33dc6aa401987660f8407387990a661262009c3fb09b9003e36981e1003214b46ae800f1322004c2b389a911c2289400f81a5014a233a034c56700d100663698013001e26a400d891880271b4c0f084c30026003c4708a2505f6006453d83b51592246200cc6d303c2003c00c84c3123100660a58013001e2384092801f016e289417d81af03c206dc09c87330e6a2aac39387310ece2dcc41382e11596152453086b900320f4c19083a3074a09ec1578032824b004c0d781e10ae2164436981e1019a003c48c88e1144a0bec0a58de11556224c6ae84fd09f215c42b3823915760dcc5aa8061089e192c1f686b304160b9c092847e847301b40a58411095208e425a83ed015a02d423e82478c7200ca009c1e109b6)) (q (ReplayFast.packedGroup 6 0x2dc2058a3081df0c84077832100c21b3c14f8a91016e04a40a1cb51069d04a60a5875716f903e6020834e81db15f40b8869301f20352041c4110a3e15f40b88693045e204a030cdff0106018447280cd801e2422030c08300c2357427f84f91c62079c5a885711bc203b400788e711fe069409480cd1b4a1ac44f0828b11ee23c41d8839b0c7a05c43498de503ee13644814129801e03be367890a81db1b74471408380c238c40f38b5101de020c0b080ed001e190c6a1899c81db251c75089288107018471880ef0752357428784ff09f2079c5a885711bc215fc0768da50d62278414583b1073618f42ac84d90896020c0a940ed825219dc0a1800f1a8603b20a1c5650cee050c0b5882d12921b4c4a24143923a1b4c49540ef80c22d446f080ef02c203341d2814282c301dc4b741439aba13fc27c8e3103ce15c40a18da50d6227841d8839b09b204e44b081d1133904e60078937125225444a1813912d9050e71881e70642258400d899c81df03bc1ab814282a71b741a7414380c2050c6f08b510199050e07780611aba143c27f84f91c62079c5a885711bc215fc1d28da50d62278414583b1073618f42ac844b01060d3c03b83b712d624d44a781391281020e25b86dd028607445be881d0742265c4c487cd0a6e1044041414392360ab44ad891d129a255c07184110d260bac24840ef80c238c40f38b5101de04a61a7807705d103be33b80ef1a861b7414f40ef8dba03b6367899e819b0eac182815d1b2a050a05fc1a502d60ef2036c16f076604a2030c06106ae01b403085711bc238c46ae81eb16a213fc4f5834f075602fc4b0890914da2a5c0d386a90af206ea05fc3ab069e12dc1d481eb008a02fc44c8e65076902fe33b8003017e20dc47f890311f623c405384a901c223dc1e280cd06923012066c00303ea1c140428b6f065a01bc10940bf96fa207473287cd0a7a298c5338a03031e054a022c00312ae238c41f88a312b6029c4a6816f0d260112036c06106ae003c0308de11c6235740f584ff0a1e27ac1d586390dba259c45388e512da250c03684a901c2390c3878713031e1ed424784330c7a17f432b40a7892608b418a8181065a0d7a030c57f0ae205846ae84f9017e164c0f584fd1aca03bc053860900c20c845a8834f019a192c0c3896310f62a944858e6514de1acc076418782c202fc32580cd0afe15c46ae84f90b2607ac27e8d6501de029c30480610642061c35980ed0d9e21da076c44f16aa3a5c10585d50806376433082c101d905861908b51069e05840c38963154a242c7328a6e830f0c845a8857b0d4e1b3c1b5890882c30c845a8834f1c6207ac6f0816112c62354552890b150e2a642b38677103a2df40a5806d095210445a9853d0f9a05bc0c78a570492122a0b0c32116a20d3c71881eb1aba378414f809b0d9e24245428a97029612a40b08a8500da0e941848033030e29520b0c6430d12058461d4321801e0ba2184c3a50a0213fc6bb83d306420de41bb832500be0c241a143d9951e048454b43c1843e1f320c3c16f016a061a1dfc0b714c9061e28b814b030e06da1dec51703f6052c0c343bb89b22a5a1dbc3e513310ed6462800f11410e9e454800f11390e864c9800f123d0e3e552879514d907e61f6840f084a110c54241bb896e159c0a581f903760b2c39787330fb61cc42258e1301a10e363318c91066e3112127cb3d1902093c62141f983f235ea1b9c6931bad0dc6453893712d204844b6436f8dba23921b3c36714d90dae4b08a9d029615c42b683ab14da18e40d3880503f31ccc39c873103f10d4633b8e9b06a20fb47488a8686bb04240878b18821b04345c2435b92b20c8c4ab4355868e10aa1a7c07712b90d364698a85095e2a3a1a5c64114210d0e30e865e85030dbc1404341951a0c3618684ad094629fa19dc33b108504c60988ac5025d0cee0078872863717440b3431782ce197a186ca8309422a520b3cb7902cd09de13b866082cf39e436240738d8a11445bc402d805a01cc0b340e58bca039217ec5490dd50bde36d8a8e85e7017c05440e58b86093c30180e485e30a7c174c6dd0da625ca04dc2a30dba026a173ca970dbe2ae2157c95712c225644ae81dd12b50ab649e86dd12850a9636e88a285430a8436e83ea805f00bc14741cd8c9a000c32486450b0602bc5bc89f709820732151c8d50d9e234a0b4c16905450a4636e895881870a444dd82910db626f205fc37309fa3572000c0bf0002030a09fc1e5027d0a8e54886d115190a862048960853f25843678962853b1a5c36242918dba1b7c4e24213842623aa017c6dd005d0a3e46986db11a103060608e2b1ca5030601880c0850f1664705428186e2143213fca53141e08944dd427d8c260812135c27d04d624ec1d9893884fb254c49e83c5129909ae1da83bb129504fe0bb813e81bb09ac50380dd01c62332135c8a9132e03844be426984c62294071889e84c7037406f893e84bf248448f83ef1249097645180df12b509064b0867712b907e625b80d103f2150211cc9050cee2422114c00f115202dc4ca422780ea2a4a10ec00f016a02ec4654079816601e210bc075152d084e10988ad00e22322109c06d00d626e2108c0e10111083e1ee83a6830306041ec869d1cc50816104830304f107de28f853883c3082418186390599) (q (ReplayFast.packedGroup 6 0x7c0088357001e015402083b680a7007c6d2801101760a641ab800f00c2131403481c30c5a19dc035899101a603dc06e8b8d00a62e3a035c1a50ad6003c478890311ee038c1e781710e76073a034c29906ae01544cb88e71322034c1d380f701ba03d202ac133029e0b4419c89031132036431e84a5024101360c180450022003c5a8834f017604a2022c2990022003c00f8061075636945478a4d009a240402280ee809b003c50489910266232c4ca81d51bd901160078da5149a05bc5b84011808a004400f83a913220492022c045114e011402a804d12860f3c6f68b2b0f320adc4b0404d803e00441d48061009a24a202ac01f00220ea46d28950809b3694099846d11ca251c4a8856f02de20440b0404580220ea41528011003e369403083570522011407b804d04c61b744a2894d12b624f434981710cf212941e7805512ae147c20882eb13d101566ea86891809013636e891c808b007c6d2801102be07941c24029879e0baa008c01113220152008c0110bf201140fa801f00c20d5c6f7802912ba01342b184b712c2256c4a988bd06b501361d288a312c2255c4ad803d01720132014c01f06ae01140fa8083003e0d5c0088045038601846d283a501a60ff413480f717be2e0c01983990051004600881e900ab01145a880fd003e0d5c0fa8069008a070c0fa801f1b4a0e942b4805500d61b744ad88e312ba09044a6816b01ad01a603486dd12aa25bc4a1896d0d5206a40674069927a256c471895312ba2b3c354806880ab01140e1801f1b4a0e9402a806b8272258202ac6dd127a256c471895d0482253408e816b0a2e0f3c39e873f0dda181c3f287270f1605342648e03103e1b341b985c100a9004602281c303d6007c1ab826900da00440fa837b00d6020e36e813e80db011400f835704d201841d28da5002207d4036806b92c2228c4a6895712b6028c041401196e6152400f8dd50a560d5c02281c303ea018403580f703d60eac1bd8ea907b60c74364801104d230045fe846108ca1ae45fd8b89081a300a09fc955114e26ac4b640118c8a141c31b864f0022396a035c01f06ae01140e181f500c236941d280d301ee01b412e88a312b601ac01e40f5894a2e2a036c3fd0dba0dc4453896d0f721294279406b894a02e45c54045808a17e40fa801f00c20d5c6f7806b124a24a4491891f04be158c33b844d09420c8c0e481dd0fa617f431e87bd1bba11a2035cdef003e0d5c2fc81f500c2057c1d5806b1b7a1654182854909fe06ec362863d00da0904157406d8dba25bc4b6896707de128464c406b803e2b4c6f783570bf207d4036806b12c2238c4a6895d0482256c4ab816f01af1a4c064406d803e0d5c09f835500b603d41bf8e0880d70dbc00f8ad31bde0d5c2fc81f50dba229c4a8896f12da0b244b34045808a079c1ef891c808b07dc03687e7123a07d42b4801f0756228c47189610a4606044a6869302de035c2b7858b12ba090425b835712b624f413580450af20634033806b125e1bca0c6c0e1094a207c39187290f0e063c38a83731c660b6c08c40d791c625340b788a311c60d5c5b9895b12ae0a54391818f0112038449e406d83ee0eac1ef81f5003e079436e88a712aa23940c0895102de0ecc1ab81f912da15bc4b789430a2e0bec070806d07c2259c3cc879d031e1c9c74a818d01ae103c0338933126107e65b9896700da0bec4a14181803e0d5c001818108ee08b418a81fd0bee017c17983ad0d5a38f4104830306c907de1d2801f03ee06e448e41f787be0e940dc801e83eb01844b480610521075630b803e83a71aa40e941218242205471941d3834e1f6a0dfcd6f1b6906ee41084050cc1062611382888227003c5158075130503be5a88484817f0b843eb87390296003c3fd81b7034e087401e83a5077e0ed2051c4af094a2592034c1a90145007e00f82f1001e01a45a88a9c80d30bc4007801f01de234c0308a8f13222424262851700d22a1426d80bf133a190c3738a3080d3052c007806909362a5c1a58a3280d301a40d2899c817f145c25b801f05e2003c552857b00c22a3c07788d309b614ac4ce81a503a205ac1c780bf03f61afc1d280670e5e1f6401981f90225026e250821f0f7235aa00fc2f1001e03bc030801f013626445a8834f0d9e242c33b8b7d1a861f344cf818f0936136c0f38dbd15322a1c2ca854b011214046fe4113829603446b781be81df0184077811306422a944b08a8f098626740d28db50e5e2cac1e88a10822703bc19086cf02262d4454f411380c22a4408984c3133d044e4b1852d00ea06942c68547153202dc6da87330e6a1cc438a832306a22a1c59a8067011e036408989bf05f2284a0a9c0b70e5e1ee40db8e9f13cd05262428a290cf62652077c32101de2a940a48a6d0d5624240308a8f12c2069c6da872f0e661cd439c87310e2a054c542825b0285054e4b0857b1212054c6ea834e82a702dc2b584b701a2150410f83ed08b62a5c6b388171d21007e367801e82930c84077890900c22a3c4b080b703120e94518815302922a140db8b730e6615bc3988acb069d06260a18187807a2a3c4b080b710ee21e448480fd0afe052c0c481b7150a1ccc39a852b16e637bc39887bd0a8a151c2a4854b03d603441ec8d6107da2b5c20b82df1036074c0ea87eb0a1a182c33683a282a7) (ReplayFast.packedGroup 6 0xfc01e8091014e004436d803f007a257c1d28a6b034e241c40e8a9b0d52283c52983c5003605040358a8300da09fc4dd837300e205e2036c01115062a54182895f074a29ac0d38a0f10ea21cc104806d151a15cc0658639018e095c11082cc80db104434983c502de0d841858011061a01b43c987c302e60e52036c16f0d26148c3da87270f16207c1b18067044609e42fe86111cf20d2421787f907da1b1427f84dc80d7149c1c3808d1d0a184c20c820480d30d1c6af4061860a3a9202bc52902b6068c03e401b8036201202ac00f0089014e6e082b30956014a026c4b3096229f201fc03f008b0044150404185fa183c039403f85320044007856d075601040228aa1007e26742c788d3012e02d406c804c80a72a5c75b8a84809b0ce4508863d0c9a0a4c54b84ab022e09b438784e31bb500fe0078299075601041bd804514aa05c40088aa1034a21e443b86b10ada160c50883cf1d6a071439e874302821b8c741803f037a2a3c46980ad00a60fb40268a9d097a14a401589d108e61a041cd8399015e11bc039404d8c0e0dec52a8a11079e05c425b851102ca01342ad405390f221dc23e81c10c6a2de41a4828c809b15dc33886b70f62112c0268029152e129c2418a850e36022c0298691024e0a2c6d1852f088d00a6326802904ea0a2a029c87910ee3adc0968a97051a120c348871a809b15dc43c88771ab62a5c2538483150a1c6c0458691025e0a2c14686511afd011614c83ab009a1b6c0078011133601040078011141e0dec5298eb50e7e1e2c366837f018501060078041008a267414c81b907550116007804105320eac6d28a550ada0694008800f1542242428e887910ee1ac45088eb502aa0f3c39e81d10ffa1b8c0b081411d0612f45478573003200ac5428473094e0e6c1dd40418db60a641d5856d001e004402080450022266c026c299037101160078011120e070c0d281ed1b4a294c50786931d6a36b439e873f13761b8c3938307037a3a9c40f4041801e241c358838b0d7a07c44688b4d001e069401f872f0e662cac3938e2f186e3a041d880d903b22a540a386a3150638b452940138a4e004a015c57309bd00a632684070f5d007e2258202803720ac17a40118022007c015801b008200a4022899106ae028c0344045805200440078061151d00a6015801b0082007c4c8801106ae0184026804500a6375402a83a906ae003c6d280dd00ae233446488c1116e147c208808902e21a4c0144057834a003c03a8db5149e282c723872e80ab37541ab800f132e0e9c1d08153031e0374044404596a20112026c02b0036010400f89910306004403084c5008a01340a88d930fae1ce433d8229036d011600781488083007c09983a8803701045a8816100220114020800f133a006c4844045803e00ac10740418022003c0a18041002200ac00f820f008a069400d8df90099011600f80110056003c10788e7003e0ea46d28056808300440078061120203bc01580610022003c00f83dd0036265423b805680570184008800f008a00f42b683a5003e0d5c0158a8f152e29b42bc844d00aa01ac051899116a22424020807680ab0044007806100562a3c00f8357152e11342bc8045007a0e94536856d0986242402081611baa0c7c54288d31422020c0a940418d52069c25b85410e7207ea015c0610022003c022803d074a007c1ab802b0082264402a806d003e0044015800f008a00f403083a5008201544c881a50ada0d5c05c80bb14fe23340df8322817712dc007844d00ea231446489e50f9a0c8a05cc01f002200ac0078045007a01841d280410cee13144c8852d03860d5c5b9854901ba03dc1bd8ea9063a0f6c283869718061a14307844080ab007c4c88011001e011401e83a506ae01845448a65119601542428dd514fa0dec28f82551499015628a84b70022003c030801f06ae2a244c888cb01be011401e83a514ca1aa42be81c30ada282407b837b079229341ed80ed0432120c5fe40418ada0d5c0078b5100ee12dc28a80410036240c47d8677089a1aa44f2805480830694007881d120100ae0308011001e011401e856d074a007c1ab8041005626442618997131a08a41d384a501720edc0ad83911b9e0fb45c840b9834e11342bc84b703a63542015c011001e00ac07c4083831e0842015c0410022003c022803d0ada0e9400f8357096e131428a802b120608e447d8579089a1aa40e980558e5e1f3441484c90d76119c6e7402b896e0104008800f008a00f42b683a5003e0d5c0158997131a2df42bc844d03a61f32015c011029614540078045007a007c1ab80551b7a079c0158595060a136c2a484ff0d8a18f45be87d70df2020c0b78789031617f40338661059604d2041ca4f1466292a02ac01100c219dc05f40418022003c03089950082130c4804041802201840078045007a0e9453281a7103a01042424045808a0c62026c357001e044c47a89911175011614c83ab009a0044022801f06ae01540418991026601ac051c00f042e234a041c0cd00210156026818316a205840c1801f009a0a64008800f00c2015400d806a80ab053c02a406b802201a6007899c80ab061c469404d853201341d5405380d60eda026c04d0022011400f8357001e014c02a8069132201b6020806b801e0622034cb5112090156022804d00a6)))) (q (q (ReplayFast.packedGroup 6 0xca044c2bb006502161588032810718cc01940818c6e00ca01dc2990075014e06580328007000c029407d80060c6a03cc00300f100a6001802880f7000c3fc40778006021203ac003041901ce00181b080e3000c040406f80062daa036c0030c1501ae001809e80d3000c6b840078006001a033c00316f1018603388770db60182033c6df00c3004419d405b87fe28ba001c05b1d8e000c1ab81db10f1016e369800f0572211a02cccc119960cd460e405780ca0a02029c1ff0f7d013e4d7800f1259011e02383408087027411540419302094200cc04f0b0e003c02180fd00a606bc020801907ae025c3588da513d60ce40bf86970c9a02bc0528009065603ac054828500b60ac415a83830c2209e2021c0430b0e014c020858f005d014e027800f0db629b2027c38b006d011e7008eb8808b025445a40438012083c020c587055100fe35a804e807b00241c2403b80120eba01bc009075100d60048042805706ac09d4029860a03a2011c3cb14a50026004801b80220aa2009c99b001e249a004c05500120044550801306f600244b0801b034e0024354838b0abe00fc01e8a5510f221dc2bb801306fe26f4011899d01aa0f1c39e873f0dc61e2c0de80ad07b628441128dad1b3e1a4427581550f6211747548085151e18dc17e4023867a0d24004801306fe26f41a383450036069c354838b0abe00fc01e8a5510f221dc2c1832f02ee284411283c5004600a446982f900560ac4161803b151e00d427f850713a21ebc54e8a9701c212ac70887ef0fea1da438c8041023201bc542403594aa26f45088225078a234c01d8045008e00dc61f8c0918aa318401a82830725011e29781a1150a01bc12c404594aa26f45088225078a234c01d8a8f10f221dc0cf819d006e01140378a85088a195c1fc87f8808b2d7435c8b5e8077069c6da81cb091a1cba01bc5831cbe0d4c050402b8056315c4c0824e8057067c0ce8245083608d45858ac701ca2bf2014c33d068e36a40bb837f137a0d1443c887703c60c1424381ad00d2015c54b807b150a2a741328245096e2a3c22b83ef015a026a011c00914aa006c009837f137a1aa40d3803f068e0d2419e89d5142200ec189822502ee0e2c01e887910ee39ac01188d305f202640cf819d00521a6c106802b05620b043298037153a011c547847d05fa1754039403789ba272c4f18547026e182a015cceb0d7233a2014c00900260dfc4de8349068e006c0d3803f007a160c197802905820b0c32986c505fa15245478327008e2a72014cc23160633ac5ab8e2700de10dc01b8ce2804728440bb887910ee078c1828487035a01a402b8a97150a05d454e8265052e2a3c41083ef00b2338c16a8cda8037002401f8366803308040ff80eb10b9004e008801300122a82009c013001200646d28a6c80330024484855f07160eac2bb800912c2006454e84b700361cbc39986e303a61cc43f880d116520fb422d8a8f02ba014c4694019801221e443b851d0abe0e2c1d580110046267450887ad159e2cac3f78029150a0064055811f0946234c54b83051ae100a615984a7095a234c54b8a8f060a193412b4023801221e443b838b0756029c009401f889e00a2009c38706f2004c00480111541004e004803f1212295401e804502de0e94536814502c2002401f803d060621e443b80130d021a0c057865d0c660c5a009c009007e00f40088303068e0cf400f86370c2200ac009865901562a1431e864d00460b9a00fc9d5060621e443b87f90cbe197415e860d1cf2184c0b3820d0d8a13fc0ac401b834e09ca004c05500360dec03680110db6294c349803f007a0184468895f074a29ac0d386a9141e09fc4dd82f900760c4400f8a9b0cee14540048a830bfe01bc0338698801300441e2806b151a1aa42b6887110ea21cc2118eb7152a0384020876b0eda1b8c30387750f16373c26486bb02ae0022020c63905de0bb431e827b0cba195c160804080d712dc0d386a90ada36d439787330e721e1c398882f06c6132435d84f108be074a00fc6db002201844688a0f05f200fc01e83a514d60f1400d86a912be14a40ad801f150617fc037806b04a62a343ad89d11046061200fc0110db6283c01f803d074a29ac1e2869300c223444af81a70d5215b400c80ab1b6a1cbc3c3836309e213b410f81d3003e2a52036c37f003501ae0d38db5016e12bc39787350f1e1c541ca811b05a60452033c8230eb6094a030c01b0db600fc01e830500c20dec0088a0f074a29ac4cd83c90d52257c43a887314a60f6c06a80b1010a1cf413d80e70dc60ca2030c0110db600fc01e895f074a29ac0d386a90ada21d4439805700d2024454d826515062a5425b80ab07820c8a00dc6db002200fc01e895f074a29ac0d386a9141e241c00d899b03da0f24567816b0e7a1cfc37187910e4e373c1ca80ad04f601844688db51c4a2a340f089ba80c300441d28a6b141e266c4af8acf0e7a1b8c6e780ad0e7e1c9c0b5852300c1006e00886db120e00fc01e895f074a29ac0d386a9141e006c46881f115a6294c34983c502de019c5418e2d0e461c943c3878f0dc60d8c1ca8dcf1b6a09fc13d80ad03c22a32033c01114a605bc50783a514d60f14349895f034e207454d8019015636d439787330f0e1c9c1b1881f044609fc033827c8037004436d887510e6) (ReplayFast.packedGroup 6 0xa240178031119100660088018805f19dc4518d43005e069429585150d2615940b8857d007222b46d688b68073023c30986f28063234c33b8571119603241ab88cc805f22640078896804f116463f8be3020a2d0a002c02f000a009c01840338b1a01242c94031819e2c92017c0330141009e01384290009009e214835c8033234400c88a2803f00441548037005e369400f894d004e293a017c037003e37d420e401f80120d6436d8031006e258400c8027005e2a5c3688aa507ba007c3f78b2b1d6a3902018c6db0a322a141ac8011055225840138031018a2a5a018c02700b6006401781a5085a00dc004841d02e21b4436d81c7154a2a5c54e873d0e7e2cac1ee86e30f161fbc20a87f302822424294801f09ca146454281df082e2a3c6da88d31c8235f474289bc803f157c00080610b121934014801f007e1b1432b834d0c1e019a013c031083a016c7208019005e069421683cf02e21b6c75a81c5153a050401382f703be0b94542402796561fbc3a087c5004e138c6dd4031803200bc0718e40805f1b6c4ce400180c20204000802b80ee006a00ecd2f1a120b8c675401599be0b6c68c400180020e5c01b4001803a00441548001005e0204041806100ce005403d401d8102020c030801b00ce0a2c01b4001805600041638031003a3132018c02f032a00dc00881ed06ea03ac00d402b805617f401782c701b60044018819706fa09140614031805617f4000802f06ea0b1c04680db00221eac11e8279006e00c405d81f1024635da018c38b06b231046218c3f172a17ac1678042805717f401782c701b6002400bc383070a065c13c4001806e000405840158b06002434484d10d3e0a9c027803d04760644187400180121a7c004806100ea19a400a80bf005e091c0d982a7000217f4040808300221a2426984d10152005c05c82a9039a01bc2228087011e00aa00bc237046a017402b4015801200bc16380010bfa036c00a8279032e0e140088093006d005605a8009005e091c0d982a7000217f41ba82c7011a036c008823d049a090c00a8ce3048a2ecc0cb8381036a118c0254015849a08f402e833f008215342a7836907460ee45844001805e0dd406d80090002005400b823d00620a9c01c805d067d00c611e805b001200c41998b11161e0cfc0cd87aa806308f40048b151a5a2c5c125833f16fe06643d540178002005402d801700620ccc69e8001002a023400b805b00620ccc5e780db1a5a0dd468b808100c200440878771009a34fa018c017000200540408375011a036c03080111a6e2f1468e8d0b0b9a00c404e8d410e8a12041558d35009b01ec1544017854e000400a802f06ea00240308017007201340328063046201d4333850d00bb1344344404d80020204004801b009a013e030836900ed013634f823a807316142c1854d0a9e0f0c1d183b91625005e04080610022005c119836900ee0f3200bc08100121a1c02e805f048e06cc2d7823506d2091c1ba808d01b6029c00b8207009d005e2228d27178234940788b68802b00bc123808300c217cc03a80b70be6002411e8235046e002c00a8017007206cc03081d700e20e2201cc215006d0006000801d803a08f4327802f0106036c036800900220aa437e838307120d4c2f8819b0cfd007604180b680030344017824706ea023406d805b0022000468e8bc11a0a0ccc018809d1a5a06cc69285cf08c6031c0f9803901821d34211800f1b1a007402680bc818f036c12382c70012004411e8245032e0e04025c09902d10006068802f048e0b1c04680db00b6012c6768bb5066633fc0d98cf5000208f412281970f55012e068802f0102091c1ba805b047e034c087800100960b3c17f87730ede1d2424080c68097342c199804a8003043c01885cf08c607cc180874d001e363400040d386ea02345dd82cf01a50346068837501b6004432780d501ae337467d82d51c99035e041823f016d03560088ce51a0634a41718e4c81a3036c6938cf906ea0344069c0111c9903461678d14805f00bc1ba8011006e03ac154402f805e00da067c10902062c72019c1070065028675f8111021900be004802f024a006a017c0cf005e05ec153800900221894344866706fa14a406880a106ee0f5415440d1802202a62c182a8813f015406e407d813e2f5a017c02f008f00241c1402f819e0a9c040824701060b1c04680db0012004434f86250d12199c294807d03de01fc11d801103de006c030828b00de193c07b82a1005e09e400780a9011e011a03ec06100223a8c09881930552160c065821b0c9e01f2067c0370163018404080830036019c03d828a80b301640588c2b066630ba058c33108f502be05880ae819b0e3471b8c188197017c2fa40c7850e394a05fc6670c4902ee0088afe81731b1415440b78c9e018400880b500fa0aa205ac0110185012e689804b1a2d02c60588cd3066a3332058c337066234c2057cc31183e0ccc61a40a998fe2e840808be280db0184008865f00da0aa4356829c814f036c046812e8147004402a8a94813f2f441988bdc813732dc60d83351959025e5978b4e80b70024008805b00121b7c04b40999b4a00da04bc6db146100ce2148ebf01fe2efa001c003006500fe01f8032812b05f40194029805200ca03ac0750065024615f8032811b0b2c019408b858a)) (q (ReplayFast.packedGroup 4 0x4404c8047006e0a8400f880f006614a403f802b04ee16b2015c15f00b600240158039019900ae001803b00020a6c01085b30022393402d80090d3e0b6411d807d008a193404f40238012008a010c0090042008e04c83848043000c01d80010536014c0308011006e015405580291b4a163c726804701e6007c009c6db0022004c01180a315061a4c1e78020804b39d432680a48007002401d803700060e6434f808500c200942d485d300e5000e001803b06d9000e008809300050096030802a800700ec1ce839900120044042808907060094154860d0c22000a012c009070a060c1c1823d0002016c00882a91c9a160c4f084ff0a16141401280af007e016416e82d7009209842fa80cb006201440218041021600b2012c58300120e140ca8197002e032c01240498136012419b833119dd012661383331849009609580250031010e5c08b8f066a2e1a020cbd317d60cd45f6400781661ebc035841f000d00fe01f80411a720cc461e4041866e0ccc619403f99b2308419a8cce807b002409e8039872e39d43634033802201542134015802a0b541678d008063025c5978b6d066e2cc2001c003073a2752002c12f000a006602a8018803f004400f8aa0805f003c1504019851e230400c88a9005e0064019402f8546234c34981710ade) (q (ReplayFast.packedGroup 3 0x5b4023400380760004001800900220a6c010803501320e140c881970336065401b815f1c9a0054003800f002a00ec0018001053600840048099070a066c0cb8191008e00d42c1806100f2184c0798279098e17d2003c5830006018400380290c9a131c2fa8044801f005c0088e4d0542003c00980ab012a006407b8026802f0044150800f003d005601d80110006000414d8021006e393400483dd007a0a840078099070a066c0c88047006a160c030868902c6190c2fa80170c2201ec00a801c8043004401780210022008c0f78037000600244f5833901d60f5c0124023804600241ee80030076000414d80ad00b6) (ReplayFast.packedGroup 2 0x600ec0004003800e000c004800504e21982002c0070cc2006c00185d70076022c003800900c20f7403b85ed001e1a2c30a800b001a01a401b83d707aa03ec002400f84de000a003c0110552000c048839f1b4a000c13380468007006c01d80030132))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20441 : (runProg 6 (evenMask 217) (s20441,get4 s20441 0) p20441).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2220 := (m.upC 42 0 [46, 58] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3159 := (m.upC 61 0 [60, 63, 57] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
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
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 39] [40] 0 0 (by decide))
  have Z6233 := (m.poolC false [15, 17] [40] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6235 := (m.poolC false [15, 17] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6377 := (m.poolC false [18, 39] [40] 0 0 (by decide))
  have Z6425 := (m.poolC false [20, 39] [40] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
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
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  intro h16 h30 h62 h64 h78 h87 h92 h94 h96 h104 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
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
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s20441 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3793,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5529 u87 87) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1775,Z7148,Z1775,Z1775⟩,(R Z2649 u56 56)⟩,⟨⟨Z176,(R Z4640 u124 124),Z176,Z176⟩,⟨Z1056,(R Z5755 u96 96),Z1056,Z1056⟩,⟨(R Z1995 u104 104),(R Z7338 u16 16),(R Z1995 u104 104),(R Z1995 u104 104)⟩,Z2982⟩,⟨⟨Z356,(R Z5013 u96 96),Z356,Z356⟩,⟨(R Z1227 u56 56),Z6332,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R u107 Z2230 107),Z7564,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3357⟩,⟨⟨(R u107 Z557 107),(R Z5234 u87 87),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R u92 Z1460 92) u96 96),Z6884,(R (R u92 Z1460 92) u96 96),(R (R u92 Z1460 92) u96 96)⟩,(R u109 (R u107 Z2419 107) 109),Z3563⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3861,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z934,(R (R Z5574 u87 87) u124 124),Z934,Z934⟩,⟨Z1833,Z7198,Z1833,Z1833⟩,(R u113 Z2714 113)⟩,⟨⟨(R u1 Z213 1),(R Z4757 u78 78),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1101,(R (R Z5780 u96 96) u124 124),Z1101,Z1101⟩,⟨Z2050,(R (R Z7384 u16 16) u104 104),Z2050,Z2050⟩,(R u64 Z3063 64)⟩,⟨⟨Z382,(R Z5065 u78 78),Z382,Z382⟩,⟨Z1281,(R Z6732 u16 16),Z1281,Z1281⟩,⟨(R u43 Z2251 43),Z7663,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3418⟩,⟨⟨(R u92 Z611 92),(R Z5289 u124 124),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1507,(R (R Z6926 u16 16) u104 104),Z1507,Z1507⟩,(R u49 Z2502 49),Z3618⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4152 u78 78) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z992,(R Z5644 u124 124),Z992,Z992⟩,⟨(R Z1884 u104 104),(R Z7294 u16 16),(R Z1884 u104 104),(R Z1884 u104 104)⟩,Z2807⟩,⟨⟨Z272,(R Z4839 u96 96),Z272,Z272⟩,⟨(R u94 Z1135 94),(R Z5867 u124 124),(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7423,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u64 Z3220 64)⟩,⟨⟨Z459,(R (R Z5109 u78 78) u87 87),Z459,Z459⟩,⟨(R u92 Z1337 92),(R Z6771 u16 16),(R u92 Z1337 92),(R u92 Z1337 92)⟩,(R u45 Z2312 45),Z3464⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z5394 u124 124),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1581,Z6977,Z1581,Z1581⟩,(R u49 Z2525 49),Z3682⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4544 u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u92 Z1023 92),(R Z5706 u124 124),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1955,(R Z7316 u16 16),Z1955,Z1955⟩,(R (R u120 (R Z2892 u104 104) 120) u128 128)⟩,⟨⟨Z310,(R Z4902 u124 124),Z310,Z310⟩,⟨Z1160,(R Z6236 u16 16),Z1160,Z1160⟩,⟨(R u43 Z2210 43),Z7504,(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R u64 Z3283 64)⟩,⟨⟨(R Z508 u78 78),(R (R (R Z5154 u78 78) u96 96) u124 124),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1383 u28 28),Z6810,(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R u45 Z2333 45),Z3521⟩,⟨⟨Z776,(R Z5465 u96 96),Z776,Z776⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),(R Z7061 u16 16),(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,(R u113 Z2557 113),Z3724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3800,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z920,(R (R Z5543 u87 87) u96 96),Z920,Z920⟩,⟨Z1780,(R Z7174 u16 16),Z1780,Z1780⟩,(R Z2654 u56 56)⟩,⟨⟨Z184,(R Z4697 u124 124),Z184,Z184⟩,⟨Z1065,(R Z5761 u96 96),Z1065,Z1065⟩,⟨Z2017,(R Z7346 u16 16),Z2017,Z2017⟩,(R (R Z2995 u124 124) u126 126)⟩,⟨⟨Z363,(R (R Z5018 u96 96) u124 124),Z363,Z363⟩,⟨(R (R Z1248 u87 87) u96 96),Z6464,(R (R Z1248 u87 87) u96 96),(R (R Z1248 u87 87) u96 96)⟩,⟨(R u107 Z2239 107),Z7576,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3380⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z5248 u96 96),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R (R (R u92 Z1465 92) u96 96) u124 124),Z6893,(R (R (R u92 Z1465 92) u96 96) u124 124),(R (R (R u92 Z1465 92) u96 96) u124 124)⟩,(R Z2457 u16 16),Z3574⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3873,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z954,(R Z5609 u96 96),Z954,Z954⟩,⟨Z1850,Z7225,Z1850,Z1850⟩,Z2731⟩,⟨⟨(R u65 Z232 65),(R Z4774 u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1108,(R Z5808 u124 124),Z1108,Z1108⟩,⟨Z2056,(R Z7393 u16 16),Z2056,Z2056⟩,(R u62 (R u45 Z3115 45) 62)⟩,⟨⟨Z391,(R (R Z5070 u78 78) u124 124),Z391,Z391⟩,⟨Z1302,(R Z6742 u104 104),Z1302,Z1302⟩,⟨(R u107 Z2272 107),(R Z7675 u104 104),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3436⟩,⟨⟨(R u45 Z634 45),(R Z5311 u124 124),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R (R u94 (R Z1568 u78 78) 94) u96 96) u126 126),Z6933,(R (R (R u94 (R Z1568 u78 78) 94) u96 96) u126 126),(R (R (R u94 (R Z1568 u78 78) 94) u96 96) u126 126)⟩,(R u113 Z2508 113),Z3635⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4216 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z999,(R Z5660 u124 124),Z999,Z999⟩,⟨(R Z1889 u104 104),(R Z7300 u16 16),(R Z1889 u104 104),(R Z1889 u104 104)⟩,(R u120 Z2818 120)⟩,⟨⟨Z285,(R Z4859 u96 96),Z285,Z285⟩,⟨Z1140,Z5984,Z1140,Z1140⟩,⟨Z2176,Z7430,Z2176,Z2176⟩,(R Z3261 u128 128)⟩,⟨⟨Z471,(R Z5126 u78 78),Z471,Z471⟩,⟨(R u94 (R u92 Z1346 92) 94),(R Z6777 u16 16),(R u94 (R u92 Z1346 92) 94),(R u94 (R u92 Z1346 92) 94)⟩,(R u109 Z2316 109),Z3491⟩,⟨⟨(R Z747 u16 16),(R Z5416 u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1586,Z7012,Z1586,Z1586⟩,(R u49 Z2529 49),Z3688⟩⟩,⟨⟨⟨Z148,(R Z4565 u96 96),Z148,Z148⟩,⟨Z1027,(R Z5711 u96 96),Z1027,Z1027⟩,⟨Z1964,(R Z7321 u16 16),Z1964,Z1964⟩,(R u113 Z2924 113)⟩,⟨⟨Z328,(R Z4934 u124 124),Z328,Z328⟩,⟨Z1164,(R Z6246 u16 16),Z1164,Z1164⟩,⟨(R u43 Z2216 43),Z7508,(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3320⟩,⟨⟨(R u43 Z516 43),(R (R Z5169 u78 78) u124 124),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u92 Z1391 92),Z6824,(R u92 Z1391 92),(R u92 Z1391 92)⟩,(R u62 (R u45 Z2337 45) 62),Z3536⟩,⟨⟨Z821,(R (R Z5470 u96 96) u124 124),Z821,Z821⟩,⟨(R u113 (R u65 Z1720 65) 113),Z7068,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u49 Z2577 49),Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3817,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z926,(R (R (R Z5548 u87 87) u96 96) u124 124),Z926,Z926⟩,⟨(R u43 Z1789 43),(R Z7181 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u120 Z2667 120)⟩,⟨⟨Z188,Z4708,Z188,Z188⟩,⟨(R Z1089 u87 87),(R Z5767 u96 96),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z2022,(R Z7351 u16 16),Z2022,Z2022⟩,Z2999⟩,⟨⟨Z372,(R Z5039 u124 124),Z372,Z372⟩,⟨Z1266,Z6516,Z1266,Z1266⟩,⟨(R u43 Z2243 43),Z7608,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3393⟩,⟨⟨(R u92 Z594 92),Z5267,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R Z1488 u30 30),(R Z6911 u104 104),(R Z1488 u30 30),(R Z1488 u30 30)⟩,(R Z2484 u128 128),Z3591⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3881,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z972,(R (R Z5614 u96 96) u124 124),Z972,Z972⟩,⟨Z1859,Z7240,Z1859,Z1859⟩,(R u120 Z2763 120)⟩,⟨⟨Z251,Z4805,Z251,Z251⟩,⟨(R u94 Z1123 94),(R Z5829 u124 124),(R u94 Z1123 94),(R u94 Z1123 94)⟩,⟨Z2064,(R Z7405 u104 104),Z2064,Z2064⟩,(R u109 Z3147 109)⟩,⟨⟨(R Z403 u104 104),(R (R Z5085 u78 78) u124 124),(R Z403 u104 104),(R Z403 u104 104)⟩,⟨Z1315,Z6753,Z1315,Z1315⟩,⟨(R Z2294 u124 124),Z7710,(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3452⟩,⟨⟨(R u109 Z663 109),(R Z5342 u96 96),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1572,Z6944,Z1572,Z1572⟩,(R u113 Z2513 113),Z3649⟩⟩,⟨⟨⟨Z88,Z4338,Z88,Z88⟩,⟨Z1008,(R Z5666 u96 96),Z1008,Z1008⟩,⟨(R u109 Z1924 109),(R Z7304 u16 16),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u120 Z2870 120)⟩,⟨⟨Z296,(R Z4863 u96 96),Z296,Z296⟩,⟨Z1150,(R Z6037 u16 16),Z1150,Z1150⟩,⟨Z2197,Z7464,Z2197,Z2197⟩,(R u64 (R u62 Z3267 62) 64)⟩,⟨⟨Z478,(R (R Z5135 u78 78) u124 124),Z478,Z478⟩,⟨(R u94 Z1350 94),(R Z6787 u104 104),(R u94 Z1350 94),(R u94 Z1350 94)⟩,(R u109 Z2323 109),Z3498⟩,⟨⟨Z752,Z5432,Z752,Z752⟩,⟨Z1592,(R Z7037 u16 16),Z1592,Z1592⟩,(R u113 Z2549 113),Z3710⟩⟩,⟨⟨⟨Z161,(R Z4569 u96 96),Z161,Z161⟩,⟨Z1031,(R Z5722 u124 124),Z1031,Z1031⟩,⟨Z1979,(R Z7327 u16 16),Z1979,Z1979⟩,Z2946⟩,⟨⟨(R Z347 u87 87),(R (R Z4969 u87 87) u96 96),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1201,(R Z6262 u16 16),Z1201,Z1201⟩,⟨(R u43 Z2221 43),Z7542,(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z3326⟩,⟨⟨(R u43 Z531 43),(R (R Z5184 u78 78) u124 124),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u92 Z1395 92),Z6860,(R u92 Z1395 92),(R u92 Z1395 92)⟩,(R u109 Z2357 109),Z3546⟩,⟨⟨(R (R Z829 u78 78) u96 96),(R Z5496 u124 124),(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨Z1754,Z7091,Z1754,Z1754⟩,(R u113 Z2604 113),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3847,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z930,(R (R Z5563 u87 87) u124 124),Z930,Z930⟩,⟨(R u107 Z1818 107),(R Z7186 u16 16),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u49 Z2682 49)⟩,⟨⟨Z194,(R Z4741 u96 96),Z194,Z194⟩,⟨Z1095,(R Z5773 u96 96),Z1095,Z1095⟩,⟨(R Z2043 u104 104),(R (R Z7377 u16 16) u104 104),(R Z2043 u104 104),(R Z2043 u104 104)⟩,(R u107 Z3041 107)⟩,⟨⟨(R Z378 u16 16),(R Z5055 u124 124),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1276,Z6713,Z1276,Z1276⟩,⟨(R u43 Z2247 43),Z7630,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3399⟩,⟨⟨Z606,(R Z5271 u96 96),Z606,Z606⟩,⟨(R u94 Z1494 94),(R Z6919 u16 16),(R u94 Z1494 94),(R u94 Z1494 94)⟩,(R u49 Z2491 49),Z3614⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4084 u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z986,(R Z5622 u124 124),Z986,Z986⟩,⟨Z1873,Z7276,Z1873,Z1873⟩,(R u120 Z2776 120)⟩,⟨⟨Z263,(R (R Z4823 u87 87) u124 124),Z263,Z263⟩,⟨Z1128,(R Z5844 u124 124),Z1128,Z1128⟩,⟨(R u45 (R u43 Z2114 43) 45),Z7411,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R u64 (R u62 Z3169 62) 64)⟩,⟨⟨Z429,(R (R Z5103 u78 78) u87 87),Z429,Z429⟩,⟨(R (R Z1330 u28 28) u30 30),(R Z6765 u16 16),(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨(R u45 Z2306 45),Z7728,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3458⟩,⟨⟨(R Z693 u16 16),(R Z5373 u96 96),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1576,Z6963,Z1576,Z1576⟩,(R u113 Z2521 113),Z3671⟩⟩,⟨⟨⟨Z113,(R (R Z4412 u87 87) u124 124),Z113,Z113⟩,⟨Z1018,(R Z5684 u124 124),Z1018,Z1018⟩,⟨Z1943,(R Z7309 u16 16),Z1943,Z1943⟩,(R (R u120 Z2888 120) u128 128)⟩,⟨⟨Z300,(R Z4880 u124 124),Z300,Z300⟩,⟨Z1154,(R Z6209 u104 104),Z1154,Z1154⟩,⟨Z2203,Z7484,Z2203,Z2203⟩,(R u64 Z3274 64)⟩,⟨⟨Z500,(R (R Z5149 u78 78) u96 96),Z500,Z500⟩,⟨Z1360,(R Z6800 u104 104),Z1360,Z1360⟩,(R u109 Z2328 109),Z3506⟩,⟨⟨Z772,(R Z5451 u124 124),Z772,Z772⟩,⟨Z1617,(R Z7055 u16 16),Z1617,Z1617⟩,(R u113 Z2553 113),Z3716⟩⟩,⟨⟨⟨Z165,(R (R Z4580 u96 96) u124 124),Z165,Z165⟩,⟨Z1038,(R Z5744 u124 124),Z1038,Z1038⟩,⟨(R Z1990 u104 104),(R Z7332 u16 16),(R Z1990 u104 104),(R Z1990 u104 104)⟩,(R u62 Z2959 62)⟩,⟨⟨(R Z351 u87 87),(R Z4999 u124 124),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1207,(R Z6286 u16 16),Z1207,Z1207⟩,⟨(R u107 Z2226 107),(R Z7552 u104 104),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3339⟩,⟨⟨(R u107 Z547 107),(R Z5223 u87 87),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u92 Z1441 92),(R Z6870 u104 104),(R u92 Z1441 92),(R u92 Z1441 92)⟩,(R u45 (R u43 Z2393 43) 45),Z3557⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5518 u87 87) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1769,(R Z7112 u104 104),Z1769,Z1769⟩,(R u113 Z2616 113),Z3769⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3794,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z906,(R (R Z5532 u87 87) u96 96),Z906,Z906⟩,⟨Z1776,Z7150,Z1776,Z1776⟩,(R Z2650 u56 56)⟩,⟨⟨Z178,(R Z4664 u124 124),Z178,Z178⟩,⟨Z1057,(R Z5756 u96 96),Z1057,Z1057⟩,⟨Z1997,(R Z7339 u16 16),Z1997,Z1997⟩,Z2992⟩,⟨⟨Z357,(R Z5014 u96 96),Z357,Z357⟩,⟨(R u120 Z1240 120),Z6354,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R u107 Z2232 107),(R Z7572 u104 104),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3372⟩,⟨⟨Z565,(R Z5237 u96 96),Z565,Z565⟩,⟨(R (R (R u92 Z1461 92) u96 96) u124 124),(R Z6885 u16 16),(R (R (R u92 Z1461 92) u96 96) u124 124),(R (R (R u92 Z1461 92) u96 96) u124 124)⟩,(R u109 (R u107 Z2420 107) 109),Z3564⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3862,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z936,(R (R Z5578 u87 87) u124 124),Z936,Z936⟩,⟨Z1837,Z7203,Z1837,Z1837⟩,(R u113 Z2718 113)⟩,⟨⟨(R u65 Z221 65),(R (R Z4758 u78 78) u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1102,(R Z5782 u96 96),Z1102,Z1102⟩,⟨Z2051,(R (R Z7385 u16 16) u104 104),Z2051,Z2051⟩,(R Z3076 u28 28)⟩,⟨⟨Z384,(R Z5066 u78 78),Z384,Z384⟩,⟨Z1287,Z6735,Z1287,Z1287⟩,⟨(R u43 Z2252 43),Z7665,(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3432⟩,⟨⟨Z613,(R Z5295 u124 124),Z613,Z613⟩,⟨Z1518,(R Z6927 u16 16),Z1518,Z1518⟩,(R u49 Z2505 49),Z3620⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4170 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z993,Z5646,Z993,Z993⟩,⟨(R Z1885 u104 104),(R Z7295 u16 16),(R Z1885 u104 104),(R Z1885 u104 104)⟩,(R Z2810 u56 56)⟩,⟨⟨Z273,(R Z4846 u124 124),Z273,Z273⟩,⟨(R u94 Z1136 94),Z5953,(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7426,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3255⟩,⟨⟨Z460,(R (R (R Z5112 u78 78) u87 87) u124 124),Z460,Z460⟩,⟨(R u94 Z1338 94),(R (R Z6773 u16 16) u104 104),(R u94 Z1338 94),(R u94 Z1338 94)⟩,(R u109 Z2313 109),Z3467⟩,⟨⟨Z724,(R Z5405 u124 124),Z724,Z724⟩,⟨Z1582,Z6978,Z1582,Z1582⟩,(R u49 Z2526 49),Z3683⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4556 u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u92 Z1024 92),(R Z5708 u96 96),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1956,(R Z7317 u16 16),Z1956,Z1956⟩,Z2893⟩,⟨⟨Z320,(R (R Z4911 u78 78) u96 96),Z320,Z320⟩,⟨Z1161,(R Z6238 u16 16),Z1161,Z1161⟩,⟨(R u43 Z2212 43),Z7505,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3317⟩,⟨⟨(R Z510 u78 78),(R (R Z5156 u78 78) u96 96),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1385 u28 28),(R Z6812 u104 104),(R Z1385 u28 28),(R Z1385 u28 28)⟩,(R u45 Z2334 45),Z3524⟩,⟨⟨Z808,(R Z5466 u96 96),Z808,Z808⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z7062 u16 16) u104 104),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2558 113),Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3810,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z921,(R (R Z5544 u87 87) u96 96),Z921,Z921⟩,⟨Z1781,(R Z7175 u16 16),Z1781,Z1781⟩,(R u120 Z2660 120)⟩,⟨⟨Z185,(R Z4698 u124 124),Z185,Z185⟩,⟨Z1067,(R Z5762 u96 96),Z1067,Z1067⟩,⟨Z2018,(R (R Z7347 u16 16) u104 104),Z2018,Z2018⟩,(R Z2996 u124 124)⟩,⟨⟨Z365,(R Z5020 u96 96),Z365,Z365⟩,⟨Z1254,Z6474,Z1254,Z1254⟩,⟨(R u107 Z2240 107),Z7583,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3388⟩,⟨⟨(R Z589 u28 28),(R Z5255 u124 124),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1466,(R Z6895 u104 104),Z1466,Z1466⟩,Z2474,Z3575⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3874,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z958,(R Z5610 u96 96),Z958,Z958⟩,⟨Z1853,Z7227,Z1853,Z1853⟩,Z2734⟩,⟨⟨(R u65 Z233 65),(R Z4781 u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1111,(R Z5815 u124 124),Z1111,Z1111⟩,⟨Z2058,Z7399,Z2058,Z2058⟩,(R u45 Z3121 45)⟩,⟨⟨Z400,(R Z5072 u78 78),Z400,Z400⟩,⟨Z1304,Z6745,Z1304,Z1304⟩,⟨(R u107 Z2273 107),(R Z7676 u104 104),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3437⟩,⟨⟨(R u109 Z657 109),(R Z5317 u96 96),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R (R u94 (R Z1569 u78 78) 94) u96 96) u126 126),Z6934,(R (R (R u94 (R Z1569 u78 78) 94) u96 96) u126 126),(R (R (R u94 (R Z1569 u78 78) 94) u96 96) u126 126)⟩,(R u113 Z2509 113),Z3637⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4244 u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1001,(R Z5663 u96 96),Z1001,Z1001⟩,⟨Z1890,(R (R Z7301 u16 16) u104 104),Z1890,Z1890⟩,(R u120 Z2819 120)⟩,⟨⟨Z289,(R Z4860 u96 96),Z289,Z289⟩,⟨(R u94 Z1141 94),(R Z6006 u104 104),(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨Z2177,Z7432,Z2177,Z2177⟩,(R Z3262 u128 128)⟩,⟨⟨Z472,(R Z5127 u78 78),Z472,Z472⟩,⟨(R u92 Z1347 92),Z6779,(R u92 Z1347 92),(R u92 Z1347 92)⟩,(R u109 Z2317 109),Z3493⟩,⟨⟨(R Z748 u16 16),(R Z5418 u87 87),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1587,(R Z7016 u104 104),Z1587,Z1587⟩,(R u49 Z2530 49),Z3691⟩⟩,⟨⟨⟨Z158,(R Z4566 u96 96),Z158,Z158⟩,⟨Z1028,(R Z5712 u96 96),Z1028,Z1028⟩,⟨Z1965,(R Z7324 u16 16),Z1965,Z1965⟩,(R u113 Z2928 113)⟩,⟨⟨Z331,(R Z4942 u96 96),Z331,Z331⟩,⟨Z1168,(R Z6248 u16 16),Z1168,Z1168⟩,⟨(R u43 Z2217 43),Z7510,(R u43 Z2217 43),(R u43 Z2217 43)⟩,Z3322⟩,⟨⟨(R u43 Z519 43),(R Z5172 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u92 Z1392 92),(R Z6833 u104 104),(R u92 Z1392 92),(R u92 Z1392 92)⟩,(R u45 Z2338 45),Z3538⟩,⟨⟨(R (R Z824 u78 78) u96 96),(R Z5472 u96 96),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z7071,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u49 Z2579 49),Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3823,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z927,(R (R Z5550 u87 87) u96 96),Z927,Z927⟩,⟨(R u43 Z1793 43),(R (R Z7182 u16 16) u104 104),(R u43 Z1793 43),(R u43 Z1793 43)⟩,(R u120 Z2673 120)⟩,⟨⟨Z189,(R Z4726 u124 124),Z189,Z189⟩,⟨(R Z1091 u87 87),(R Z5768 u96 96),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2035,(R Z7370 u16 16),Z2035,Z2035⟩,(R u43 Z3009 43)⟩,⟨⟨(R Z374 u16 16),Z5042,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1267,Z6612,Z1267,Z1267⟩,⟨(R u43 Z2244 43),Z7613,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3394⟩,⟨⟨(R u92 Z597 92),(R Z5268 u96 96),(R u92 Z597 92),(R u92 Z597 92)⟩,⟨(R Z1489 u30 30),Z6915,(R Z1489 u30 30),(R Z1489 u30 30)⟩,(R (R Z2485 u104 104) u128 128),Z3593⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4012 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z983 u87 87),(R Z5616 u96 96),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1862,Z7244,Z1862,Z1862⟩,(R u120 Z2764 120)⟩,⟨⟨Z258,(R Z4810 u124 124),Z258,Z258⟩,⟨Z1124,Z5831,Z1124,Z1124⟩,⟨Z2067,Z7406,Z2067,Z2067⟩,(R u109 Z3150 109)⟩,⟨⟨(R Z404 u104 104),(R (R Z5092 u78 78) u96 96),(R Z404 u104 104),(R Z404 u104 104)⟩,⟨Z1316,(R Z6758 u104 104),Z1316,Z1316⟩,⟨(R u45 Z2300 45),Z7716,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3454⟩,⟨⟨(R u109 Z664 109),Z5344,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1573,Z6947,Z1573,Z1573⟩,(R u113 Z2515 113),Z3653⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4360 u124 124),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1014 u28 28),(R Z5667 u96 96),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨(R u109 Z1925 109),(R Z7305 u16 16),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u120 Z2873 120)⟩,⟨⟨(R Z297 u78 78),(R (R Z4865 u96 96) u124 124),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1151,(R Z6108 u16 16),Z1151,Z1151⟩,⟨Z2200,Z7466,Z2200,Z2200⟩,(R u64 (R u62 Z3268 62) 64)⟩,⟨⟨Z483,(R (R Z5138 u78 78) u96 96),Z483,Z483⟩,⟨(R u94 Z1351 94),Z6788,(R u94 Z1351 94),(R u94 Z1351 94)⟩,(R u109 Z2325 109),Z3500⟩,⟨⟨Z755,(R Z5433 u96 96),Z755,Z755⟩,⟨Z1610,Z7038,Z1610,Z1610⟩,(R u113 Z2550 113),Z3712⟩⟩,⟨⟨⟨Z162,(R Z4570 u96 96),Z162,Z162⟩,⟨(R u92 Z1032 92),(R Z5729 u124 124),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z1986,(R Z7328 u16 16),Z1986,Z1986⟩,(R u62 Z2952 62)⟩,⟨⟨Z348,(R (R Z4976 u87 87) u124 124),Z348,Z348⟩,⟨Z1203,(R Z6264 u16 16),Z1203,Z1203⟩,⟨(R u43 Z2223 43),Z7544,(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3327⟩,⟨⟨(R u43 Z532 43),(R (R Z5191 u78 78) u124 124),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1397,(R Z6863 u104 104),Z1397,Z1397⟩,(R u109 Z2360 109),Z3547⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5500 u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1755,Z7092,Z1755,Z1755⟩,(R u113 Z2605 113),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3854,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z931,(R Z5567 u87 87),Z931,Z931⟩,⟨(R u107 Z1819 107),Z7188,(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u49 Z2688 49)⟩,⟨⟨(R u1 Z195 1),(R Z4748 u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1096,(R Z5774 u96 96),Z1096,Z1096⟩,⟨(R Z2044 u104 104),(R Z7379 u16 16),(R Z2044 u104 104),(R Z2044 u104 104)⟩,(R u107 Z3042 107)⟩,⟨⟨(R Z379 u16 16),(R Z5061 u78 78),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1278,(R Z6715 u16 16),Z1278,Z1278⟩,⟨(R u43 Z2248 43),Z7635,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3401⟩,⟨⟨(R u92 Z607 92),(R Z5272 u96 96),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R u94 Z1495 94),(R Z6920 u16 16),(R u94 Z1495 94),(R u94 Z1495 94)⟩,(R u49 Z2492 49),Z3615⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4110 u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z988 u87 87),(R Z5629 u124 124),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1877,(R Z7281 u104 104),Z1877,Z1877⟩,(R Z2785 u126 126)⟩,⟨⟨Z267,(R Z4828 u96 96),Z267,Z267⟩,⟨(R u94 Z1129 94),(R Z5851 u124 124),(R u94 Z1129 94),(R u94 Z1129 94)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z7415,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u62 (R Z3183 u30 30) 62)⟩,⟨⟨(R u65 Z437 65),(R (R Z5104 u78 78) u87 87),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1333 u28 28) u30 30),(R Z6766 u16 16),(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,⟨(R u45 Z2308 45),(R Z7821 u104 104),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3460⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z5377 u96 96),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1577,Z6966,Z1577,Z1577⟩,Z2522,Z3672⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4504 u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u92 Z1020 92),(R Z5690 u124 124),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1944,(R Z7312 u16 16),Z1944,Z1944⟩,(R u120 (R Z2889 u104 104) 120)⟩,⟨⟨Z306,(R Z4886 u124 124),Z306,Z306⟩,⟨Z1155,(R Z6233 u16 16),Z1155,Z1155⟩,⟨Z2204,Z7494,Z2204,Z2204⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨Z501,(R (R Z5150 u78 78) u96 96),Z501,Z501⟩,⟨Z1371,Z6801,Z1371,Z1371⟩,(R u45 Z2330 45),Z3512⟩,⟨⟨Z773,(R Z5454 u96 96),Z773,Z773⟩,⟨(R (R Z1619 u87 87) u96 96),(R Z7056 u16 16),(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,(R u113 Z2554 113),Z3718⟩⟩,⟨⟨⟨Z172,(R Z4586 u96 96),Z172,Z172⟩,⟨Z1042,(R Z5751 u124 124),Z1042,Z1042⟩,⟨(R Z1991 u104 104),(R Z7335 u16 16),(R Z1991 u104 104),(R Z1991 u104 104)⟩,Z2962⟩,⟨⟨(R Z352 u87 87),(R Z5002 u96 96),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1209,(R Z6288 u16 16),Z1209,Z1209⟩,⟨(R u107 Z2227 107),(R Z7554 u104 104),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3347⟩,⟨⟨(R u107 Z548 107),(R Z5224 u87 87),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u92 Z1442 92),(R Z6871 u104 104),(R u92 Z1442 92),(R u92 Z1442 92)⟩,(R u45 (R u43 Z2394 43) 45),Z3559⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5520 u87 87),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1771,Z7145,Z1771,Z1771⟩,(R u113 Z2617 113),Z3771⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3795,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z907,(R (R Z5539 u87 87) u124 124),Z907,Z907⟩,⟨Z1778,(R Z7161 u104 104),Z1778,Z1778⟩,(R Z2651 u56 56)⟩,⟨⟨Z179,(R Z4682 u124 124),Z179,Z179⟩,⟨Z1063,(R (R Z5758 u96 96) u124 124),Z1063,Z1063⟩,⟨Z2003,(R Z7340 u16 16),Z2003,Z2003⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨Z359,(R Z5015 u96 96),Z359,Z359⟩,⟨(R u120 Z1243 120),(R Z6377 u104 104),(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨(R u107 Z2233 107),Z7573,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3375⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z5244 u124 124),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R (R (R u92 Z1462 92) u96 96) u124 124),Z6889,(R (R (R u92 Z1462 92) u96 96) u124 124),(R (R (R u92 Z1462 92) u96 96) u124 124)⟩,(R u109 (R u107 Z2421 107) 109),Z3569⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3866,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z941,(R (R Z5585 u87 87) u124 124),Z941,Z941⟩,⟨Z1841,Z7204,Z1841,Z1841⟩,(R u113 Z2719 113)⟩,⟨⟨(R u65 Z226 65),(R Z4761 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1105,(R (R Z5787 u96 96) u124 124),Z1105,Z1105⟩,⟨Z2053,(R (R Z7386 u16 16) u104 104),Z2053,Z2053⟩,Z3105⟩,⟨⟨Z385,(R Z5067 u78 78),Z385,Z385⟩,⟨Z1293,Z6736,Z1293,Z1293⟩,⟨(R u107 Z2269 107),Z7668,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3433⟩,⟨⟨(R u45 Z622 45),(R Z5300 u124 124),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u94 Z1550 94),(R Z6928 u16 16),(R u94 Z1550 94),(R u94 Z1550 94)⟩,(R u113 Z2506 113),Z3632⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4180 u78 78) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z995,(R Z5651 u124 124),Z995,Z995⟩,⟨(R Z1886 u104 104),(R Z7296 u16 16),(R Z1886 u104 104),(R Z1886 u104 104)⟩,(R u120 Z2815 120)⟩,⟨⟨Z276,(R Z4849 u96 96),Z276,Z276⟩,⟨(R u94 Z1138 94),Z5972,(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨Z2155,(R Z7428 u104 104),Z2155,Z2155⟩,(R Z3258 u128 128)⟩,⟨⟨Z463,(R (R Z5117 u78 78) u96 96),Z463,Z463⟩,⟨(R u94 (R u92 Z1344 92) 94),(R Z6775 u16 16),(R u94 (R u92 Z1344 92) 94),(R u94 (R u92 Z1344 92) 94)⟩,(R u109 Z2314 109),Z3488⟩,⟨⟨Z741,(R Z5409 u124 124),Z741,Z741⟩,⟨Z1583,Z6987,Z1583,Z1583⟩,(R u49 Z2527 49),Z3684⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4560 u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1025,(R Z5709 u96 96),Z1025,Z1025⟩,⟨Z1959,(R Z7318 u16 16),Z1959,Z1959⟩,(R u49 Z2902 49)⟩,⟨⟨Z321,(R (R Z4918 u78 78) u124 124),Z321,Z321⟩,⟨Z1162,(R Z6240 u16 16),Z1162,Z1162⟩,⟨(R u43 Z2213 43),(R Z7506 u104 104),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3318⟩,⟨⟨(R Z511 u78 78),(R Z5158 u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u92 Z1387 92),Z6815,(R u92 Z1387 92),(R u92 Z1387 92)⟩,(R u62 (R u45 Z2335 45) 62),Z3525⟩,⟨⟨Z810,(R Z5467 u96 96),Z810,Z810⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z7064 u16 16),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,Z2575,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3813,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z922,(R (R Z5545 u87 87) u96 96),Z922,Z922⟩,⟨Z1782,(R Z7176 u16 16),Z1782,Z1782⟩,(R u120 Z2661 120)⟩,⟨⟨Z186,(R Z4699 u124 124),Z186,Z186⟩,⟨Z1068,(R Z5763 u96 96),Z1068,Z1068⟩,⟨Z2020,(R Z7349 u16 16),Z2020,Z2020⟩,(R Z2997 u126 126)⟩,⟨⟨Z366,(R Z5026 u124 124),Z366,Z366⟩,⟨Z1255,Z6476,Z1255,Z1255⟩,⟨(R u107 Z2241 107),Z7586,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3390⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z5258 u96 96),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1477,Z6897,Z1477,Z1477⟩,(R (R Z2482 u104 104) u128 128),Z3578⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3875,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z959,(R Z5611 u96 96),Z959,Z959⟩,⟨Z1856,Z7230,Z1856,Z1856⟩,(R u62 Z2754 62)⟩,⟨⟨Z247,(R Z4789 u96 96),Z247,Z247⟩,⟨Z1114,(R Z5820 u124 124),Z1114,Z1114⟩,⟨Z2060,Z7400,Z2060,Z2060⟩,(R u109 Z3143 109)⟩,⟨⟨(R Z401 u104 104),(R (R Z5074 u78 78) u87 87),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1305,(R Z6748 u16 16),Z1305,Z1305⟩,⟨(R u107 Z2275 107),Z7680,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3439⟩,⟨⟨(R u109 Z659 109),(R Z5324 u124 124),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R u94 (R Z1570 u78 78) 94) u126 126),Z6938,(R (R u94 (R Z1570 u78 78) 94) u126 126),(R (R u94 (R Z1570 u78 78) 94) u126 126)⟩,(R u113 Z2511 113),Z3639⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4276 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1002,(R Z5664 u96 96),Z1002,Z1002⟩,⟨(R u45 Z1892 45),(R Z7302 u16 16),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u120 Z2821 120)⟩,⟨⟨(R Z294 u78 78),(R Z4861 u96 96),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1144,(R Z6008 u104 104),Z1144,Z1144⟩,⟨Z2178,Z7436,Z2178,Z2178⟩,Z3263⟩,⟨⟨Z474,(R (R Z5128 u78 78) u96 96),Z474,Z474⟩,⟨(R u92 Z1348 92),Z6781,(R u92 Z1348 92),(R u92 Z1348 92)⟩,(R u109 Z2320 109),Z3495⟩,⟨⟨(R Z749 u16 16),(R Z5423 u87 87),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1588,(R Z7022 u104 104),Z1588,Z1588⟩,(R u49 Z2531 49),Z3707⟩⟩,⟨⟨⟨Z159,(R Z4567 u96 96),Z159,Z159⟩,⟨(R u92 Z1029 92),(R (R Z5714 u96 96) u124 124),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1967,(R Z7325 u16 16),Z1967,Z1967⟩,(R u113 Z2934 113)⟩,⟨⟨Z335,(R Z4956 u96 96),Z335,Z335⟩,⟨Z1169,(R Z6250 u16 16),Z1169,Z1169⟩,⟨(R u43 Z2218 43),Z7517,(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z3324⟩,⟨⟨(R u43 Z521 43),(R (R Z5175 u78 78) u124 124),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u92 Z1393 92),Z6837,(R u92 Z1393 92),(R u92 Z1393 92)⟩,(R u62 (R u45 Z2339 45) 62),Z3539⟩,⟨⟨(R (R Z826 u78 78) u96 96),(R Z5478 u124 124),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨Z1731,Z7080,Z1731,Z1731⟩,(R u113 Z2602 113),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3825,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z928,(R Z5551 u87 87),Z928,Z928⟩,⟨Z1807,(R Z7184 u16 16),Z1807,Z1807⟩,(R Z2678 u124 124)⟩,⟨⟨Z190,(R Z4728 u124 124),Z190,Z190⟩,⟨Z1093,(R Z5769 u96 96),Z1093,Z1093⟩,⟨Z2038,(R (R Z7371 u16 16) u104 104),Z2038,Z2038⟩,(R u43 Z3015 43)⟩,⟨⟨(R Z375 u16 16),(R Z5044 u124 124),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1270,Z6682,Z1270,Z1270⟩,⟨(R u43 Z2245 43),(R Z7618 u104 104),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3395⟩,⟨⟨(R u92 Z603 92),(R Z5269 u96 96),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨(R Z1490 u30 30),(R Z6917 u16 16),(R Z1490 u30 30),(R Z1490 u30 30)⟩,(R (R Z2486 u104 104) u128 128),Z3595⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4040 u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z984 u87 87),Z5617,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1863,Z7270,Z1863,Z1863⟩,(R u120 Z2772 120)⟩,⟨⟨Z261,(R Z4813 u87 87),Z261,Z261⟩,⟨(R u94 Z1126 94),(R Z5836 u124 124),(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨(R Z2072 u56 56),Z7408,(R Z2072 u56 56),(R Z2072 u56 56)⟩,(R u109 Z3151 109)⟩,⟨⟨(R Z405 u104 104),(R Z5096 u78 78),(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1317,Z6762,Z1317,Z1317⟩,⟨(R u45 Z2301 45),Z7724,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3455⟩,⟨⟨Z676,Z5346,Z676,Z676⟩,⟨Z1574,Z6954,Z1574,Z1574⟩,(R u113 Z2516 113),Z3654⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4372 u87 87),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1016,(R (R Z5669 u96 96) u124 124),Z1016,Z1016⟩,⟨(R u109 Z1930 109),(R Z7307 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u120 Z2879 120)⟩,⟨⟨(R Z298 u78 78),(R Z4867 u96 96),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1152,(R Z6170 u16 16),Z1152,Z1152⟩,⟨Z2201,Z7472,Z2201,Z2201⟩,(R u64 Z3270 64)⟩,⟨⟨Z484,(R (R Z5145 u78 78) u124 124),Z484,Z484⟩,⟨(R u94 Z1352 94),Z6791,(R u94 Z1352 94),(R u94 Z1352 94)⟩,(R u109 Z2326 109),Z3501⟩,⟨⟨Z758,Z5435,Z758,Z758⟩,⟨Z1611,Z7039,Z1611,Z1611⟩,(R u113 Z2551 113),Z3713⟩⟩,⟨⟨⟨Z163,(R Z4572 u96 96),Z163,Z163⟩,⟨(R u92 Z1033 92),(R Z5735 u124 124),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z1987,(R Z7329 u16 16),Z1987,Z1987⟩,(R u62 Z2957 62)⟩,⟨⟨(R Z349 u87 87),(R Z4981 u96 96),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1204,(R (R Z6269 u16 16) u104 104),Z1204,Z1204⟩,⟨(R u43 Z2224 43),Z7547,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3328⟩,⟨⟨(R u107 Z542 107),(R Z5212 u96 96),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1403,Z6864,Z1403,Z1403⟩,(R (R Z2381 u78 78) u126 126),Z3553⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5507 u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1756,Z7102,Z1756,Z1756⟩,(R u113 Z2613 113),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3859,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z932,(R (R Z5569 u87 87) u124 124),Z932,Z932⟩,⟨(R u107 Z1827 107),Z7190,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u49 Z2694 49)⟩,⟨⟨(R u1 Z200 1),(R Z4751 u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1098,(R (R Z5776 u96 96) u124 124),Z1098,Z1098⟩,⟨(R Z2046 u104 104),(R Z7380 u16 16),(R Z2046 u104 104),(R Z2046 u104 104)⟩,(R u107 Z3044 107)⟩,⟨⟨Z380,(R (R Z5063 u78 78) u96 96),Z380,Z380⟩,⟨Z1279,Z6719,Z1279,Z1279⟩,⟨(R u43 Z2249 43),Z7638,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3412⟩,⟨⟨(R u92 Z608 92),(R (R Z5274 u96 96) u124 124),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨(R u94 Z1497 94),(R Z6924 u16 16),(R u94 Z1497 94),(R u94 Z1497 94)⟩,(R u49 Z2496 49),Z3616⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4112 u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z989,(R Z5635 u124 124),Z989,Z989⟩,⟨Z1879,Z7288,Z1879,Z1879⟩,Z2787⟩,⟨⟨Z270,Z4830,Z270,Z270⟩,⟨(R u94 Z1130 94),(R Z5854 u124 124),(R u94 Z1130 94),(R u94 Z1130 94)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7419,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3211⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5105 u78 78) u87 87) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u94 (R u92 Z1334 92) 94),(R Z6767 u16 16),(R u94 (R u92 Z1334 92) 94),(R u94 (R u92 Z1334 92) 94)⟩,⟨(R u45 Z2310 45),(R Z7835 u104 104),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3462⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z5379 u96 96) u124 124),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1578,Z6967,Z1578,Z1578⟩,(R u49 Z2523 49),Z3675⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4514 u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1021,(R Z5695 u124 124),Z1021,Z1021⟩,⟨Z1947,(R Z7313 u16 16),Z1947,Z1947⟩,(R (R u120 (R Z2890 u104 104) 120) u128 128)⟩,⟨⟨Z308,(R Z4891 u124 124),Z308,Z308⟩,⟨Z1156,(R Z6234 u16 16),Z1156,Z1156⟩,⟨Z2205,(R Z7495 u104 104),Z2205,Z2205⟩,(R u64 (R u62 Z3277 62) 64)⟩,⟨⟨(R Z506 u78 78),(R (R Z5151 u78 78) u96 96),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1381 u28 28),Z6802,(R Z1381 u28 28),(R Z1381 u28 28)⟩,(R u45 Z2331 45),Z3517⟩,⟨⟨Z774,(R Z5461 u124 124),Z774,Z774⟩,⟨(R (R Z1622 u87 87) u96 96),(R Z7057 u16 16),(R (R Z1622 u87 87) u96 96),(R (R Z1622 u87 87) u96 96)⟩,(R u113 Z2555 113),Z3719⟩⟩,⟨⟨⟨Z173,(R Z4588 u96 96),Z173,Z173⟩,⟨Z1044,(R Z5753 u96 96),Z1044,Z1044⟩,⟨(R Z1992 u104 104),(R Z7336 u16 16),(R Z1992 u104 104),(R Z1992 u104 104)⟩,(R u62 Z2965 62)⟩,⟨⟨Z353,(R Z5009 u124 124),Z353,Z353⟩,⟨Z1218,Z6302,Z1218,Z1218⟩,⟨(R u107 Z2228 107),Z7558,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3351⟩,⟨⟨(R u107 Z551 107),(R (R Z5225 u87 87) u96 96),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u92 Z1447 92),(R Z6872 u104 104),(R u92 Z1447 92),(R u92 Z1447 92)⟩,(R u45 (R u43 Z2395 43) 45),Z3560⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5521 u87 87),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1772,(R Z7146 u104 104),Z1772,Z1772⟩,Z2628,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3799,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z908,(R Z5541 u87 87),Z908,Z908⟩,⟨Z1779,(R Z7173 u16 16),Z1779,Z1779⟩,(R Z2653 u56 56)⟩,⟨⟨Z183,(R Z4684 u124 124),Z183,Z183⟩,⟨Z1064,(R Z5760 u96 96),Z1064,Z1064⟩,⟨Z2006,(R Z7341 u16 16),Z2006,Z2006⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨Z360,(R Z5016 u96 96),Z360,Z360⟩,⟨(R u120 Z1246 120),(R Z6425 u104 104),(R u120 Z1246 120),(R u120 Z1246 120)⟩,⟨(R u107 Z2238 107),Z7574,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3378⟩,⟨⟨(R Z587 u16 16),Z5247,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R (R u92 Z1464 92) u96 96) u124 124),Z6890,(R (R (R u92 Z1464 92) u96 96) u124 124),(R (R (R u92 Z1464 92) u96 96) u124 124)⟩,Z2435,Z3572⟩⟩,⟨⟨⟨Z35,Z3868,Z35,Z35⟩,⟨Z953,(R Z5608 u96 96),Z953,Z953⟩,⟨Z1849,Z7213,Z1849,Z1849⟩,(R u113 Z2720 113)⟩,⟨⟨(R u65 Z231 65),(R (R Z4765 u78 78) u124 124),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1107,(R Z5804 u124 124),Z1107,Z1107⟩,⟨Z2054,(R Z7392 u16 16),Z2054,Z2054⟩,(R u62 (R u45 Z3108 45) 62)⟩,⟨⟨Z387,(R Z5068 u78 78),Z387,Z387⟩,⟨Z1301,Z6740,Z1301,Z1301⟩,⟨(R u107 Z2270 107),(R Z7673 u104 104),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3434⟩,⟨⟨(R u45 Z628 45),(R Z5304 u124 124),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R (R (R u94 Z1567 94) u96 96) u126 126),(R Z6929 u16 16),(R (R (R u94 Z1567 94) u96 96) u126 126),(R (R (R u94 Z1567 94) u96 96) u126 126)⟩,(R u113 Z2507 113),Z3633⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4188 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z996,(R Z5653 u96 96),Z996,Z996⟩,⟨(R Z1888 u104 104),(R Z7299 u16 16),(R Z1888 u104 104),(R Z1888 u104 104)⟩,(R u120 Z2816 120)⟩,⟨⟨Z277,(R Z4856 u124 124),Z277,Z277⟩,⟨(R u94 Z1139 94),Z5982,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨Z2175,Z7429,Z2175,Z2175⟩,(R Z3260 u128 128)⟩,⟨⟨Z470,(R (R Z5124 u78 78) u124 124),Z470,Z470⟩,⟨(R u94 (R u92 Z1345 92) 94),(R Z6776 u16 16),(R u94 (R u92 Z1345 92) 94),(R u94 (R u92 Z1345 92) 94)⟩,(R u109 Z2315 109),Z3489⟩,⟨⟨(R Z746 u16 16),Z5411,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1584,Z6990,Z1584,Z1584⟩,(R u49 Z2528 49),Z3686⟩⟩,⟨⟨⟨Z141,(R Z4564 u96 96),Z141,Z141⟩,⟨(R u92 Z1026 92),(R Z5710 u96 96),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1962,(R Z7320 u16 16),Z1962,Z1962⟩,(R u113 Z2921 113)⟩,⟨⟨Z323,(R Z4927 u96 96),Z323,Z323⟩,⟨Z1163,(R Z6245 u16 16),Z1163,Z1163⟩,⟨(R u43 Z2214 43),Z7507,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3319⟩,⟨⟨Z512,(R (R Z5162 u78 78) u124 124),Z512,Z512⟩,⟨(R u92 Z1388 92),(R Z6823 u104 104),(R u92 Z1388 92),(R u92 Z1388 92)⟩,(R u45 Z2336 45),Z3531⟩,⟨⟨Z812,(R Z5468 u96 96),Z812,Z812⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7066 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u49 Z2576 49),Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3816,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z925,(R (R Z5546 u87 87) u96 96),Z925,Z925⟩,⟨Z1784,(R Z7177 u16 16),Z1784,Z1784⟩,(R u120 Z2666 120)⟩,⟨⟨Z187,(R Z4700 u124 124),Z187,Z187⟩,⟨Z1077,(R (R Z5765 u96 96) u124 124),Z1077,Z1077⟩,⟨Z2021,(R Z7350 u16 16),Z2021,Z2021⟩,(R (R Z2998 u124 124) u126 126)⟩,⟨⟨Z369,(R Z5033 u124 124),Z369,Z369⟩,⟨Z1258,Z6514,Z1258,Z1258⟩,⟨Z2242,Z7607,Z2242,Z2242⟩,Z3392⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z5265 u124 124),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R Z1487 u30 30),Z6899,(R Z1487 u30 30),(R Z1487 u30 30)⟩,(R Z2483 u104 104),Z3589⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3879,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z960,(R Z5612 u96 96),Z960,Z960⟩,⟨Z1858,Z7236,Z1858,Z1858⟩,(R Z2757 u56 56)⟩,⟨⟨Z249,(R Z4803 u96 96),Z249,Z249⟩,⟨(R Z1119 u30 30),(R Z5825 u124 124),(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z2062,Z7403,Z2062,Z2062⟩,(R u109 Z3145 109)⟩,⟨⟨(R Z402 u104 104),(R (R Z5078 u78 78) u96 96),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1307,Z6749,Z1307,Z1307⟩,⟨(R u107 Z2277 107),Z7685,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3451⟩,⟨⟨(R u109 Z660 109),(R (R Z5330 u87 87) u96 96),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R (R (R u94 (R Z1571 u78 78) 94) u96 96) u126 126),Z6942,(R (R (R u94 (R Z1571 u78 78) 94) u96 96) u126 126),(R (R (R u94 (R Z1571 u78 78) 94) u96 96) u126 126)⟩,(R u113 Z2512 113),Z3641⟩⟩,⟨⟨⟨Z87,(R Z4332 u96 96),Z87,Z87⟩,⟨Z1005,(R Z5665 u96 96),Z1005,Z1005⟩,⟨(R u109 Z1918 109),(R Z7303 u16 16),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u120 Z2867 120)⟩,⟨⟨(R Z295 u78 78),(R Z4862 u96 96),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1149,Z6012,Z1149,Z1149⟩,⟨Z2180,Z7440,Z2180,Z2180⟩,(R u64 (R u62 Z3265 62) 64)⟩,⟨⟨Z475,(R Z5132 u78 78),Z475,Z475⟩,⟨(R u92 Z1349 92),Z6782,(R u92 Z1349 92),(R u92 Z1349 92)⟩,(R u109 Z2321 109),Z3496⟩,⟨⟨Z750,(R (R Z5428 u87 87) u124 124),Z750,Z750⟩,⟨Z1589,Z7029,Z1589,Z1589⟩,(R u49 Z2532 49),Z3708⟩⟩,⟨⟨⟨Z160,(R Z4568 u96 96),Z160,Z160⟩,⟨(R u92 Z1030 92),(R Z5716 u96 96),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1975,(R (R Z7326 u16 16) u104 104),Z1975,Z1975⟩,Z2942⟩,⟨⟨Z344,(R Z4963 u124 124),Z344,Z344⟩,⟨Z1173,(R Z6252 u16 16),Z1173,Z1173⟩,⟨(R u43 Z2220 43),Z7520,(R u43 Z2220 43),(R u43 Z2220 43)⟩,Z3325⟩,⟨⟨(R u43 Z522 43),(R (R Z5180 u78 78) u124 124),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u92 Z1394 92),(R Z6857 u104 104),(R u92 Z1394 92),(R u92 Z1394 92)⟩,(R u109 Z2356 109),Z3545⟩,⟨⟨(R (R Z827 u78 78) u96 96),(R Z5485 u124 124),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z1742,Z7090,Z1742,Z1742⟩,(R u113 Z2603 113),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3830,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z929,(R (R Z5556 u87 87) u124 124),Z929,Z929⟩,⟨(R u107 Z1815 107),(R Z7185 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2681⟩,⟨⟨Z191,(R Z4733 u78 78),Z191,Z191⟩,⟨(R Z1094 u87 87),(R (R Z5771 u96 96) u124 124),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2041,(R Z7373 u16 16),Z2041,Z2041⟩,(R u107 Z3037 107)⟩,⟨⟨(R Z377 u16 16),(R Z5048 u124 124),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1275,Z6684,Z1275,Z1275⟩,⟨(R u43 Z2246 43),Z7625,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3397⟩,⟨⟨(R u92 Z605 92),(R Z5270 u96 96),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u94 Z1493 94),(R Z6918 u16 16),(R u94 Z1493 94),(R u94 Z1493 94)⟩,(R u49 Z2490 49),Z3613⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4082 u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z985 u87 87),Z5619,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1866,(R Z7272 u104 104),Z1866,Z1866⟩,(R u120 Z2773 120)⟩,⟨⟨Z262,(R (R Z4816 u87 87) u96 96),Z262,Z262⟩,⟨Z1127,(R Z5840 u124 124),Z1127,Z1127⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7409,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u64 (R u62 Z3159 62) 64)⟩,⟨⟨(R u1 Z414 1),(R (R Z5099 u78 78) u124 124),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1327,(R Z6764 u16 16),Z1327,Z1327⟩,⟨(R u45 Z2305 45),Z7725,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3456⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z5349 u124 124),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1575,Z6959,Z1575,Z1575⟩,(R u113 Z2518 113),Z3656⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4384 u87 87) u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u92 Z1017 92),(R Z5671 u96 96),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1939,(R Z7308 u16 16),Z1939,Z1939⟩,(R (R u120 (R Z2887 u104 104) 120) u128 128)⟩,⟨⟨(R Z299 u78 78),Z4868,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1153,(R Z6172 u16 16),Z1153,Z1153⟩,⟨Z2202,(R Z7474 u104 104),Z2202,Z2202⟩,(R u64 Z3271 64)⟩,⟨⟨Z489,(R (R Z5148 u78 78) u96 96),Z489,Z489⟩,⟨Z1353,Z6794,Z1353,Z1353⟩,(R u109 Z2327 109),Z3505⟩,⟨⟨Z767,(R Z5444 u96 96),Z767,Z767⟩,⟨Z1614,(R Z7053 u16 16),Z1614,Z1614⟩,(R u113 Z2552 113),Z3715⟩⟩,⟨⟨⟨Z164,(R (R Z4578 u96 96) u124 124),Z164,Z164⟩,⟨(R u92 Z1035 92),(R Z5740 u124 124),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1989,(R Z7330 u16 16),Z1989,Z1989⟩,(R u62 Z2958 62)⟩,⟨⟨(R Z350 u87 87),(R Z4992 u96 96),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1206,(R Z6284 u16 16),Z1206,Z1206⟩,⟨(R u43 Z2225 43),Z7549,(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3337⟩,⟨⟨(R u107 Z545 107),(R Z5219 u124 124),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1412,(R Z6869 u104 104),Z1412,Z1412⟩,(R u45 (R u43 Z2383 43) 45),Z3555⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5510 u87 87),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1768,Z7110,Z1768,Z1768⟩,(R u113 Z2614 113),Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3860,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z933,(R Z5571 u87 87),Z933,Z933⟩,⟨(R u107 Z1828 107),Z7194,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2708 113)⟩,⟨⟨(R u1 Z206 1),(R (R Z4754 u78 78) u87 87),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1099,(R Z5778 u96 96),Z1099,Z1099⟩,⟨(R Z2047 u104 104),(R Z7381 u16 16),(R Z2047 u104 104),(R Z2047 u104 104)⟩,(R Z3047 u124 124)⟩,⟨⟨Z381,(R Z5064 u78 78),Z381,Z381⟩,⟨Z1280,(R Z6725 u104 104),Z1280,Z1280⟩,⟨(R u43 Z2250 43),Z7641,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3417⟩,⟨⟨(R u92 Z610 92),(R Z5276 u96 96),(R u92 Z610 92),(R u92 Z610 92)⟩,⟨Z1506,(R Z6925 u16 16),Z1506,Z1506⟩,(R u49 Z2499 49),Z3617⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4150 u78 78) u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z990,(R Z5640 u124 124),Z990,Z990⟩,⟨Z1883,(R Z7293 u16 16),Z1883,Z1883⟩,Z2806⟩,⟨⟨Z271,(R Z4835 u124 124),Z271,Z271⟩,⟨(R u94 Z1132 94),(R Z5861 u124 124),(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7421,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u64 Z3218 64)⟩,⟨⟨Z455,(R (R Z5108 u78 78) u87 87),Z455,Z455⟩,⟨(R u92 Z1335 92),(R Z6768 u16 16),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u45 Z2311 45),Z7846,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3463⟩,⟨⟨(R Z696 u30 30),(R Z5381 u96 96),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1580,(R Z6976 u104 104),Z1580,Z1580⟩,(R u49 Z2524 49),Z3680⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4516 u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1022,(R Z5699 u124 124),Z1022,Z1022⟩,⟨Z1949,(R (R Z7314 u16 16) u104 104),Z1949,Z1949⟩,(R (R u120 (R Z2891 u104 104) 120) u128 128)⟩,⟨⟨Z309,(R Z4895 u124 124),Z309,Z309⟩,⟨Z1159,(R Z6235 u16 16),Z1159,Z1159⟩,⟨Z2206,Z7499,Z2206,Z2206⟩,(R u64 (R u62 Z3280 62) 64)⟩,⟨⟨(R Z507 u78 78),(R (R Z5152 u78 78) u96 96),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1382 u28 28),Z6804,(R Z1382 u28 28),(R Z1382 u28 28)⟩,(R u62 (R u45 Z2332 45) 62),Z3519⟩,⟨⟨Z775,(R Z5464 u96 96),Z775,Z775⟩,⟨(R (R Z1623 u87 87) u96 96),(R Z7060 u16 16),(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,(R u113 Z2556 113),Z3721⟩⟩,⟨⟨⟨Z175,(R Z4612 u124 124),Z175,Z175⟩,⟨Z1045,(R Z5754 u96 96),Z1045,Z1045⟩,⟨(R Z1993 u104 104),(R (R Z7337 u16 16) u104 104),(R Z1993 u104 104),(R Z1993 u104 104)⟩,Z2970⟩,⟨⟨Z354,(R Z5012 u96 96),Z354,Z354⟩,⟨(R Z1224 u56 56),Z6304,(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨(R u107 Z2229 107),Z7559,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3353⟩,⟨⟨(R u107 Z556 107),(R (R Z5232 u87 87) u124 124),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u92 Z1453 92),Z6876,(R u92 Z1453 92),(R u92 Z1453 92)⟩,(R u109 (R u107 Z2409 107) 109),Z3561⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5522 u87 87) u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1774,Z7147,Z1774,Z1774⟩,Z2648,Z3774⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20441 ok20441)
