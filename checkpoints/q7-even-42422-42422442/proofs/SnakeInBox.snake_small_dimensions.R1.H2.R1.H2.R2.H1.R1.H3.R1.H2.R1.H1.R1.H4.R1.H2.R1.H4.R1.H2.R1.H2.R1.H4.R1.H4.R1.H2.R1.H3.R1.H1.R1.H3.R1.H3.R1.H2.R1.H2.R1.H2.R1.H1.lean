import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s38020 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1720444884832075870) (lf 1153055656837546032) (lf 57349)) (node (lf 1302559) (lf 11543904272) (lf 1302559) (lf 1302559)) (node (lf 12550824091) (lf 122606285062156) (lf 12550824091) (lf 12550824091)) (node (lf 2056347) (lf 8781695088973470040072) (lf 2056347) (lf 2056347))) (node (node (lf 40133852274697) (lf 3490079) (lf 40133852274697) (lf 40133852274697)) (node (lf 31339370061863) (lf 10603528222) (lf 31339370061863) (lf 31339370061863)) (node (lf 8412670172895966150788) (lf 14966587472) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315693605) (lf 1153022669206519822) (lf 7315693605) (lf 7315693605))) (node (node (lf 10671497359) (lf 3457357) (lf 10671497359) (lf 10671497359)) (node (lf 1368207) (lf 112163071557696) (lf 1368207) (lf 1368207)) (node (lf 130306960629901) (lf 1071979318672736304) (lf 130306960629901) (lf 130306960629901)) (node (lf 132507057873069) (lf 882802294725836848) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 117110136283283) (lf 3441023) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702591025331) (lf 9371783759039157452854) (lf 134702591025331) (lf 134702591025331)) (node (lf 729111) (lf 630578719991365640) (lf 729111) (lf 729111)) (node (lf 1153054011731837104) (lf 8707908128071660404772) (lf 1153054011731837104) (lf 1153054011731837104)))) (node (node (node (lf 1597575) (lf 141304291786944) (lf 140749837041720) (lf 1597575)) (node (lf 106113677861009) (lf 1080943082922639376) (lf 106113677861009) (lf 106113677861009)) (node (lf 17114341559) (lf 140751649472524) (lf 17114341559) (lf 17114341559)) (node (lf 778271) (lf 801728703997820940) (lf 778271) (lf 778271))) (node (node (lf 684626317392527492) (lf 3522857) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 89464347826477860678582308) (lf 12482723880) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 44535120437257) (lf 1062965521542905892) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986815079) (lf 1153011674492731412) (lf 7986815079) (lf 7986815079))) (node (node (lf 44531361898505) (lf 3359067) (lf 44531361898505) (lf 44531361898505)) (node (lf 11879686289) (lf 139651667968076) (lf 11879686289) (lf 11879686289)) (node (lf 999912930287337614) (lf 140752455090226) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 69826438324303) (lf 1071957877122252856) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 3691241495) (lf 13087522846) (lf 3691241495) (lf 3691241495)) (node (lf 11437512781245968695334) (lf 8855392020763685584954) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 1827015) (lf 828750301493657608) (lf 1827015) (lf 1827015)) (node (lf 958517) (lf 882796791798988838) (lf 958517) (lf 958517)))) (node (node (node (lf 4630683653) (lf 3547567) (lf 1071984262045827152) (lf 4630683653)) (node (lf 1400995) (lf 7600977371862391160848) (lf 1400995) (lf 1400995)) (node (lf 4362543153) (lf 1098994317085540366) (lf 4362543153) (lf 4362543153)) (node (lf 9445746397716005191840) (lf 7231952416195958210572) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 13624270987) (lf 3326259) (lf 13624270987) (lf 13624270987)) (node (lf 97318390292645) (lf 14228488276) (lf 97318390292645) (lf 97318390292645)) (node (lf 972888033719779464) (lf 1044957720237375526) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7584161833) (lf 765702107344224292) (lf 7584161833) (lf 7584161833))) (node (node (lf 97316510998665) (lf 3342697) (lf 97316510998665) (lf 97316510998665)) (node (lf 100617462112403) (lf 116559775957032) (lf 100617462112403) (lf 100617462112403)) (node (lf 44535388905489) (lf 116011630723140) (lf 44535388905489) (lf 44535388905489)) (node (lf 17114718439) (lf 1099009161700474990) (lf 17114718439) (lf 17114718439))) (node (node (lf 10330573028832560988168) (lf 13087801408) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1515577) (lf 116010422886450) (lf 1515577) (lf 1515577)) (node (lf 5973286937) (lf 6789149491433807593480) (lf 5973286937) (lf 5973286937)) (node (lf 17114783987) (lf 8560172049193664806954) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 2617368583) (lf 3457297) (lf 2617368583) (lf 2617368583)) (node (lf 1026919682161262724) (lf 139648178307096) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 46734412161093) (lf 1071972719723921428) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925351) (lf 747685508603494414) (lf 1925351) (lf 1925351))) (node (node (lf 112711552835717) (lf 3547567) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879669927) (lf 109963377180726) (lf 11879669927) (lf 11879669927)) (node (lf 42336231399437) (lf 1044957720505810986) (lf 42336231399437) (lf 42336231399437)) (node (lf 7181262891) (lf 91270203179046) (lf 7181262891) (lf 7181262891))) (node (node (lf 10403111059) (lf 3375481) (lf 10403111059) (lf 10403111059)) (node (lf 3557187621) (lf 1144019866924613672) (lf 3557187621) (lf 3557187621)) (node (lf 1744981) (lf 1071984269629177960) (lf 1744981) (lf 1744981)) (node (lf 13577312605488510795824) (lf 6789203550022498926628) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 6789122479188201341064) (lf 105564055535656) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3825541145) (lf 1004400582565707784) (lf 3825541145) (lf 3825541145)) (node (lf 614427) (lf 6789203534629336137736) (lf 614427) (lf 614427)) (node (lf 1007675) (lf 8560172052492199690288) (lf 1007675) (lf 1007675))))) (node (node (node (node (lf 90119) (lf 141304358985967) (lf 1044932977064804402) (lf 90119)) (node (lf 1288081172555022350) (lf 105562780467216) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 102816351084699) (lf 950356287794053132) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510321741) (lf 720654015100207116) (lf 6510321741) (lf 6510321741))) (node (node (lf 79791760533807327459983364) (lf 3227941) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 57728185999399) (lf 102265185058846) (lf 57728185999399) (lf 57728185999399)) (node (lf 13893181639) (lf 17181179987) (lf 13893181639) (lf 13893181639)) (node (lf 15906709733) (lf 1153051256509267982) (lf 15906709733) (lf 15906709733))) (node (node (lf 113810124955787) (lf 3457359) (lf 113810124955787) (lf 113810124955787)) (node (lf 1071953479747289230) (lf 131954281152576) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 1062970472097464460) (lf 140751649767472) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132507057627309) (lf 1071953479075741744) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 117110136283269) (lf 878285499884830736) (lf 117110136283269) (lf 117110136283269)) (node (lf 101716973625493) (lf 9371954895824997842998) (lf 101716973625493) (lf 101716973625493)) (node (lf 974919) (lf 6493893499862860808200) (lf 974919) (lf 974919)) (node (lf 7852679219) (lf 8781713118765142343716) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 1335443) (lf 3162371) (lf 8781713129760258621496) (lf 1335443)) (node (lf 864779649745617040) (lf 7379535378184181071888) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1532087) (lf 950349690858405902) (lf 1532087) (lf 1532087)) (node (lf 1826975) (lf 140748226920460) (lf 1826975) (lf 1826975))) (node (node (lf 900803498022609030) (lf 3260715) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1342104577679573002) (lf 13825065000) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 99135164195684672269221896) (lf 950352991003951142) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040927463) (lf 6789203541226405904404) (lf 16040927463) (lf 16040927463))) (node (node (lf 44533509398541) (lf 3318163) (lf 44533509398541) (lf 44533509398541)) (node (lf 106114751766673) (lf 123159530176596) (lf 106114751766673) (lf 106114751766673)) (node (lf 44535523156041) (lf 116010825416760) (lf 44535523156041) (lf 44535523156041)) (node (lf 13503584177088541573198) (lf 140750643003460) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 12282175639) (lf 1409187) (lf 12282175639) (lf 12282175639)) (node (lf 12416639155) (lf 8265060184905422045248) (lf 12416639155) (lf 12416639155)) (node (lf 1630359) (lf 1062937482117349384) (lf 1630359) (lf 1630359)) (node (lf 134705544077493) (lf 1098969576328790054) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 11074084997) (lf 3260681) (lf 140753326932048) (lf 11074084997)) (node (lf 55528088969221) (lf 10200875032) (lf 55528088969221) (lf 55528088969221)) (node (lf 17248559289) (lf 1004393986301149204) (lf 17248559289) (lf 17248559289)) (node (lf 876645) (lf 1153022669072302092) (lf 876645) (lf 876645))) (node (node (lf 1155085) (lf 3506487) (lf 1155085) (lf 1155085)) (node (lf 130303739125925) (lf 100067638165556) (lf 130303739125925) (lf 130303739125925)) (node (lf 1044953874296242312) (lf 1098994318696153126) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 132506789404873) (lf 882795697656070180) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 720655664502898824) (lf 3309933) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 133602810945683) (lf 900818886352863272) (lf 133602810945683) (lf 133602810945683)) (node (lf 62128917192777) (lf 140752455237700) (lf 62128917192777) (lf 62128917192777)) (node (lf 1974385) (lf 6789149506826970382372) (lf 1974385) (lf 1974385))) (node (node (lf 101715094462613) (lf 13826023502) (lf 101715094462613) (lf 101715094462613)) (node (lf 35737953558553) (lf 950340894362599432) (lf 35737953558553) (lf 35737953558553)) (node (lf 14564368537) (lf 1153012773199069192) (lf 14564368537) (lf 14564368537)) (node (lf 16577781943) (lf 140748897517610) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 11208302727) (lf 3293461) (lf 11208302727) (lf 11208302727)) (node (lf 10847144912192706764834) (lf 864774695634141208) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 97926681115943859833552900) (lf 122606553661476) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990891) (lf 828750301896310798) (lf 1990891) (lf 1990891))) (node (node (lf 918828891648401546) (lf 3293509) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1450151) (lf 123157516910646) (lf 1450151) (lf 1450151)) (node (lf 51132458639373) (lf 140751649718314) (lf 51132458639373) (lf 51132458639373)) (node (lf 15906726059) (lf 1098969579281874982) (lf 15906726059) (lf 15906726059))) (node (node (lf 1220629) (lf 3473785) (lf 1220629) (lf 1220629)) (node (lf 64324987412501) (lf 918844286689706056) (lf 64324987412501) (lf 64324987412501)) (node (lf 102762974726248130400632852) (lf 140753059438696) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419363565) (lf 828752496758816804) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 7969822190145161576584) (lf 878307492936286266) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 106115288719513) (lf 74772361379848) (lf 106115288719513) (lf 106115288719513)) (node (lf 1810643) (lf 8560117987306438590472) (lf 1810643) (lf 1810643)) (node (lf 17114816699) (lf 1062946276331094064) (lf 17114816699) (lf 17114816699))))) (node (node (node (node (lf 1106053) (lf 17249067247) (lf 1153055656971763762) (lf 1106053)) (node (lf 10805829775) (lf 123154966773776) (lf 10805829775) (lf 10805829775)) (node (lf 532539) (lf 1004403881369075724) (lf 532539) (lf 532539)) (node (lf 761933) (lf 639588118269378572) (lf 761933) (lf 761933))) (node (node (lf 79791760605869320014209028) (lf 3162407) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 57727649128485) (lf 113260301500446) (lf 57727649128485) (lf 57727649128485)) (node (lf 13893165191) (lf 950352990869733412) (lf 13893165191) (lf 13893165191)) (node (lf 16443613413) (lf 87970862989332) (lf 16443613413) (lf 16443613413))) (node (node (lf 13892706439) (lf 3375445) (lf 13892706439) (lf 13892706439)) (node (lf 62125695639569) (lf 116561655005256) (lf 62125695639569) (lf 62125695639569)) (node (lf 61028331806735) (lf 950367285460631602) (lf 61028331806735) (lf 61028331806735)) (node (lf 8855504637150434525356) (lf 97867272945714) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 7822230218758660702340) (lf 918841536031588368) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 828761849185206420) (lf 8855301948771138011194) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1777875) (lf 720657313366704136) (lf 1777875) (lf 1777875)) (node (lf 16846348531) (lf 6789194543922755797030) (lf 16846348531) (lf 16846348531)))) (node (node (node (lf 872488965) (lf 3227907) (lf 1044942872669454404) (lf 872488965)) (node (lf 8265006124671624741008) (lf 7379562399781945344016) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 2089147) (lf 1004399483456716814) (lf 2089147) (lf 2089147)) (node (lf 1585320401457348696) (lf 8560036924712169029644) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 1812045835) (lf 3211569) (lf 1812045835) (lf 1812045835)) (node (lf 10994736881380117200906) (lf 17046683688) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 128106595147973) (lf 950357389050527782) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577847527) (lf 9002839851673342902292) (lf 16577847527) (lf 16577847527))) (node (node (lf 10035389090457605734408) (lf 3473761) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1080969475564863632) (lf 139653010145376) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 53331750412361) (lf 1062965522885083192) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507192058063) (lf 134151156957264) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 12282159239) (lf 12214362166) (lf 12282159239) (lf 12282159239)) (node (lf 12416639143) (lf 8855392024062220468288) (lf 12416639143) (lf 12416639143)) (node (lf 6510288981) (lf 6125057697579801018376) (lf 6510288981) (lf 6510288981)) (node (lf 1103514964915290292) (lf 1153049059096592422) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 13221601413) (lf 3244301) (lf 8781713156148537688168) (lf 13221601413)) (node (lf 88255274414891845003001860) (lf 102264782405656) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 141300197695665) (lf 950357387842568212) (lf 141300197695665) (lf 141300197695665)) (node (lf 942183) (lf 140746884251660) (lf 942183) (lf 942183))) (node (node (lf 1207006482449645572) (lf 3244349) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 130304007577741) (lf 112162266251316) (lf 130304007577741) (lf 130304007577741)) (node (lf 15772262603) (lf 950356289807319082) (lf 15772262603) (lf 15772262603)) (node (lf 1080992019110461640) (lf 1071946882005975076) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 792721505079361672) (lf 3342703) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 6863008549520194945170) (lf 1144014369366392872) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 101553901350691461298454544) (lf 129756532932688) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 62129856913489) (lf 1153012775078117412) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 88520954912905) (lf 15033983072) (lf 88520954912905) (lf 88520954912905)) (node (lf 3825655833) (lf 1004392885984198664) (lf 3825655833) (lf 3825655833)) (node (lf 761931) (lf 8560054936911655288840) (lf 761931) (lf 761931)) (node (lf 1693418338862825528) (lf 1153019372953288752) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 13355835527) (lf 3424537) (lf 13355835527) (lf 13355835527)) (node (lf 12282290311) (lf 7822230218754297856024) (lf 12282290311) (lf 12282290311)) (node (lf 125908377215173) (lf 122606956314666) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990819) (lf 738668409583337486) (lf 1990819) (lf 1990819))) (node (node (lf 17043571204103) (lf 3375433) (lf 17043571204103) (lf 17043571204103)) (node (lf 1958065) (lf 109963645616186) (lf 1958065) (lf 1958065)) (node (lf 100344827939109294114947084) (lf 1004403883784994864) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15772246187) (lf 828755800662409258) (lf 15772246187) (lf 15772246187))) (node (node (lf 46732801155093) (lf 3219847) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339638464533) (lf 8264961099116549947444) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002018649834406084) (lf 1099009165123027054) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 141303419363505) (lf 1153022670682914852) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 2080595979) (lf 1008913531800387648) (lf 2080595979) (lf 2080595979)) (node (lf 101717040857240) (lf 1044957718224109576) (lf 101717040857240) (lf 101717040857240)) (node (lf 1827019) (lf 1153022668803866632) (lf 1827019) (lf 1827019)) (node (lf 1007733) (lf 8707908134668730171440) (lf 1007733) (lf 1007733))))) (node (node (node (node (lf 1597573) (lf 141304358904001) (lf 1044936275599687736) (lf 1597573)) (node (lf 123705863954585) (lf 864770297587630096) (lf 123705863954585) (lf 123705863954585)) (node (lf 12953542839) (lf 1044957718492545036) (lf 12953542839) (lf 12953542839)) (node (lf 123160135106764) (lf 8559955859918876213260) (lf 123160135106764) (lf 123160135106764))) (node (node (lf 84122371432581) (lf 3326247) (lf 84122371432581) (lf 84122371432581)) (node (lf 31339370061833) (lf 139648580960286) (lf 31339370061833) (lf 31339370061833)) (node (lf 57729259987013) (lf 950367284521107492) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443547813) (lf 6789140490831622602772) (lf 16443547813) (lf 16443547813))) (node (node (lf 9346855575561) (lf 3359063) (lf 9346855575561) (lf 9346855575561)) (node (lf 1369155862660448272) (lf 113263388508236) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 100948774286038799349235726) (lf 1062965522482430002) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1957999) (lf 1098976176351641650) (lf 1957999) (lf 1957999))) (node (node (lf 1677910035) (lf 107212584583192) (lf 1677910035) (lf 1677910035)) (node (lf 1098979476296204436) (lf 7822338323837052616762) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1777815) (lf 747685508200841224) (lf 1777815) (lf 1777815)) (node (lf 2007157) (lf 1153018272770555942) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1409392645) (lf 3318163) (lf 8707908145663846449220) (lf 1409392645)) (node (lf 352291) (lf 8855301925681393827856) (lf 352291) (lf 352291)) (node (lf 17114259615) (lf 1044951121556996110) (lf 17114259615) (lf 17114259615)) (node (lf 141302345474209) (lf 792710505600253964) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 10403029131) (lf 3195187) (lf 10403029131) (lf 10403029131)) (node (lf 102815948431499) (lf 12886310976) (lf 102815948431499) (lf 102815948431499)) (node (lf 119310502109321) (lf 950367284655325222) (lf 119310502109321) (lf 119310502109321)) (node (lf 15503777959) (lf 1153049057888632852) (lf 15503777959) (lf 15503777959))) (node (node (lf 88520417992841) (lf 3162467) (lf 88520417992841) (lf 88520417992841)) (node (lf 92487031319406406334308386) (lf 918821190502776862) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 53331750412305) (lf 1098994319904112696) (lf 53331750412305) (lf 53331750412305)) (node (lf 16175194319) (lf 1099005863165591656) (lf 16175194319) (lf 16175194319))) (node (node (lf 31337759285257) (lf 13087752250) (lf 31337759285257) (lf 31337759285257)) (node (lf 12282388647) (lf 8855365006862502707272) (lf 12282388647) (lf 12282388647)) (node (lf 6510288969) (lf 8560027915313891016712) (lf 6510288969) (lf 6510288969)) (node (lf 974951) (lf 1153018273038991402) (lf 974951) (lf 974951)))) (node (node (node (lf 7231862348606289805445) (lf 3162383) (lf 1153055660595642472) (lf 7231862348606289805445)) (node (lf 125906229436549) (lf 113259898847256) (lf 125906229436549) (lf 125906229436549)) (node (lf 1614019) (lf 116008409497620) (lf 1614019) (lf 1614019)) (node (lf 1925349) (lf 1153049057351761932) (lf 1925349) (lf 1925349))) (node (node (lf 112711552835723) (lf 3440961) (lf 112711552835723) (lf 112711552835723)) (node (lf 8707655931444491223180) (lf 131953475846196) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15772246155) (lf 1004403883382341674) (lf 15772246155) (lf 15772246155)) (node (lf 1925227) (lf 792724804620124198) (lf 1925227) (lf 1925227))) (node (node (lf 3422773267) (lf 3482023) (lf 3422773267) (lf 3422773267)) (node (lf 8929061901273685835922) (lf 900825483422728232) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1745107) (lf 17181597776) (lf 1745107) (lf 1745107)) (node (lf 62129722695729) (lf 8560081973902582349860) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 101715631349897) (lf 878307491057238046) (lf 101715631349897) (lf 101715631349897)) (node (lf 3825639449) (lf 1004396184519131144) (lf 3825639449) (lf 3825639449)) (node (lf 680011) (lf 8560081958509419560968) (lf 680011) (lf 680011)) (node (lf 1693417238545760312) (lf 8781478938181588418608) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 1122313) (lf 3359007) (lf 1122313) (lf 1122313)) (node (lf 26940786663461) (lf 7379562404179991855128) (lf 26940786663461) (lf 26940786663461)) (node (lf 8412670172896167502018) (lf 101165807853624) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315726437) (lf 6789194530728616263694) (lf 7315726437) (lf 7315726437))) (node (node (lf 9961593097067841052682) (lf 3539273) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 16040419495) (lf 123157785346106) (lf 16040419495) (lf 16040419495)) (node (lf 130305886871693) (lf 1044951123838697520) (lf 130305886871693) (lf 130305886871693)) (node (lf 7584194661) (lf 1071950180540858410) (lf 7584194661) (lf 7584194661))) (node (node (lf 10182981059645083369476) (lf 3506557) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 7852171285) (lf 9371900851529957670964) (lf 7852171285) (lf 7852171285)) (node (lf 9003002017000365523092) (lf 5239505895649074839560) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141303419314353) (lf 1062939679261327396) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 12550660251) (lf 684626310882066448) (lf 12550660251) (lf 12550660251)) (node (lf 3959840811) (lf 140751649439752) (lf 3959840811) (lf 3959840811)) (node (lf 2056403) (lf 1071931485487497224) (lf 2056403) (lf 2056403)) (node (lf 1711434936395595868) (lf 8781713125362212110384) (lf 1711434936395595868) (lf 1711434936395595868)))))) (node (node (node (node (node (lf 90117) (lf 1720444884563640414) (lf 828760193340211250) (lf 90117)) (node (lf 10551960965571011592206) (lf 98965710602256) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 16845856947) (lf 950350790235832332) (lf 16845856947) (lf 16845856947)) (node (lf 9224371956932425629850) (lf 1153049057083326472) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 40134926016521) (lf 3522847) (lf 40134926016521) (lf 40134926016521)) (node (lf 26940786663433) (lf 11544018974) (lf 26940786663433) (lf 26940786663433)) (node (lf 1630279) (lf 127558315409512) (lf 1630279) (lf 1630279)) (node (lf 7852564549) (lf 1044913185855504398) (lf 7852564549) (lf 7852564549))) (node (node (lf 113810124972175) (lf 3359055) (lf 113810124972175) (lf 113810124972175)) (node (lf 1958055) (lf 113262583201856) (lf 1958055) (lf 1958055)) (node (lf 1062970472097464516) (lf 1098994319367241776) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 130307900154029) (lf 96767761317936) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 99516071190661) (lf 3473791) (lf 99516071190661) (lf 99516071190661)) (node (lf 99517816152213) (lf 8855301946572114755638) (lf 99517816152213) (lf 99517816152213)) (node (lf 680007) (lf 8559919828922833928200) (lf 680007) (lf 680007)) (node (lf 1153054011731804336) (lf 8781695104366632828964) (lf 1153054011731804336) (lf 1153054011731804336)))) (node (node (node (lf 1204363) (lf 141304291655872) (lf 8781695115361749106744) (lf 1204363)) (node (lf 123705863905425) (lf 918828891647868944) (lf 123705863905425) (lf 123705863905425)) (node (lf 1581215) (lf 140752454778892) (lf 1581215) (lf 1581215)) (node (lf 1843423) (lf 828750301762093068) (lf 1843423) (lf 1843423))) (node (node (lf 7379382255801213173892) (lf 3162411) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 89464347826474012186542088) (lf 12885426216) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 57729259970569) (lf 1071972720797663268) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274567) (lf 792714903646765076) (lf 7047274567) (lf 7047274567))) (node (node (lf 44533509398543) (lf 3391835) (lf 44533509398543) (lf 44533509398543)) (node (lf 16174686381) (lf 116562057658446) (lf 16174686381) (lf 16174686381)) (node (lf 1071978770998050958) (lf 950367285863284792) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 69826438291535) (lf 1098979474886524984) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10268893331) (lf 327715) (lf 10268893331) (lf 10268893331)) (node (lf 11437512781245968695318) (lf 8265042170506912530496) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 2023647) (lf 882793497022201864) (lf 2023647) (lf 2023647)) (node (lf 7852433461) (lf 1044926379995037734) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 4630814725) (lf 3178761) (lf 1099005860212703312) (lf 4630814725)) (node (lf 1466531) (lf 8855355968876922372112) (lf 1466531) (lf 1466531)) (node (lf 175926222979120) (lf 116009215361044) (lf 175926222979120) (lf 175926222979120)) (node (lf 1153045214564941984) (lf 828739302619283468) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 11476885643) (lf 3359031) (lf 11476885643) (lf 11476885643)) (node (lf 97318390292621) (lf 15033794656) (lf 97318390292621) (lf 97318390292621)) (node (lf 1044945627757707400) (lf 1062965521677123622) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 62129453998121) (lf 792723705108496420) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 97317584773261) (lf 3178861) (lf 97317584773261) (lf 97317584773261)) (node (lf 133602945179827) (lf 819754091852234792) (lf 133602945179827) (lf 133602945179827)) (node (lf 62128917192781) (lf 1044951125180874820) (lf 62128917192781) (lf 62128917192781)) (node (lf 16040911055) (lf 140753461575790) (lf 16040911055) (lf 16040911055))) (node (node (lf 10330573028832560971784) (lf 13422362659) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 31339772813337) (lf 950336496316022792) (lf 31339772813337) (lf 31339772813337)) (node (lf 729113) (lf 747672310303211528) (lf 729113) (lf 729113)) (node (lf 16577880247) (lf 1044928579018293290) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 4764852231) (lf 3178773) (lf 4764852231) (lf 4764852231)) (node (lf 8412526040113556504708) (lf 810731499300388888) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 46734412128261) (lf 1098994317488193556) (lf 46734412128261) (lf 46734412128261)) (node (lf 1990887) (lf 765699907113009166) (lf 1990887) (lf 1990887))) (node (node (lf 774698310208405636) (lf 3178821) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1450155) (lf 112162400469046) (lf 1450155) (lf 1450155)) (node (lf 59928820162629) (lf 1062965521945559082) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040960235) (lf 1044926383753330726) (lf 16040960235) (lf 16040960235))) (node (node (lf 12013723795) (lf 3408249) (lf 12013723795) (lf 12013723795)) (node (lf 3557187605) (lf 918844280247222312) (lf 3557187605) (lf 3557187605)) (node (lf 64327135043605) (lf 1099005866588143720) (lf 64327135043605) (lf 64327135043605)) (node (lf 13577312605488242360368) (lf 801730898994544676) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 7969714099905612644488) (lf 954862082686615587) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 94298575369917379513745432) (lf 950360685572194312) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1007643) (lf 801715505831755784) (lf 1007643) (lf 1007643)) (node (lf 8523833403) (lf 8707746005082144538672) (lf 8523833403) (lf 8523833403))))) (node (node (node (node (lf 155655) (lf 17249067259) (lf 140749434388530) (lf 155655)) (node (lf 88521357615247) (lf 109960827043856) (lf 88521357615247) (lf 88521357615247)) (node (lf 138001260109995) (lf 1004399483322499084) (lf 138001260109995) (lf 138001260109995)) (node (lf 794717) (lf 6272532573176966791180) (lf 794717) (lf 794717))) (node (node (lf 79791760605864921497911300) (lf 3260709) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57727112241161) (lf 105563719991326) (lf 57727112241161) (lf 57727112241161)) (node (lf 15503794375) (lf 17181696160) (lf 15503794375) (lf 15503794375)) (node (lf 16443580645) (lf 1153055654555844622) (lf 16443580645) (lf 16443580645))) (node (node (lf 13892706443) (lf 3490127) (lf 13892706443) (lf 13892706443)) (node (lf 1450033) (lf 139650862661696) (lf 1450033) (lf 1450033)) (node (lf 8707854107422429315212) (lf 140752455073840) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 130307497500845) (lf 1098975076840013872) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 810731505810817156) (lf 10939924496) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702591025317) (lf 7527136375461634375738) (lf 134702591025317) (lf 134702591025317)) (node (lf 581655) (lf 6789041405042750504968) (lf 581655) (lf 581655)) (node (lf 16577896691) (lf 9003074047650059616292) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 1597587) (lf 3187075) (lf 1153051259327840312) (lf 1597587)) (node (lf 1008894837821472912) (lf 7527109330774125920272) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 12550856863) (lf 950350790370050062) (lf 12550856863) (lf 12550856863)) (node (lf 1843297) (lf 738667310071709708) (lf 1843297) (lf 1843297))) (node (node (lf 900803498022609028) (lf 3309867) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1342130966965346338) (lf 14227767336) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 99135754527523827993837576) (lf 1004396186532397094) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16577798375) (lf 9002812830075578630164) (lf 16577798375) (lf 16577798375))) (node (node (lf 44533509398537) (lf 3375457) (lf 44533509398537) (lf 44533509398537)) (node (lf 132504104607917) (lf 131955623329876) (lf 132504104607917) (lf 132504104607917)) (node (lf 53331750412365) (lf 122607895183416) (lf 53331750412365) (lf 53331750412365)) (node (lf 13503584177088541540430) (lf 127554087092304) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 10671546515) (lf 12080930868) (lf 10671546515) (lf 10671546515)) (node (lf 101717107957927) (lf 8855355995265201438784) (lf 101717107957927) (lf 101717107957927)) (node (lf 2023575) (lf 1071944681372106760) (lf 2023575) (lf 2023575)) (node (lf 134706416615636) (lf 140748629082150) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 13221568645) (lf 3293449) (lf 1099009158747635792) (lf 13221568645)) (node (lf 10773132748219717271556) (lf 11543969816) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 17248559281) (lf 950352989795991572) (lf 17248559281) (lf 17248559281)) (node (lf 942181) (lf 8560172032700990390284) (lf 942181) (lf 942181))) (node (node (lf 1206973497100812292) (lf 3522871) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 130303739125901) (lf 102266661453876) (lf 130303739125901) (lf 130303739125901)) (node (lf 1663051) (lf 1099000915765919782) (lf 1663051) (lf 1663051)) (node (lf 132506789388489) (lf 90170691551268) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 792713258540826760) (lf 3342701) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 133603213631667) (lf 954862082686615592) (lf 133603213631667) (lf 133603213631667)) (node (lf 53331750363153) (lf 127550328823888) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129856946281) (lf 747687703466000420) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 88520954929289) (lf 14228414548) (lf 88520954929289) (lf 88520954929289)) (node (lf 4362543159) (lf 116009215262728) (lf 4362543159) (lf 4362543159)) (node (lf 15101272265) (lf 6789167505832317108232) (lf 15101272265) (lf 15101272265)) (node (lf 1144050111280365750) (lf 9003056036550084984874) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 13355786375) (lf 3326229) (lf 13355786375) (lf 13355786375)) (node (lf 10847144904496058220550) (lf 954857689203769368) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 117111747322053) (lf 116009618112550) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925315) (lf 87970460336142) (lf 1925315) (lf 1925315))) (node (node (lf 918828891447050372) (lf 3342661) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11879637135) (lf 131953610063926) (lf 11879637135) (lf 11879637135)) (node (lf 59928551661581) (lf 950357389721616432) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846282987) (lf 140748629737510) (lf 16846282987) (lf 16846282987))) (node (node (lf 46730922074131) (lf 3506553) (lf 46730922074131) (lf 46730922074131)) (node (lf 3825639461) (lf 954875282731991116) (lf 3825639461) (lf 3825639461)) (node (lf 134704738771093) (lf 1071986467847127148) (lf 134704738771093) (lf 134704738771093)) (node (lf 132507192107185) (lf 8560118002699601379364) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 7969822190145161560200) (lf 927848738104918074) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 106115288703129) (lf 116007604191240) (lf 106115288703129) (lf 106115288703129)) (node (lf 1810635) (lf 8707691939896383438856) (lf 1810635) (lf 1810635)) (node (lf 16846315707) (lf 1071953475720052784) (lf 16846315707) (lf 16846315707))))) (node (node (node (node (lf 1138821) (lf 17114816751) (lf 882806687403638840) (lf 1138821)) (node (lf 8191075032088930599054) (lf 131951059927056) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 483381) (lf 950367282910494732) (lf 483381) (lf 483381)) (node (lf 15101305045) (lf 8559928838321111941132) (lf 15101305045) (lf 15101305045))) (node (node (lf 84122371432583) (lf 3211559) (lf 84122371432583) (lf 84122371432583)) (node (lf 31338833158153) (lf 116558836432926) (lf 31338833158153) (lf 31338833158153)) (node (lf 8486430125394151096454) (lf 1004399484933111844) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906676933) (lf 1044923084413141012) (lf 15906676933) (lf 15906676933))) (node (node (lf 13892837519) (lf 3391829) (lf 13892837519) (lf 13892837519)) (node (lf 62126769446929) (lf 123158724870216) (lf 62126769446929) (lf 62126769446929)) (node (lf 61028197556295) (lf 116010422763570) (lf 61028197556295) (lf 61028197556295)) (node (lf 1080994218401956012) (lf 1044932980823097394) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 954862087049461892) (lf 10939990040) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1098979476296319140) (lf 9371810782835944980538) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1827033) (lf 6789068426640514777096) (lf 1827033) (lf 1827033)) (node (lf 16577880243) (lf 792724799251415078) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1409359877) (lf 3252619) (lf 1062957271447371844) (lf 1409359877)) (node (lf 1008911880453030032) (lf 7527136352371890192400) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 17114292383) (lf 950357387439915022) (lf 17114292383) (lf 17114292383)) (node (lf 1585320401457348688) (lf 765688907835981836) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 2885787659) (lf 3244337) (lf 2885787659) (lf 2885787659)) (node (lf 12550774955) (lf 12081004596) (lf 12550774955) (lf 12550774955)) (node (lf 110514274869385) (lf 1004400584578973734) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911047) (lf 1044916484390387732) (lf 16040911047) (lf 16040911047))) (node (node (lf 79724190736521) (lf 3490145) (lf 79724190736521) (lf 79724190736521)) (node (lf 1466419) (lf 139654083887216) (lf 1466419) (lf 1466419)) (node (lf 62127843434569) (lf 1062972119954849848) (lf 62127843434569) (lf 62127843434569)) (node (lf 16175194343) (lf 17181179984) (lf 16175194343) (lf 16175194343))) (node (node (lf 6715326495144419672198) (lf 13087719478) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12416639127) (lf 8855446067257749012544) (lf 12416639127) (lf 12416639127)) (node (lf 5973385289) (lf 6493992579054663139336) (lf 5973385289) (lf 5973385289)) (node (lf 134705476960436) (lf 1153051258119880742) (lf 134705476960436) (lf 134705476960436)))) (node (node (node (lf 11074183301) (lf 3260685) (lf 9003074085033454960744) (lf 11074183301)) (node (lf 10773348927598900822020) (lf 105563317338136) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1153027619828400288) (lf 950360686377500692) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 942187) (lf 8707908114877520871436) (lf 942187) (lf 942187))) (node (node (lf 1207006482650996740) (lf 3277117) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 130303739076749) (lf 113261777895476) (lf 130303739076749) (lf 130303739076749)) (node (lf 13758980235) (lf 1004399485335765034) (lf 13758980235) (lf 13758980235)) (node (lf 128108541542600) (lf 1098968479770247204) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1204243) (lf 3408241) (lf 1204243) (lf 1204243)) (node (lf 8929061901273753084066) (lf 864793387331960872) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 101553901350691461164236816) (lf 130856044576848) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 62129856913457) (lf 765702101975515172) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 101715631349909) (lf 16107724912) (lf 101715631349909) (lf 101715631349909)) (node (lf 35737953542169) (lf 950350789967396872) (lf 35737953542169) (lf 35737953542169)) (node (lf 1007709) (lf 6789194527430081380360) (lf 1007709) (lf 1007709)) (node (lf 1693418338862694456) (lf 828759093828583472) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 11208417415) (lf 3473689) (lf 11208417415) (lf 11208417415)) (node (lf 15503646887) (lf 7084369463003828371480) (lf 15503646887) (lf 15503646887)) (node (lf 117111478853765) (lf 116010289201200) (lf 117111478853765) (lf 117111478853765)) (node (lf 1597603) (lf 747675608838094862) (lf 1597603) (lf 1597603))) (node (node (lf 43432789811215) (lf 3408201) (lf 43432789811215) (lf 43432789811215)) (node (lf 16040468623) (lf 112162668904506) (lf 16040468623) (lf 16040468623)) (node (lf 100344827939109294114897932) (lf 950367285326413872) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9224444023324234301610) (lf 93469226434602) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10182836929063844724740) (lf 3391869) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 64325255864357) (lf 9371765743541136310324) (lf 64325255864357) (lf 64325255864357)) (node (lf 8117540287063797563540) (lf 140753462091886) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 141303419347177) (lf 882795692287361060) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 3959676955) (lf 1144021520621748288) (lf 3959676955) (lf 3959676955)) (node (lf 105565532897432) (lf 1062965519663857672) (lf 105565532897432) (lf 105565532897432)) (node (lf 2056415) (lf 882780299124572168) (lf 2056415) (lf 2056415)) (node (lf 958573) (lf 8781695110963702595632) (lf 958573) (lf 958573))))) (node (node (node (node (lf 1138823) (lf 141304358772929) (lf 1062950674377605176) (lf 1138823)) (node (lf 106113677910161) (lf 900799095143464976) (lf 106113677910161) (lf 106113677910161)) (node (lf 1581243) (lf 1062965519932293132) (lf 1581243) (lf 1581243)) (node (lf 794719) (lf 747685508469276684) (lf 794719) (lf 794719))) (node (node (lf 110510650499205) (lf 3375401) (lf 110510650499205) (lf 110510650499205)) (node (lf 57728186064937) (lf 1409064) (lf 57728186064937) (lf 57728186064937)) (node (lf 40136939708425) (lf 116009483239460) (lf 40136939708425) (lf 40136939708425)) (node (lf 15369543845) (lf 738671708118220820) (lf 15369543845) (lf 15369543845))) (node (node (lf 26939175854093) (lf 3408215) (lf 26939175854093) (lf 26939175854093)) (node (lf 1369155863667154960) (lf 116561923440716) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 100949364644900102929465358) (lf 1071972721737187378) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 69826572574827) (lf 140749435043890) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 2080579607) (lf 900827138058944536) (lf 2080579607) (lf 2080579607)) (node (lf 1499191) (lf 7822347331036307374138) (lf 1499191) (lf 1499191)) (node (lf 1728711) (lf 765699906710355976) (lf 1728711) (lf 1728711)) (node (lf 958579) (lf 828753596270444582) (lf 958579) (lf 958579)))) (node (node (node (lf 2483134469) (lf 3350935) (lf 9003056050843736145988) (lf 2483134469)) (node (lf 417827) (lf 7527172381168909221904) (lf 417827) (lf 417827)) (node (lf 2089119) (lf 1044957718626762766) (lf 2089119) (lf 2089119)) (node (lf 141302345441441) (lf 8560081960708442816524) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 11476770955) (lf 3227955) (lf 11476770955) (lf 11476770955)) (node (lf 129205167038635) (lf 13423181896) (lf 129205167038635) (lf 129205167038635)) (node (lf 128106595131529) (lf 1004410480183771174) (lf 128106595131529) (lf 128106595131529)) (node (lf 9076870068535266164902) (lf 1153051256911921172) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 97316511015049) (lf 3228003) (lf 97316511015049) (lf 97316511015049)) (node (lf 92487031301390908245950482) (lf 954849988058611742) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 62127843434513) (lf 1099000916973879352) (lf 62127843434513) (lf 62127843434513)) (node (lf 140203773485263) (lf 140753058922600) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10330428896601853558792) (lf 12885426211) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 16577388723) (lf 8855365009061525962828) (lf 16577388723) (lf 16577388723)) (node (lf 794713) (lf 8781388844198808289288) (lf 794713) (lf 794713)) (node (lf 974903) (lf 8707691958588081111082) (lf 974903) (lf 974903)))) (node (node (node (lf 1105927) (lf 3293455) (lf 1153055660864077932) (lf 1105927)) (node (lf 810742502000967812) (lf 116558433779736) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1630403) (lf 1044951121959649300) (lf 1630403) (lf 1630403)) (node (lf 1990885) (lf 1153051256375050252) (lf 1990885) (lf 1990885))) (node (node (lf 95117487743109) (lf 3473729) (lf 95117487743109) (lf 95117487743109)) (node (lf 1062946280693907596) (lf 139650057355316) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8634004080183119200394) (lf 950367284923760682) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449976939) (lf 801732003874881574) (lf 7449976939) (lf 7449976939))) (node (node (lf 10134659219) (lf 3506545) (lf 10134659219) (lf 10134659219)) (node (lf 1482805) (lf 918839882200645672) (lf 1482805) (lf 1482805)) (node (lf 1728707) (lf 17181696080) (lf 1728707) (lf 1728707)) (node (lf 62129722499121) (lf 8707655926492527198244) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 119307817394313) (lf 918841536971112478) (lf 119307817394313) (lf 119307817394313)) (node (lf 35737953443865) (lf 950356287525617672) (lf 35737953443865) (lf 35737953443865)) (node (lf 1007699) (lf 8707655911099364409352) (lf 1007699) (lf 1007699)) (node (lf 2056315) (lf 9002839867066505691184) (lf 2056315) (lf 2056315)))) (node (node (node (lf 22541666164743) (lf 3408159) (lf 22541666164743) (lf 22541666164743)) (node (lf 31338833174565) (lf 7527136356769936703512) (lf 31338833174565) (lf 31338833174565)) (node (lf 7822338331541218279556) (lf 116010826072120) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047258181) (lf 792711605111881742) (lf 7047258181) (lf 7047258181))) (node (node (lf 9731956875) (lf 3375437) (lf 9731956875) (lf 9731956875)) (node (lf 1400975) (lf 131953878499386) (lf 1400975) (lf 1400975)) (node (lf 130306960629957) (lf 1044957720908464176) (lf 130306960629957) (lf 130306960629957)) (node (lf 7584194637) (lf 140748898172970) (lf 7584194637) (lf 7584194637))) (node (node (lf 10182981059645284720644) (lf 3359103) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 64324987297813) (lf 7084387493895012302902) (lf 64324987297813) (lf 64324987297813)) (node (lf 729171) (lf 720652915320127496) (lf 729171) (lf 729171)) (node (lf 1153054011731837160) (lf 1071946878650286116) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 12550627475) (lf 7084234350616960499728) (lf 12550627475) (lf 12550627475)) (node (lf 3959775259) (lf 140752454746120) (lf 3959775259) (lf 3959775259)) (node (lf 1728667) (lf 1098953083654373384) (lf 1728667) (lf 1728667)) (node (lf 2089087) (lf 9003074054247129382960) (lf 2089087) (lf 2089087)))))) (node (node (node (node (node (lf 155653) (lf 14093884496544902529118) (lf 8707691962986127622194) (lf 155653)) (node (lf 1288081172555055126) (lf 100065222246416) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 12550758555) (lf 1004393985764278284) (lf 12550758555) (lf 12550758555)) (node (lf 1810525) (lf 1153051256106614792) (lf 1810525) (lf 1810525))) (node (node (lf 40134926082057) (lf 3178789) (lf 40134926082057) (lf 40134926082057)) (node (lf 57727649128487) (lf 98966650126366) (lf 57727649128487) (lf 57727649128487)) (node (lf 5302198343) (lf 129756533358700) (lf 5302198343) (lf 5302198343)) (node (lf 7852564517) (lf 1071934784022380558) (lf 7852564517) (lf 7852564517))) (node (node (lf 13892722831) (lf 3408207) (lf 13892722831) (lf 13892722831)) (node (lf 16040386703) (lf 116561118134336) (lf 16040386703) (lf 16040386703)) (node (lf 990904631520952460) (lf 1099000916437008432) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 132507057823949) (lf 1044931881311469616) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 117108257235077) (lf 3506559) (lf 117108257235077) (lf 117108257235077)) (node (lf 134702322573477) (lf 9371810780636921724982) (lf 134702322573477) (lf 134702322573477)) (node (lf 679959) (lf 1152998479547695112) (lf 679959) (lf 679959)) (node (lf 1153054011597586608) (lf 9003056033251550101540) (lf 1153054011597586608) (lf 1153054011597586608)))) (node (node (node (lf 1335435) (lf 1157564758318907584) (lf 9003056044246666379320) (lf 1335435)) (node (lf 123708011454617) (lf 7527082309176361648144) (lf 123708011454617) (lf 123708011454617)) (node (lf 2089153) (lf 950340894765252622) (lf 2089153) (lf 2089153)) (node (lf 1827023) (lf 87970326118412) (lf 1827023) (lf 1827023))) (node (node (lf 900799099506311300) (lf 3195179) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 89464347826477860678565896) (lf 13422362664) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 57729796874249) (lf 140751649669156) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274535) (lf 8560081965106489327636) (lf 7047274535) (lf 7047274535))) (node (node (lf 26939175837705) (lf 3473755) (lf 26939175837705) (lf 26939175837705)) (node (lf 16174817457) (lf 123159127523406) (lf 16174817457) (lf 16174817457)) (node (lf 1071978770998018190) (lf 1004410481391730744) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 13503584177088541573222) (lf 140749837697080) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 10671562903) (lf 1335336) (lf 10671562903) (lf 10671562903)) (node (lf 93696104703966975552176150) (lf 8855337980866691924032) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1826967) (lf 87970057682952) (lf 1826967) (lf 1826967)) (node (lf 7852433461) (lf 1062940778772955174) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 9463472261) (lf 3211529) (lf 140753058463824) (lf 9463472261)) (node (lf 1351717) (lf 8855364976076177129488) (lf 1351717) (lf 1351717)) (node (lf 12953526449) (lf 950349691261059092) (lf 12953526449) (lf 12953526449)) (node (lf 1153045214564909216) (lf 8560117989505461846028) (lf 1153045214564909216) (lf 1153045214564909216))) (node (node (lf 13624500363) (lf 3408183) (lf 13624500363) (lf 13624500363)) (node (lf 130304007577771) (lf 16107536496) (lf 130304007577771) (lf 130304007577771)) (node (lf 8560262138234951729288) (lf 1062972118746890278) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7047028777) (lf 801730904363253796) (lf 7047028777) (lf 7047028777))) (node (node (lf 97317584773257) (lf 3195245) (lf 97317584773257) (lf 97317584773257)) (node (lf 102816485367955) (lf 837768490630152232) (lf 102816485367955) (lf 102816485367955)) (node (lf 53331750395921) (lf 1062965523690389572) (lf 53331750395921) (lf 53331750395921)) (node (lf 17114718415) (lf 140753864228980) (lf 17114718415) (lf 17114718415))) (node (node (lf 88520954929301) (lf 13423370312) (lf 88520954929301) (lf 88520954929301)) (node (lf 3825655861) (lf 1004379691844468744) (lf 3825655861) (lf 3825655861)) (node (lf 15101272277) (lf 8560036922513145774088) (lf 15101272277) (lf 15101272277)) (node (lf 17114783975) (lf 1062942977796210730) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 9597689991) (lf 3227925) (lf 9597689991) (lf 9597689991)) (node (lf 1368103) (lf 819738698689347608) (lf 1368103) (lf 1368103)) (node (lf 97926681079912863791333380) (lf 140751649538068) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892547) (lf 792721504877281294) (lf 1892547) (lf 1892547))) (node (node (lf 918813498284261508) (lf 3227973) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11879669903) (lf 113261912113206) (lf 11879669903) (lf 11879669903)) (node (lf 44535388872717) (lf 1071972721200316458) (lf 44535388872717) (lf 44535388872717)) (node (lf 16846266603) (lf 1062940782262845478) (lf 16846266603) (lf 16846266603))) (node (node (lf 12013756563) (lf 3424633) (lf 12013756563) (lf 12013756563)) (node (lf 7852171315) (lf 1080980466318344232) (lf 7852171315) (lf 7852171315)) (node (lf 102762974726248130400632900) (lf 1099005867393450088) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13577312604388730732592) (lf 9002812838871671652388) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 7969822190145161576596) (lf 878307492667850806) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 106115288719541) (lf 1004403881100640264) (lf 106115288719541) (lf 106115288719541)) (node (lf 104576584825608356753915930) (lf 7231952413996934955016) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17114816755) (lf 1153029268558086192) (lf 17114816755) (lf 17114816755))))) (node (node (node (node (lf 155659) (lf 141304358953199) (lf 1153049059901898802) (lf 155659)) (node (lf 10805829787) (lf 112159850332176) (lf 10805829787) (lf 10805829787)) (node (lf 1126002723126591642) (lf 950357387305697292) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6241820749) (lf 6493893502061884063756) (lf 6241820749) (lf 6241820749))) (node (node (lf 79791760605869319544422404) (lf 3309861) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 31339370061861) (lf 109961766567966) (lf 31339370061861) (lf 31339370061861)) (node (lf 13490512007) (lf 950350791846445092) (lf 13490512007) (lf 13490512007)) (node (lf 15638241477) (lf 747685509006147604) (lf 15638241477) (lf 15638241477))) (node (node (lf 10671480967) (lf 3539279) (lf 10671480967) (lf 10671480967)) (node (lf 35737416572945) (lf 112163608428616) (lf 35737416572945) (lf 35737416572945)) (node (lf 1062970472097415308) (lf 950360688390766642) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1080994218402152652) (lf 140749300826160) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 954846693886673028) (lf 9664225296) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 134702591025301) (lf 7822284280641524072506) (lf 134702591025301) (lf 134702591025301)) (node (lf 974871) (lf 639585919246123016) (lf 974871) (lf 974871)) (node (lf 16846332147) (lf 1153051257985663012) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 7158066364012550996100) (lf 3195139) (lf 1153052358839484472) (lf 7158066364012550996100)) (node (lf 1008911880453079192) (lf 7822257235954015617040) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 17114292407) (lf 1004393985898496014) (lf 17114292407) (lf 17114292407)) (node (lf 12986944728738600517712) (lf 8560027917512914272268) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1138699) (lf 3326251) (lf 1138699) (lf 1138699)) (node (lf 1342130965958639626) (lf 15033172008) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 99135754527527676485877768) (lf 950356289538883622) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638257863) (lf 1153019371074240532) (lf 15638257863) (lf 15638257863))) (node (node (lf 10035389090457605750796) (lf 3408225) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 132503030833297) (lf 139652204838996) (lf 132503030833297) (lf 132503030833297)) (node (lf 62127843434573) (lf 1044951124375568440) (lf 62127843434573) (lf 62127843434573)) (node (lf 140203907735787) (lf 129753110380624) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 12282159251) (lf 12214255651) (lf 12282159251) (lf 12282159251)) (node (lf 101717107957911) (lf 8265069192104676802624) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798002143725928598) (lf 1098966279136378888) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 134706416615604) (lf 8707908129171172032550) (lf 134706416615604) (lf 134706416615604)))) (node (node (node (lf 10000375941) (lf 3178765) (lf 140753461166160) (lf 10000375941)) (node (lf 10773348927599102173218) (lf 98966247473176) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 17248559265) (lf 950356288330924052) (lf 17248559265) (lf 17248559265)) (node (lf 827459) (lf 1044912086343876620) (lf 827459) (lf 827459))) (node (node (lf 9887797105876965343236) (lf 3277113) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 97318390243469) (lf 105565196386356) (lf 97318390243469) (lf 97318390243469)) (node (lf 5302231115) (lf 140751649685542) (lf 5302231115) (lf 5302231115)) (node (lf 1080992019110461640) (lf 1044925284241702948) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 792721505079378060) (lf 3162479) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 133602945163411) (lf 837769590141796392) (lf 133602945163411) (lf 133602945163411)) (node (lf 62127843385361) (lf 127557509644368) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129856946257) (lf 8560036937906308562980) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 101715631349911) (lf 14228676692) (lf 101715631349911) (lf 101715631349911)) (node (lf 31339772715033) (lf 122606285029384) (lf 31339772715033) (lf 31339772715033)) (node (lf 15101272217) (lf 7231889363602151653384) (lf 15101272217) (lf 15101272217)) (node (lf 7852597305) (lf 1153049059365027882) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 10134610055) (lf 3375385) (lf 10134610055) (lf 10134610055)) (node (lf 88859811120682653817520134) (lf 1008900884732313624) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125907840344261) (lf 122606687879206) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925283) (lf 1044923084010487822) (lf 1925283) (lf 1925283))) (node (node (lf 918828891648401540) (lf 3211591) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16040468647) (lf 139650191573046) (lf 16040468647) (lf 16040468647)) (node (lf 100344237589254090412032012) (lf 1004400585250062384) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040943819) (lf 792727003643379754) (lf 16040943819) (lf 16040943819))) (node (node (lf 46732801122323) (lf 3539321) (lf 46732801122323) (lf 46732801122323)) (node (lf 3825639445) (lf 1080976072298594380) (lf 3825639445) (lf 3825639445)) (node (lf 121510330671253) (lf 1099008065611399276) (lf 121510330671253) (lf 121510330671253)) (node (lf 141303419363561) (lf 8707691955289546227748) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1269787) (lf 1008908577555300387) (lf 1269787) (lf 1269787)) (node (lf 105565532897460) (lf 74773166686216) (lf 105565532897460) (lf 105565532897460)) (node (lf 2056413) (lf 8781478916191355863048) (lf 2056413) (lf 2056413)) (node (lf 16846250171) (lf 1098975073886928944) (lf 16846250171) (lf 16846250171))))) (node (node (node (node (lf 1204357) (lf 9445881521099734106334) (lf 8707746009480191049784) (lf 1204357)) (node (lf 88521357598865) (lf 139647641436176) (lf 88521357598865) (lf 88521357598865)) (node (lf 532533) (lf 116007872626700) (lf 532533) (lf 532533)) (node (lf 15101305037) (lf 8781289767206029213708) (lf 15101305037) (lf 15101305037))) (node (node (lf 110510650499207) (lf 3227943) (lf 110510650499207) (lf 110510650499207)) (node (lf 57728185999397) (lf 123155906297886) (lf 57728185999397) (lf 57728185999397)) (node (lf 1646665) (lf 950357388916310052) (lf 1646665) (lf 1646665)) (node (lf 15906676901) (lf 140748226986004) (lf 15906676901) (lf 15906676901))) (node (node (lf 7600770206283894702214) (lf 3473749) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1369129474381381648) (lf 131954818023496) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 61028197523471) (lf 1044951123972915250) (lf 61028197523471) (lf 61028197523471)) (node (lf 1067481769849749676) (lf 1062947379332612146) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 954862087250813060) (lf 13087473688) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1098979476296319124) (lf 7822320309438543102010) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1777863) (lf 666607517010395144) (lf 1777863) (lf 1777863)) (node (lf 16846315699) (lf 8560081975002093977638) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 2483101701) (lf 3260675) (lf 1098986069003206724) (lf 2483101701)) (node (lf 303139) (lf 7600923328666862616592) (lf 303139) (lf 303139)) (node (lf 1499295) (lf 950360685974847502) (lf 1499295) (lf 1499295)) (node (lf 1585320401457315920) (lf 8560054939110678544396) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 2885804043) (lf 3309873) (lf 2885804043) (lf 2885804043)) (node (lf 11611234443) (lf 12215222326) (lf 11611234443) (lf 11611234443)) (node (lf 128106595147913) (lf 950360687585460262) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911015) (lf 140747421122580) (lf 16040911015) (lf 16040911015))) (node (node (lf 88520417992845) (lf 3514795) (lf 88520417992845) (lf 88520417992845)) (node (lf 32439284441139) (lf 810734797835272222) (lf 32439284441139) (lf 32439284441139)) (node (lf 44535523123217) (lf 1071972722139840568) (lf 44535523123217) (lf 44535523123217)) (node (lf 140203907735759) (lf 1062977066146562152) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1253401) (lf 12482723875) (lf 1253401) (lf 1253401)) (node (lf 16577405111) (lf 7600977402648716738632) (lf 16577405111) (lf 16577405111)) (node (lf 729173) (lf 6789140484234552836104) (lf 729173) (lf 729173)) (node (lf 2023543) (lf 6789194546121779052586) (lf 2023543) (lf 2023543)))) (node (node (node (lf 13221666949) (lf 3293453) (lf 1153051262549065832) (lf 13221666949)) (node (lf 99517413499013) (lf 109961363914776) (lf 99517413499013) (lf 99517413499013)) (node (lf 565315) (lf 1004403881905946644) (lf 565315) (lf 565315)) (node (lf 106994141370981130044981282) (lf 8781695091172493295628) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 95117487743115) (lf 3350935) (lf 95117487743115) (lf 95117487743115)) (node (lf 792728653582860428) (lf 116560312827956) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 15772278987) (lf 950357389318963242) (lf 15772278987) (lf 15772278987)) (node (lf 131957033582792) (lf 140748495519780) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 1812111379) (lf 3441009) (lf 1812111379) (lf 1812111379)) (node (lf 8929043885775664726162) (lf 900822184887795752) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1728595) (lf 134154579509328) (lf 1728595) (lf 1728595)) (node (lf 62129856716849) (lf 6789194542823244169252) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 101715094446217) (lf 17047249022) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362543157) (lf 1004393985495842824) (lf 4362543157) (lf 4362543157)) (node (lf 761883) (lf 7231916385199915925512) (lf 761883) (lf 761883)) (node (lf 13872483031964266987576) (lf 8560118009296671146032) (lf 13872483031964266987576) (lf 13872483031964266987576)))) (node (node (node (lf 13356032135) (lf 3490073) (lf 13356032135) (lf 13356032135)) (node (lf 15503515783) (lf 7084387477402337886232) (lf 15503515783) (lf 15503515783)) (node (lf 125908377247941) (lf 122607358967856) (lf 125908377247941) (lf 125908377247941)) (node (lf 8929278100447367282850) (lf 1153012773601722382) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9961376916589078724614) (lf 3424585) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1400999) (lf 113262180548666) (lf 1400999) (lf 1400999)) (node (lf 130305886871749) (lf 1004410480854859824) (lf 130305886871749) (lf 130305886871749)) (node (lf 1941613) (lf 1044928582776586282) (lf 1941613) (lf 1941613))) (node (node (lf 10182981059645284720658) (lf 3416479) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 3557072917) (lf 7822284277342989189172) (lf 3557072917) (lf 3557072917)) (node (lf 9003002018649834406036) (lf 140753864646772) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507057856689) (lf 8560172045895129923620) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10671579283) (lf 918844288233209928) (lf 10671579283) (lf 10671579283)) (node (lf 105565532881048) (lf 1071972718918615048) (lf 105565532881048) (lf 105565532881048)) (node (lf 1826971) (lf 1044909887320621064) (lf 1826971) (lf 1826971)) (node (lf 958557) (lf 9003056039848619868208) (lf 958557) (lf 958557))))) (node (node (node (node (lf 1204359) (lf 141303419248833) (lf 1071957873766563896) (lf 1204359)) (node (lf 123705863954577) (lf 927820693310341136) (lf 123705863954577) (lf 123705863954577)) (node (lf 17114341563) (lf 1071972719187050508) (lf 17114341563) (lf 17114341563)) (node (lf 778319) (lf 765699906978791436) (lf 778319) (lf 778319))) (node (node (lf 110511187370117) (lf 3424553) (lf 110511187370117) (lf 110511187370117)) (node (lf 57727649128457) (lf 12080021544) (lf 57727649128457) (lf 57727649128457)) (node (lf 57729259986953) (lf 1044951123033391140) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892455) (lf 8560027921910960783380) (lf 1892455) (lf 1892455))) (node (node (lf 44531361898509) (lf 3424599) (lf 44531361898509) (lf 44531361898509)) (node (lf 11216124835161333628944) (lf 123158993305676) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 100949364644899552838074382) (lf 1098994319501459506) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 69826572574823) (lf 101165807829048) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1677910023) (lf 927848735823216664) (lf 1677910023) (lf 1677910023)) (node (lf 31339772796967) (lf 8855364999165921312826) (lf 31339772796967) (lf 31339772796967)) (node (lf 2023635) (lf 792721504474628104) (lf 2023635) (lf 2023635)) (node (lf 958565) (lf 8560118003799113007142) (lf 958565) (lf 958565)))) (node (node (node (lf 4630618117) (lf 3416479) (lf 1153055658179723332) (lf 4630618117)) (node (lf 1351843) (lf 7600959357463881646096) (lf 1351843) (lf 1351843)) (node (lf 1144019870952112286) (lf 1062965520066510862) (lf 1144019870952112286) (lf 1144019870952112286)) (node (lf 1153045214564942040) (lf 1153018271025725452) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 13624254603) (lf 3277107) (lf 13624254603) (lf 13624254603)) (node (lf 15772115115) (lf 13691617356) (lf 15772115115) (lf 15772115115)) (node (lf 128107668906121) (lf 116009617457190) (lf 128107668906121) (lf 128107668906121)) (node (lf 1908841) (lf 1153055654958497812) (lf 1908841) (lf 1908841))) (node (node (lf 97317584773263) (lf 3342691) (lf 97317584773263) (lf 97317584773263)) (node (lf 92487031319405306755432466) (lf 102266124582952) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 53331750395977) (lf 140751649833016) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114718443) (lf 1071986464424575084) (lf 17114718443) (lf 17114718443))) (node (node (lf 10330573028832560988180) (lf 12886237248) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12282290327) (lf 8265096221399022469198) (lf 12282290327) (lf 12282290327)) (node (lf 6510288921) (lf 1153011673687425032) (lf 6510288921) (lf 6510288921)) (node (lf 8523800679) (lf 1153022671085568042) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1006706695) (lf 3326223) (lf 1006706695) (lf 1006706695)) (node (lf 1026919682631049378) (lf 123155503644696) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1663171) (lf 1044957719029415956) (lf 1663171) (lf 1663171)) (node (lf 1876163) (lf 1153055654421626892) (lf 1876163) (lf 1876163))) (node (node (lf 112709673787525) (lf 3506497) (lf 112709673787525) (lf 112709673787525)) (node (lf 1062944631225090188) (lf 102266795671606) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1679437) (lf 116009885892650) (lf 1679437) (lf 1679437)) (node (lf 7315742763) (lf 828753601639153702) (lf 7315742763) (lf 7315742763))) (node (node (lf 10403094675) (lf 3539313) (lf 10403094675) (lf 10403094675)) (node (lf 3825639475) (lf 954868679756480552) (lf 3825639475) (lf 3825639475)) (node (lf 1990867) (lf 1062977069569114216) (lf 1990867) (lf 1990867)) (node (lf 62129454063665) (lf 9002803831672416895012) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 119309428072601) (lf 954870333990141982) (lf 119309428072601) (lf 119309428072601)) (node (lf 4362543145) (lf 1004399483054063624) (lf 4362543145) (lf 4362543145)) (node (lf 679963) (lf 9002803816279254106120) (lf 679963) (lf 679963)) (node (lf 1040507) (lf 1153022671488221232) (lf 1040507) (lf 1040507)))) (node (node (node (lf 40134925950981) (lf 3440927) (lf 40134925950981) (lf 40134925950981)) (node (lf 22542605918217) (lf 7822320290746845429784) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412634141899923931268) (lf 122607895838776) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258149) (lf 1153018271159943182) (lf 7047258149) (lf 7047258149))) (node (node (lf 9731956871) (lf 3391821) (lf 9731956871) (lf 9731956871)) (node (lf 1958059) (lf 139650460008506) (lf 1958059) (lf 1958059)) (node (lf 121509793800333) (lf 1062965522348212272) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315693645) (lf 801737501433020464) (lf 7315693645) (lf 7315693645))) (node (node (lf 99516071190675) (lf 3383707) (lf 99516071190675) (lf 99516071190675)) (node (lf 101716973740197) (lf 7527109351664846848054) (lf 101716973740197) (lf 101716973740197)) (node (lf 729159) (lf 6493884492663606050824) (lf 729159) (lf 729159)) (node (lf 9445818464107210014896) (lf 1098968476817162276) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 12550627467) (lf 86871082516496) (lf 12550627467) (lf 12550627467)) (node (lf 8254873643) (lf 950340894631034892) (lf 8254873643) (lf 8254873643)) (node (lf 2056395) (lf 140746615816200) (lf 2056395) (lf 2056395)) (node (lf 14093884496544902529118) (lf 1153051258790969392) (lf 14093884496544902529118) (lf 14093884496544902529118)))))) (node (node (node (node (node (lf 548869) (lf 141304358985975) (lf 9002839868166017318962) (lf 548869)) (node (lf 1288081172555055118) (lf 102264245534736) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 16845856939) (lf 950352989259120652) (lf 16845856939) (lf 16845856939)) (node (lf 6510321749) (lf 1153055654153191432) (lf 6510321749) (lf 6510321749))) (node (node (lf 79790579942186610048679940) (lf 3195173) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 31338833174537) (lf 100066161770526) (lf 31338833174537) (lf 31338833174537)) (node (lf 98531217785703672605851654) (lf 130856044986478) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6778560549) (lf 140747018469390) (lf 6778560549) (lf 6778560549))) (node (node (lf 10671480971) (lf 3440975) (lf 10671480971) (lf 10671480971)) (node (lf 1958031) (lf 123158187999296) (lf 1958031) (lf 1958031)) (node (lf 1062962225558880396) (lf 140749300195376) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507057823917) (lf 1062946279820984368) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 117110136316053) (lf 3539327) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702322573461) (lf 9371900852629469298742) (lf 134702322573461) (lf 134702322573461)) (node (lf 778311) (lf 720654014831771656) (lf 778311) (lf 778311)) (node (lf 1990771) (lf 1153049058962374692) (lf 1990771) (lf 1990771)))) (node (node (node (lf 1597579) (lf 141303352131776) (lf 1153049060304551992) (lf 1597579)) (node (lf 123708011454609) (lf 7084387473004291375120) (lf 123708011454609) (lf 123708011454609)) (node (lf 17114341535) (lf 116009215311886) (lf 17114341535) (lf 17114341535)) (node (lf 2089183) (lf 1044923083876270092) (lf 2089183) (lf 2089183))) (node (node (lf 900803497552822404) (lf 3244331) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1400875) (lf 13690830888) (lf 1400875) (lf 1400875)) (node (lf 99135754527527676485877828) (lf 140752454975524) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449927719) (lf 8707655917696434176020) (lf 7449927719) (lf 7449927719))) (node (node (lf 44531361882121) (lf 3490139) (lf 44531361882121) (lf 44531361882121)) (node (lf 16174686353) (lf 139651802185806) (lf 16174686353) (lf 16174686353)) (node (lf 8781650092016033906830) (lf 101160640446520) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13503521126143666995278) (lf 107762877595716) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 10268893319) (lf 1597480) (lf 10268893319) (lf 10268893319)) (node (lf 11437512781245968597014) (lf 7600977398250670227520) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 2023623) (lf 1044923083607834632) (lf 2023623) (lf 2023623)) (node (lf 134706483601589) (lf 1071947978161913894) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 10000343173) (lf 3227913) (lf 1071986461069115472) (lf 10000343173)) (node (lf 55528894308389) (lf 86871619387416) (lf 55528894308389) (lf 55528894308389)) (node (lf 12953526433) (lf 950350790772703252) (lf 12953526433) (lf 12953526433)) (node (lf 843877) (lf 8707691942095406694412) (lf 843877) (lf 843877))) (node (node (lf 7453250302387237781643) (lf 3424567) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 95119232770189) (lf 17047060606) (lf 95119232770189) (lf 95119232770189)) (node (lf 1044953874296258696) (lf 1071972720931880998) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 108807456308923179341512744) (lf 828752502127525924) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 6493974569610265067656) (lf 3244397) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 133603213615283) (lf 864790088797028392) (lf 133603213615283) (lf 133603213615283)) (node (lf 62127843418129) (lf 1098994320709419076) (lf 62127843418129) (lf 62127843418129)) (node (lf 9372026984762366017742) (lf 6494001601647080685604) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 84122774184073) (lf 13691805772) (lf 84122774184073) (lf 84122774184073)) (node (lf 35737953558569) (lf 950337595827666952) (lf 35737953558569) (lf 35737953558569)) (node (lf 14564368585) (lf 8781397851398063046664) (lf 14564368585) (lf 14564368585)) (node (lf 17114783927) (lf 1098971775352045610) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 10134560903) (lf 3277077) (lf 10134560903) (lf 10134560903)) (node (lf 10846928731713944436742) (lf 837753097467265048) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 97926681115941660810297348) (lf 140752454844436) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892515) (lf 801728704132038670) (lf 1892515) (lf 1892515))) (node (node (lf 7527046280383705464964) (lf 3260741) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040468651) (lf 116560447045686) (lf 16040468651) (lf 16040468651)) (node (lf 59928820162573) (lf 1098994318964588586) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726091) (lf 1071947981517602854) (lf 15906726091) (lf 15906726091))) (node (node (lf 7748434236364146507923) (lf 3449251) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64324987412517) (lf 918833291573428276) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762089264516544363790356) (lf 140753059340392) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192107241) (lf 1153019372147982372) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7969822186296669536392) (lf 1008906378532012067) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 101717107974297) (lf 950367282642059272) (lf 101717107974297) (lf 101717107974297)) (node (lf 1827037) (lf 828737103596027912) (lf 1827037) (lf 1827037)) (node (lf 17114816747) (lf 1044931877553176624) (lf 17114816747) (lf 17114816747))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17249067255) (lf 9003074055346641010738) (lf 77978150488493595035746308)) (node (lf 10805829783) (lf 116557896908816) (lf 10805829783) (lf 10805829783)) (node (lf 4362559541) (lf 950360685840629772) (lf 4362559541) (lf 4362559541)) (node (lf 761941) (lf 6789041407241773760524) (lf 761941) (lf 761941))) (node (node (lf 79791760605869320014209030) (lf 3326245) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 26940786647049) (lf 112160789856286) (lf 26940786647049) (lf 26940786647049)) (node (lf 15503843527) (lf 1004393987374891044) (lf 15503843527) (lf 15503843527)) (node (lf 15638241445) (lf 792721505279934484) (lf 15638241445) (lf 15638241445))) (node (node (lf 113810124955783) (lf 3293521) (lf 113810124955783) (lf 113810124955783)) (node (lf 62126769446953) (lf 113263120072776) (lf 62126769446953) (lf 62126769446953)) (node (lf 1695823) (lf 1004403883919212594) (lf 1695823) (lf 1695823)) (node (lf 1080994218402152620) (lf 828760198708920370) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 954862087250813074) (lf 13087408144) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 134702322458773) (lf 8265006138411358617658) (lf 134702322458773) (lf 134702322458773)) (node (lf 103367511432038938879508502) (lf 1152999579059339272) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16443662515) (lf 1153055656032239652) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 1089541) (lf 3219847) (lf 1153055657374416952) (lf 1089541)) (node (lf 1008911880453079184) (lf 8855274904083629555728) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1532063) (lf 950352989393338382) (lf 1532063) (lf 1532063)) (node (lf 12986944728738600517712) (lf 747674509326467084) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1006739467) (lf 3178801) (lf 1006739467) (lf 1006739467)) (node (lf 10994736881380117200906) (lf 16107044904) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 99135754527527676485861384) (lf 1004399485067329574) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638257831) (lf 828743700665794580) (lf 15638257831) (lf 15638257831))) (node (node (lf 10035389090457605750792) (lf 3440993) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 132504104607889) (lf 131956428636256) (lf 132504104607889) (lf 132504104607889)) (node (lf 44535523155985) (lf 1044957721445335096) (lf 44535523155985) (lf 44535523155985)) (node (lf 16175194347) (lf 130852622024784) (lf 16175194347) (lf 16175194347))) (node (node (lf 10671546503) (lf 12215148598) (lf 10671546503) (lf 10671546503)) (node (lf 135802102669491) (lf 8855365002464456196160) (lf 135802102669491) (lf 135802102669491)) (node (lf 1777753) (lf 140748226887688) (lf 1777753) (lf 1777753)) (node (lf 134706416484532) (lf 8781695105466144456742) (lf 134706416484532) (lf 134706416484532)))) (node (node (node (lf 11074117765) (lf 3195149) (lf 140753863868496) (lf 11074117765)) (node (lf 10773348921001831055364) (lf 100065759117336) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 106115288670369) (lf 1004399483859370004) (lf 106115288670369) (lf 106115288670369)) (node (lf 876647) (lf 1071933684510752780) (lf 876647) (lf 876647))) (node (node (lf 1207006482650996746) (lf 3178813) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 130304007577765) (lf 109963242962996) (lf 130304007577765) (lf 130304007577765)) (node (lf 13893214411) (lf 140752454991910) (lf 13893214411) (lf 13893214411)) (node (lf 131957033582820) (lf 1062939682751217700) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 792721505079378056) (lf 3285391) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 133603213598867) (lf 864791188308672552) (lf 133603213598867) (lf 133603213598867)) (node (lf 62128917192721) (lf 127550328922192) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856946225) (lf 8781397866791225835556) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 101715094462601) (lf 15033720928) (lf 101715094462601) (lf 101715094462601)) (node (lf 3825655849) (lf 950349690455752712) (lf 3825655849) (lf 3825655849)) (node (lf 14564270233) (lf 765686708812726280) (lf 14564270233) (lf 14564270233)) (node (lf 1693418338862825560) (lf 801737496064311344) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 11208351879) (lf 3408153) (lf 11208351879) (lf 11208351879)) (node (lf 10847144912192639614982) (lf 7084360455804573614104) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 112713432342661) (lf 116009886548010) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990851) (lf 140748226936846) (lf 1990851) (lf 1990851))) (node (node (lf 1171471) (lf 3293511) (lf 1171471) (lf 1171471)) (node (lf 1450127) (lf 105565599039546) (lf 1450127) (lf 1450127)) (node (lf 100344827885064449117683724) (lf 950360688256548912) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040943787) (lf 801734202898137130) (lf 16040943787) (lf 16040943787))) (node (node (lf 46730922074117) (lf 3187075) (lf 46730922074117) (lf 46730922074117)) (node (lf 7852204085) (lf 1008922876307046484) (lf 7852204085) (lf 7852204085)) (node (lf 134704470204565) (lf 140753327874156) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192074417) (lf 9002839860469435924516) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 2080595987) (lf 954870336271843392) (lf 2080595987) (lf 2080595987)) (node (lf 864792845495992472) (lf 122604673957896) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1810587) (lf 9002839845076273135624) (lf 1810587) (lf 1810587)) (node (lf 1144052310303654074) (lf 140749300170800) (lf 1144052310303654074) (lf 1144052310303654074))))) (node (node (node (node (lf 1335429) (lf 141304358904033) (lf 1153029269094957112) (lf 1335429)) (node (lf 106113677910169) (lf 819734300642836496) (lf 106113677910169) (lf 106113677910169)) (node (lf 173727132631092) (lf 1044951121422778380) (lf 173727132631092) (lf 173727132631092)) (node (lf 14832804045) (lf 1152999579327774732) (lf 14832804045) (lf 14832804045))) (node (node (lf 110511187370119) (lf 3309863) (lf 110511187370119) (lf 110511187370119)) (node (lf 57727112224777) (lf 131951999451166) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535120453701) (lf 1004403882979688484) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443547845) (lf 6567779561946705330196) (lf 16443547845) (lf 16443547845))) (node (node (lf 1187857) (lf 3490133) (lf 1187857) (lf 1187857)) (node (lf 1369155863667154984) (lf 139651399532616) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 100949364644900102929465414) (lf 1044957721042681906) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1080994217999302828) (lf 1071954578587369522) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1237015) (lf 878288798956634136) (lf 1237015) (lf 1237015)) (node (lf 1098977826827436180) (lf 8855337977568157040698) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 2023641) (lf 738678308946083848) (lf 2023641) (lf 2023641)) (node (lf 9224480056519836713138) (lf 9002803832771928522790) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 4630585349) (lf 3285391) (lf 140750642348100) (lf 4630585349)) (node (lf 319523) (lf 8265006115321614434320) (lf 319523) (lf 319523)) (node (lf 2089143) (lf 1004403881503293454) (lf 2089143) (lf 2089143)) (node (lf 123709890961569) (lf 6789194529629104635916) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 9597722763) (lf 3162419) (lf 9597722763) (lf 9597722763)) (node (lf 15772000427) (lf 12483657786) (lf 15772000427) (lf 15772000427)) (node (lf 128107668906181) (lf 1004403883113906214) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577781927) (lf 9003056024455457079316) (lf 16577781927) (lf 16577781927))) (node (node (lf 97316511015053) (lf 3539297) (lf 97316511015053) (lf 97316511015053)) (node (lf 92484965266054652776169490) (lf 864777994169024542) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 62128917192783) (lf 1071979319209607224) (lf 62128917192783) (lf 62128917192783)) (node (lf 17114734831) (lf 1071984265401319528) (lf 17114734831) (lf 17114734831))) (node (node (lf 31337759301653) (lf 12483584058) (lf 31337759301653) (lf 31337759301653)) (node (lf 101717107859607) (lf 8855355999663247949896) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973385241) (lf 738665111048454152) (lf 5973385241) (lf 5973385241)) (node (lf 1040503) (lf 792726998274670634) (lf 1040503) (lf 1040503)))) (node (node (node (lf 13221798021) (lf 3326221) (lf 1153052362060709992) (lf 13221798021)) (node (lf 125906229502117) (lf 112160387203096) (lf 125906229502117) (lf 125906229502117)) (node (lf 581699) (lf 950367283447365652) (lf 581699) (lf 581699)) (node (lf 1892581) (lf 9003056020057410568204) (lf 1892581) (lf 1892581))) (node (node (lf 112709673787531) (lf 3375425) (lf 112709673787531) (lf 112709673787531)) (node (lf 1062946280693907620) (lf 123157382692916) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 13893197963) (lf 950360687853895722) (lf 13893197963) (lf 13893197963)) (node (lf 131957033566408) (lf 765703206855852070) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 3422724115) (lf 3457393) (lf 3422724115) (lf 3422724115)) (node (lf 8929061900174174208146) (lf 954865381221548072) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 696403) (lf 17180549200) (lf 696403) (lf 696403)) (node (lf 62129722695761) (lf 792723699739787300) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 119309428007061) (lf 864780749256523806) (lf 119309428007061) (lf 119309428007061)) (node (lf 3825639465) (lf 950352988990685192) (lf 3825639465) (lf 3825639465)) (node (lf 1007711) (lf 792708306576998408) (lf 1007711) (lf 1007711)) (node (lf 1693418338057388088) (lf 8707691961886615994416) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 7305658333200028598407) (lf 3522841) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1035927981061849222) (lf 8264979098121896673304) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 117111747289221) (lf 116010423418930) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876069) (lf 765690007347609614) (lf 1876069) (lf 1876069))) (node (node (lf 9961593089371192508422) (lf 3457353) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 11476983951) (lf 116560715481146) (lf 11476983951) (lf 11476983951)) (node (lf 112713566560397) (lf 116010288545840) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584194667) (lf 1062942981286101034) (lf 7584194667) (lf 7584194667))) (node (node (lf 83418980840614172431630340) (lf 3441021) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 7852171301) (lf 8265096207105371308084) (lf 7852171301) (lf 7852171301)) (node (lf 9002984002601856041108) (lf 140753864745076) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 141303419347121) (lf 1044925280483409956) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10671579275) (lf 83572547584016) (lf 10671579275) (lf 10671579275)) (node (lf 1531963) (lf 1098994316682887176) (lf 1531963) (lf 1531963)) (node (lf 1728715) (lf 1062924286098538504) (lf 1728715) (lf 1728715)) (node (lf 893021) (lf 1153049059767681072) (lf 893021) (lf 893021))))) (node (node (node (node (lf 1335431) (lf 141304291786976) (lf 1098979471933440056) (lf 1335431)) (node (lf 123708011454623) (lf 1008885487810969616) (lf 123708011454623) (lf 123708011454623)) (node (lf 1581239) (lf 1098994316951322636) (lf 1581239) (lf 1581239)) (node (lf 1040479) (lf 792721504743063564) (lf 1040479) (lf 1040479))) (node (node (lf 110511187435657) (lf 3457321) (lf 110511187435657) (lf 110511187435657)) (node (lf 57728185999369) (lf 12214255656) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729796874309) (lf 1044957720103157796) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449944167) (lf 9002749779680795328532) (lf 7449944167) (lf 7449944167))) (node (node (lf 26939175854089) (lf 3490135) (lf 26939175854089) (lf 26939175854089)) (node (lf 12953460909) (lf 131955086458956) (lf 12953460909) (lf 12953460909)) (node (lf 1071978770998051014) (lf 140751649783858) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 69826572574799) (lf 1044936279357980728) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 3691192343) (lf 10940039198) (lf 3691192343) (lf 3691192343)) (node (lf 11437233557518980268054) (lf 8265096210403906191418) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 1728663) (lf 801728703729385480) (lf 1728663) (lf 1728663)) (node (lf 958549) (lf 1153022670817132582) (lf 958549) (lf 958549)))) (node (node (node (lf 2483200005) (lf 3514795) (lf 1062977062656868432) (lf 2483200005)) (node (lf 1368227) (lf 8855337954478412857360) (lf 1368227) (lf 1368227)) (node (lf 1581121) (lf 1071972719321268238) (lf 1581121) (lf 1581121)) (node (lf 1013431976714764448) (lf 8560090967907697573900) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 11476787339) (lf 3309875) (lf 11476787339) (lf 11476787339)) (node (lf 8633913990596238000266) (lf 13825835086) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1044953874296258756) (lf 1044951123167608870) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7584161865) (lf 747687708834709540) (lf 7584161865) (lf 7584161865))) (node (node (lf 88520417976457) (lf 3309929) (lf 88520417976457) (lf 88520417976457)) (node (lf 102816619602099) (lf 105564659515432) (lf 102816619602099) (lf 102816619602099)) (node (lf 62127843418185) (lf 140752455139384) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203773452495) (lf 140753327358060) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 84628054252196339615170568) (lf 12885450816) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 9076626847213796245654) (lf 116009886015530) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 729161) (lf 6494001586253917896712) (lf 729161) (lf 729161)) (node (lf 8523800631) (lf 882798990822244394) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 2617319431) (lf 3440913) (lf 2617319431) (lf 2617319431)) (node (lf 1026915284114751620) (lf 131951596797976) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1613893) (lf 1062965520469164052) (lf 1613893) (lf 1613893)) (node (lf 1876131) (lf 738678309348737038) (lf 1876131) (lf 1876131))) (node (node (lf 112711552868493) (lf 3522881) (lf 112711552868493) (lf 112711552868493)) (node (lf 1062946280693858444) (lf 105565330604086) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 59928551710789) (lf 1044951123436044330) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449960491) (lf 882796797167697958) (lf 7449960491) (lf 7449960491))) (node (node (lf 12013707411) (lf 3252619) (lf 12013707411) (lf 12013707411)) (node (lf 31339638579221) (lf 1080969471201902632) (lf 31339638579221) (lf 31339638579221)) (node (lf 1728659) (lf 1062977070374420584) (lf 1728659) (lf 1728659)) (node (lf 13577312605488510992464) (lf 1153018272636338212) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 119309428007049) (lf 102265520603176) (lf 119309428007049) (lf 119309428007049)) (node (lf 4362543129) (lf 950357387037261832) (lf 4362543129) (lf 4362543129)) (node (lf 1007691) (lf 1153018270757289992) (lf 1007691) (lf 1007691)) (node (lf 1007731) (lf 882802289357127728) (lf 1007731) (lf 1007731)))) (node (node (node (lf 22541666230281) (lf 3473695) (lf 22541666230281) (lf 22541666230281)) (node (lf 57727112241189) (lf 8265096191712208519192) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412670170696942895236) (lf 14161281104) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315693637) (lf 828740402130911246) (lf 7315693637) (lf 7315693637))) (node (node (lf 113809185431687) (lf 3440973) (lf 113809185431687) (lf 113809185431687)) (node (lf 16040419471) (lf 109964048269376) (lf 16040419471) (lf 16040419471)) (node (lf 130305886822541) (lf 1071972721602969648) (lf 130305886822541) (lf 130305886822541)) (node (lf 13429734148749317144652) (lf 828759099197292592) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 117108257235091) (lf 3408255) (lf 117108257235091) (lf 117108257235091)) (node (lf 101716973740181) (lf 8264979114614571089974) (lf 101716973740181) (lf 101716973740181)) (node (lf 974937) (lf 6789032397843495747592) (lf 974937) (lf 974937)) (node (lf 1085498367919587504) (lf 140748494864420) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 837756402512576650) (lf 9664004112) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12550824107) (lf 116009215295500) (lf 12550824107) (lf 12550824107)) (node (lf 1663131) (lf 8707908112678497615880) (lf 1663131) (lf 1663131)) (node (lf 1720444884832141406) (lf 1153052358302613552) (lf 1720444884832141406) (lf 1720444884832141406)))))))
set_option maxRecDepth 524288 in
private def p38020 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20cc6ca8de71bc622bc4a188bb02ae110418d88bd067a0c5c08b839b073a192c14d8dc30dfe37d426e86af01ca006c13b51039b9e1a6412c823d07f20b6c6f1804f070a09825a2cdcf0d3208f45a283f707f2378c1c290b5002a09825a2c2d31b02373c11c90f904b2375c5a2838b1bce11044174b4585a636046e782390d3243e412c8dd7047a09844179103087e11045a28de708520fb2881c2d31b0200bc059823921f209646eb833b105e228c186882b109a032a880c0b309d61bfc4a1882b11460ab24a5cdf9060e363241dc83b129543fe4b78890a1f30d6c11e90f90d2a09840298d9506f20d8c6fd90bb1bc543e687c90b8a1fb08f402b869b04c1288e2758a22a1f337dc1ad8259047a1a6412e8261002a00bc027805700a636046f98d9520ce43e436e8dcf06c6378c15990b4a0cf37dc6eb87490eb2419c6fa90fb8d521b3a87ccdf70cfe13ac22a86990dfe251c41988e508d215841b18a3f1bc543de13580611b1943d63b48dfca1e720cc44a493d8caa20ec49e50f18dba0aaa877c70d21db1b943738602a1d722444b788aea18322bc18c50bb8f1e1eb219dc33b0556360436e82d31bed0cee05982a884b342ec12c8de7218236541b6833aa1cf224c863c97111490cee174833a917b055c19b4837906e22f25b3c23d21cd20be05984170552437c467433b9b8608dc8608d95217609646f3882f1bee0b8c6e7833b005e013c02b8d811be6141c059867f09d62d9c86380d11bc621340ab839d07f220ac45b833686770cec6fd8699217643a611e825ea1cf013c12f50e58eee37f2192c325167d20be6e1833b1bf637f434c8237217609646f3823d0eee1c3c36c86e30dd237e46e786a705de363405a8061055a2294417889304de0e7412e83851bc5438e86f884ca1bb116402b869b08f9436e1778d8ca197116402b869b08fd0cee6e190bb04b2379c19d90caa1b308dc134486982ee20e641c8868867742ec859823d0d1e097c027833b1b0243646f9433ba17642cc6f9868f0676378c11e825d04be013c6c090db0d0643746e780b3218e1374870c7110cc21b3a86fc96f11454376374870ea1b736046f9877521b337dc28384eb15790cee11b90c11b2a42ec12c8de702ae1e241ce833b116e20ac47190b31be6115434180410ac6119c3e684951bea37f43bc86d4a1af224c45cc9711171430602990bb04b2379c11e90c1071e37ec12f868f21971f346fa50c180a642ec12dc23d04b514360a18da48a0f14342f58506a17708f416782cd058237dc6c08dcf217643046f9869b2196098286ac4d30a11434e2e784c6a1a3084411450cba18237cc34d82cf1bee0b346c082c11b9e42ec36e835b219636548668de3070a42f2867c92910a9433601c8459016608e41fc8157055e228c415884d10c603440bc84dd0ac21202865c38f217943061668d810582373c05982cf1bee1b7411c867f09d600f486090c71bc60fe415790c9914620ac42680d0a18f00f422a8383070a36546fd856301a211a4862c8512187257c47250c1859a36041678df70582373c85d823d04c21a6485ec7f31bf542ee05986dd047208f400a802f00ae09540298df31b2a115433f84eb01a22134428882b1066228c47282af08d20fdc1fc85631bc637ec85ac78f06ad096611e90b31be642ec01780531b2a096412e835b06fa0e2c6f18dfb0476055c3c4856302f242d4431425980a636540278d81005e005422a823d0cb619dc34786950d3209646fa8df71bf613ac2b1846911c623944158833112224e442890bd1b9e42fe05980d0a17b0b9c17282e11bf236346e186db0d3e018411b865504de1e241cd83551bc542ee11e825b04be0e2c34a90b99bf642de3f98df6a16b20ac45b833d07f20b8c6e750b3847a015c34d825ea163251c857c95f11112eee340803f04a52ee6419893b0ca9288e6c0830b1b1a052c08d8a228e2f184c2e2863e8e271c4c32c8716976f08e4030826a976b25f443c4a458d1a1b32521c58f10fa259c48e4a3f8f1e0e143d84a3d9b6e0dd46ca4a3b947a290c51d853f0a52291251ecbb5147628fc2968a3c976b2ed45db852f17712ed62a3853b176929961ee83cb07be2992539c3cf07c229ca521c54d0a8214d45dd4a418a7e1afc81f4a3b9482290c2998a3a9d3b0ddc1bc8e9ca15b017c352826aa157031430150a98f1e1a2c3d540c18182180a853c7b70fae429622190a392ca259c46c50a18c4618ec40a85fd0a3d427e4b4909d92b223da36bc6230b9618fa36ac6d70cae1b5284dc6230ab217142d65099850a09e46dc50858c46421284bc6252105425625b84b10b591bb63768746a12716b430187910cea1f9c3e547ed881a13263f687eb0ce9130e26485950985424622c856f0d2e1202376c6ed0dd6180a847c5cf03cd42362e781e8a11724b4485c975122513b626684ec907f20fc4855089844a2a2a843c625091242162678520a107122429250818912188c290507f8c46185431e507d899e140a83dcdbf1ba60a246ec507990f225f443650778c4207cc3f1820720eb1ffc0f5c881126a26120f0c1eb0b320782839c69f0dbe1c9a838c68b0d9941be19a83a2a0db170c1e887d2a0d7186c2d886070c6141a60d08204a0cf37e46fb874f1bad41962de862ca0c702e405e8602a0c3057c1aa505f846a093a82ec04d01c9) (ReplayFast.packedGroup 6 0x1d41ad837f1b2a0e046fd834304b236dc11a8685007e094c445894f1bfa11441f981b510ce44aa89ac48d005944ae12c8db7007e1e7c0bd51298cc6196c36782698eea42da03ac24304b236dc11a8beb17de375c13482790522370c6fa83ab0d5e09dc00e807300ea0d441ac835b06fe0e0432d87931b2a37ec01f868504a622343698929092a425447490f59be60af622a856308cd01d66eb82591b6e09a413c8dc30756090c1488df50d5e09dc0378d8d00e601d4010801d17d62fbc1fb90f506aa0d6c1bf83811b2a37ec01f8685224a373c15e86750d1242da892c235016a0aa4453895f1112094a87ac65b0f260d1c2d683f10b9e1b4a134c26921ea0bd4134511d8d121fd287acdcf21ea22144b788a3223a02d45f4511d84b236dc11a82ad0dbe0c0c6fc426984d225bc44290f584b236dc11a82bf1bf60e0487a8df70d0209341278a3d005e010c0af911d1be543d6121878f224a0e0412c8db7046a2fac5f78691116e092c1278a3d0d0e19f48308df31bea0ebc22c80550ade425423f48b78d2209646db802f008600fc01d8df31b2a360422c856f116d0afe11a868506ee0932134cdc31bae090c134912906b60dfc1c08d951bf644ac15f8dcf216e37f487a91339bf2443e35386df221d43d622490f52263204441042bf857e2d0637490b6857f09646db8235007e092c444895f10a20afc5a08d80857f02ec15f82cb216d2d0612c8db71bae00fc5a0912f815e046c065512b84b236dc11a8dc307ee44aa134c8a3112209646db8235073609a4133864f0d4e00240308df91b1a0ab417f8dcea253370c121912906a209646db83f7046a44ae895912d9146224415582a90c9e002413551299146090c12c8db7046a0054015815302ca057c6ca803f225244b41a9865b0f2a1e3c6fd868506f60944445894f10ce42dc12c8db706f600fc5f58bef02f215842b18df306761202896c3f704b236dc11a82ab225544a612c8db71122370c11a864f04d601848948d8ca2570ffc6e7512985f6373c36f83071bf1449e3a4870c84d309646db823507360eac6e1827904d144961c083ad02c60d52891c5c70b59448634486cea23f015488ec56f0325446e84a86d0a23319d438086cea22f01d413b511580aa4242889c35b047e09646db8a3d06c20ddc6f18dfb07561e3c830511183fa07ec016510f84722244451826b00120ab2886c6df1bf120a6414800ea217046c18a5109846e0e7419c493980c224e41355107912225bc4578314905b20b400751058f1e37ea880c6950e1d43e60b98417036a10fc1f74bed846e09ac0308b4185f6363249cc6a71271288e4af8946942f116445bc4ff090120ae22a86830ac611a219dc4fb09ea180a12cca171bf61fcc6fb8695142e37ec12c833b002a379c5a0833b00a6365450b8dfb00ae37cc2b1804f005e004c12c8de721f22fb412a837d1bc608ec0ab817910c620ac45b833d07f2288c6e74bed942e37ec19d802f00ae37cc0298d950fe637dc2b190f9047a09741648dcf04722fb46f1815707f205e419e90b990c6419e4b788b697db09646fe8de708922d161d483ec968308f43c387891bc60df41d4835490ef0704420c84110ed0cee19d90b892730bf46fc46e18bfa142219dc6e11b2a09646f38a171bf643e411e869504be0984164837d1b9e378c11c83f90f12055c19e833b107b22ec4af88a6906719544a1896f12711b8612c8de7142e37ec11e8389168a098212cd0b9142e37ec6fe87cd1bea1dcc5f582591bae43e450b8dfb0dc2014c6ca80571be6158c3e68df521721a5441982810fea370a419c05300ae20cc12a8a9c90672d0438986170af11b8650b8dfb1bfa42e434a91011b0209646eb844121f208f483382610592373c11c86e10706378c3c483f90676228c453882b106622bc45d8339073a370c41e87f51bea0a6c18a811b17d30c046c647f58d5e1b3a370d1011b0242e483382c91b9e02cc11c8695142e37ec6fe82591bae110487c8d95007220bc1fd86e1055a228c415884d10c622bc06880cb09ba045c08d8da51b1a1fd4386883d8e921dcc18b829b1be91fd66c08d95007243e433587f50ac2158c2408df28feb0844226817b036a08a2370d1011b02365401c80b3142e37ec6fe87f50fe242e434a82591bae110487c8bed17d21b6436f86e11bf217943b4881112461c3441e84dd12fe03444008851106621943cf817b1b4a0f842268b60a207116424050b9942e42e2880ca171bf6013c83382d3216d2cfe3a486ce928b2cfc4a25067942e37ec11e825f168b1a5485b4b3d8dba08e48804a25914625bc4714a17968a2cf41638d81059237dc87c82591bae285c87e8df30a0e13ac17d8d8d0296046c5124a179b0209646eb838b070a379c6f1844105f60bd46c6814b1b86046c140839d142e107c50c484f909e2cfe4b888b0967b2d1434c90f904b2375c11e90b304ba097c1c7838b070a004c017804f1b2a379c6f18441167a288e6c08df304b2375c11e83f7057e1ba417d8df70a0e288a59ec23b02ae105c46788d1105620cc45b8865117a05cc1e68b3d08362cfa5a2c69921f209646eb823d1b9e08e45a2825d04be0e2c1c2804f1bce378c6c0844107f220ba5a2cdcf04721a6487c82591bae08f45a28df720ce1b7416d9103009e0cec13088a3114e0e3c1c583851056)) (q (ReplayFast.packedGroup 6 0x215643c871792fa235a26cc4d90c0519563118716849f010c127464d8c2e11ac2b9444587be170c0e043738d721adc2d64367847e1ae488b42bf856e19d2124c96b048f24d443a4153a0ce221209bc68b0d9d03b634690950da503a611a8337000a094a03ac13701c5001e03a80071b9d01d607482591b6e0b8c17a8dd704f2370a003c0e904b236dc11a800712be229c85a8dd704f2370c181830117dd001e07480751bc609646db82351112225449d80ed02a60ba417782f11b8636346fc827b00c21b7c3538de704de11141cd80071bf6091c1f68df706b622dc1294007846a0d9c3c4800704a5091e12c8db7046a091a0a9c0ed1176222407482591b6e08d46eb828d04f20a446f38dc31bea0ec418186af02a637dc3f98dfb0d161b3c3c08449048f0fb41ad838d177636520a9c0751bc609646db8235048e37ec1b3878904a600140a9424784b236dc11a88b72226094a076c8bb106203a403a8de304b236dc11a864b048e03b46ca815702a70fe419e40ed84b236dc3428dfb0d0237dc3438df301d209243268649046a01542b7909109ba13fc6c080b3055a22ac4948855019a03b46eb82e905de370c6c6827b00c2379c007838d02a6064a076c0e904b236dc13c811b17d2370a074c0751bc609646db823501da370c17a83030602373c6fc8d8d114a229c4af888901d103b603a8de304b236dc1b080ed1b9e09646db82bf112622146c6896f060e44ca003c0070ca903b617e8df90d4e2fb4448896f110a01d46f182591b6e03a61b082be80eb09646db823500ea379c0748dd7051a4184442896f1122228c6e180ed1b9e0bec49c8d8c81db228c6e180ed06e64184442896f00ea379c12c8db701d2375c146910f1126252a451d061110a25bc45182591b6e08d417a830306022fbc6e7506180ea379c12c8db701d2375c146836b057d03b61fb80751bce09646db80e91bae0a3411a83ff1b9e0dac15f888512de228c83080751bce09646db80e91bae0a341b58dcf057e22144b78235060644b46e140e981da0b8c6e7837301d209646db82e905de370c4498d8ca16b0bc488682591b6e08d417790b481db03a403a8de704b236dc1fb83ff1b9e0dac87082be81d301d46f382591b6e09ec1748dc2802703a400980eca17b1dd488e50b78eee209a85ac2af1b190dce03a8de704b236dc1b883731b2a14346fd43bb8d561e4c1dd880f0f951436121850ca1431a5c3d64bef9bf23634452c6df055d0afe12c8db7046a0afa449c061046a224c13586470c9e093405682ae912708d4448889312de25c444288a5049a192415742bf849a0afc12586811bf622dc6fb48e980da16b2469c5950b2e42823b5c94f11a514360af838721690abe05a82ac84d3184c2ba4075875201d20bbc45509d611a203ac0751bee05dc15790bc815b437c442407584d202b42008074855f090c1c0878f06a902b6201826880eb05dc03a82591b6e2fac5f780ad09ba0cec51e8df31b021a1c02182af0a191c4649488e88a1b09646db823501a221444af88890a1a094a157c0b3015e373c1728d8c815b09a41fb8075015a0b141688dcf1b020abc85b450d848609646db835b06ee44141aa42af84b236dc01d8235114e257c444850d1bea1c441ad8381055d1c4603a817704860d543c791291bf502b605686e902ee01d412182591b6e08d417082e705ca370c6fc8d8d0d4e018487287110cb619dc349868906aa37cc6fa835b008609fc128826b01cf43fc44240ad815a00bc6e7826907ee01d4073876b21c322144b788a3216f09646db823505e2418688682aa8ed714346fa868921c10abe6fd868504a5039e12c8db7046a1dd43b58df51bf2143436f888512de228c15540ad81ce02b46e7826907ee01d412182591b6e08d438987750ed637d46fc867d0dbe1a7c15788a712be222449d850d000e00fc32a8d950f0e0dfc830450d84b236dc33e8235216d039e6e7807521ea360428680e6a1eb09646db826907ee01d411a803b01661c4c3ba876b1bea37e433e86df055e229c4af8889216f094c1279113216d28f627c85010c0505de12c815f1b2a09a41a7834502a60fdc51e81771bee43d46fd90f78d221eb287ac2591b6e00fc11a868504a62224445895f129e234443390f882ef42f40af8259147a3654134834f068a054c0bb81b507e105de12c8db7046a2eec445894f10ce00fc0bb85610f5d42de13f8dc284d301d485b83a904d1436e0af804d031542de2288dfc84d309a412182591b6e08d41a983510f1e054c0af8dfb1b2a1a1401f837b04a6222c4a7886702e606d41f74269870237ec03a8243225609a485b83a906b142de01180151b4a050c07182d1216d120627e860284d344ac12c8db7046a0e046fd868506b60dfc6ca803f04a6223449488e91116253c433888912be214403a824317d62fbc6c090f71b86436c13f8df504d243d41ac80150056054c0b181790ac2158c6f984810d1a11fc84a8b418d5619d2240c6591682137424050f584b236dc1c08dfb0d0a0dfc6ca803f17d62fbc1d683af0daa125484a90f4a1ef0ba403a50db86fe365412c8db7046a0e046fd868506b600fc129888512de224403a90db21ee1a9c1738df8a1ef09646db823505ca43da86dcd811146224412c8db7046a373c05982ad0c9e2edc86d4b4181a202cc5a08dcea257) (q (ReplayFast.packedGroup 6 0x2542491c8d5128123ae46a88ea890f24a4243490f9252243a42dc92910b5212e494884a919b253c4664867929e219a414c96f105124864b7894c90b325bc42c45e5924a179248fc9270bc9247649085e49237248c2f2458f923a163a477c91f0b1d23b648d858e890f23bc243483591da121a007c835001d20c6418800ea3a31edc8e7c7e303e641d2136c6a5046e09b2316c61b0c5918be30d862e875b0e043c78163075a0d526fdc5c70c2e37ea401c61f100541b63dd906c9127189c44951a58b9e4692489c227122537ce1218df29057010441548a58472229251fc699147d098e11e826284c308f4130447988b211e223fc45908fd1e5e2ae879682cf157c0b3425d847a097213bc23f04ed190e31186428c83188c320463f8c4618fa2bcc5590af115ce2ac85728aef15642bb44db88ba136a23dc45908f511f622c847c8a431894290449388b6124a291c6250a45147e312851e8a4b189429245278c4a149a40ac62710290d5e121835686b3090c1ac435584860d521a8c24306a10d4e1218352842718a410951cd8b9623d2872c7c121c9472e2e5907ea393068c0f151c7891616b28e2c2030bc214628e1c19f20cb16f430d81c1221e41928e0d1490fa546fe02280a0a30f1a2c3d591758cc61b3a88bc19f074d224e3e2889283771b140dd4bed8d561b4a511c0791267117c26049178ac6340a47bc6f50a0d23d6311911691cb288c47248f38ec6461c47a4875922e25e2438c48509da12a447988fc8ae3186c5f68933125e24d44b3896b10e245d20ddc559010a170c1f081bb0b1a16240e0887310ea256449a88f712d612ac3ec845f0f3215c28bac5c307c2021436291748c63186c31851bd813e078c2d484c6a3770f3c3dd87d2a2bf066c8af41bb8ab2170c1f086c523721f5c2c5896912d6256449a88f710ea12ac0dd845f02d215ca8dcc5c307c2021436291b7838209243eb51b5899e46ce30a8502a2bb0f9c0c3915c840b18840cd8204a36314c48c651af8e2e110a8d6c16920c146ae0b481e490f3160443c51a992ce23d28d3d10f037545d68ba81c0a34b069410a809f03c5420e39c9082a3471c6435e8782a3431f5c4b0897b92fa187c4bd87fe9bc7189c6f148bb92be22ea8cfc8890fad46763f18bee912b22542c0857f20e9466e2af85aca333188c10e8642825f020c09751978c4e1cd440a85a7020a14928cac5bb0fc622528c9c3cf23231eec3eb518f819213c2478c1c311e1420e31481132105159e2ab85668c7b188c31e51578c42455a43cc6210886235c46c897d12ce21e44b2820522eb16343eb485f8d823fda097d175025e23d44b3885ea31b1214256518b8eca46264b2918792ce25528c2c3c7061e110a8b7c23d0725097e1c9825f0729458e3db83dd0c42066c2e1916f22c54476310911ca307066c0de518184f23bfa8bdc62122f545fe0fe84d30c0545f604f814ea2f71634102517980fe0702834c62120d145de2ab81690ad1097e029825ea103173c04f8151029e02dc0758051009a371e26085a903c536ee0829080922f24d448b49039c0236ec13f8dc6838725f448141bb838616040dd4dfb8ab237ea326c5590c9945d636285bf0106121429a84ac92af25644ab517384fa374a8b8c8d7088541ee7ca829f20f545be4be88d712c221b422187d7053a07028afc7e10f6e41d22bac5590ae925ce8af8972a0eb187c83a51618b8645828b6d1510fa545ae2dd87b7227106260c48181005945a62678602a2cf0e641d58396a2cb1f4c1bc81bca273186c30587dd2271458e43c897b040a178c3ff47fd8c1e1ff28b0c1bd04921f4a8afc97512c51ff63ee87b70aae16d43cf87fca25b44b43e75075a0ea08128aec1a922b717240f251598aae1e7c2b45157840a455642a8442a2a7027c84649138c46207432147fd8ad2244c48b8975126a258c4bf89790f9e1ff43a587f8a2a3242c4b1514f8132024c016514d8f461f4a461c97d1185452e4b187d2a29336044b0491992fa24642c751478f821f1433a51458bc62fba8a1c7990fa5450631185cb0c79237e47088dea27f260c484c959121144f604081c083d718840f5506f8f760f1483746458c46191289dc61b0f761f8c89cc7ff1b1a18c22bac1870ae944de2df86bf0fad18b62dc85490c5944ce831802ca25b1624256512b8fba2fba0f5c7dd03d641a2894c105210d09a62ac8268a23b2fb40cd8937040a220e4708882a22f185431f511386ee3d9a463c967118d443e497910d92ce21c2882c6fb20b507ae0f58beea1f3235c46e897d126a21e449982050baa18c238bc71712f5370e6e18878a1eb1f9c3f28674a1cb15743f28796a1c31a2436850b58c3614f431750918ab2185c2ba50618ab215d26fdc46b0ae137e62ac85709bef24d44994df382be0d42055d079037902a6054801101551d0639e87410ce9378e39b881487870f0c1d148958c3e22526e1c97d12552256318892b12fa21e44bd8894914716dc2ab88a2919723844654db7926624d446e48b7916e244a6cac7dd20d62fbc6c6c92b1b0325f44bd4bef8c3e1efc3ff4bed8b7a18c25f4c489098d252e4ba8972927718840f98204895f12bc49cc91311e725d447948b792ea25fa451c569037a244c4ba886e912b08142c687fe91271aa440a489183520792440c93511012226499893512d5) (ReplayFast.packedGroup 6 0x444e34c87b089e323f42785011a0220d948895011a0223e3a78cd2bb1e3106560ca862ea5770d9495d52bd8d2a0b4c13152318c0e48c278cd2bd1e314b4e8878630a5a31edc95952cf8b6a1e8c30692309adf35bc3f98d76a59b16d430687a30f7648c2965c7dd0f42482a964c7a123831f748e087fe970f1edc3dd8b86a58f1f4c962c8890c5d2e263db87bb17114b0e2e18925221a1f5c2c681bca4f7170c93d52c181e64aa295fc0b505514af61b08ed2a5770ddc7624d21994e0d8469052b98baa174c83a501186c2404295bc2b308190aee15d8674a56b232c4c352b38b6a4ac63cf860f246145860cf9160a55f41b4956d14923394aae2098af6a18f431c45852a99c12361c0928e64a4f7182c3d0927b0c6149b693684bea54f1cd43d9419592f624aa0c7c195002a063a952c79f0fa54a8e6c091e2a54341e491a47fd8c3e1ff294fc04f01c54a7605f802ca52f1ba48804a6b957229ac113821f14964a5c560529b8e721e0a94bca83252e2ad420d8ab712b2108456352978f3e16dc5418a01252e2adc20e8ac725331f749055297833648d443e910d22f22a6a94ac5eb0c7945e61f09178a527483c4955291918621b2937c069237d49b6025910294d729ac55c8a4b15822b0c9378421158e41ac49789250f3e1edc93687d2a4df2b0c560926f1495159e3d08566a51f1a643d5528da1f24a2e444906aa5131cd428f52878f3e480a942c0810d7e4822941c1f312562ed483452819192231c44091459302451293fc7b70fa549f63718674a4f722248365279899e0bcc28f527780fe49c41f0896b048e070293ac7dd0f6e1fe43e7874b100949ce8628464a4e30f8436087d8a4df41ac497892521f22ad2936c3e1153549ae0f9820496df1bec55e4a6d851e3f72535ca6d14d616f45b74a6d8b6e16c4536508980fe422239fc25311d6223a39dc73f0e7619d2934c69308f9499e44185850405427e84f87cea4cb06848e7526381e647d2930c56522a21f3a083c1f7020e084a477c8ef12d5497e0d0912b0f7e163c4c0525d8cc61eb292dc88312d949664b58df70c61495e3c687aca4ab0f143e952538912147a928cdf70c652476266891ca49f014423d524d8b560792925c5ff0a11492634b847ea133121484c524788fe1a4c284410d820e043401652458d8a464a921c4cf23d925962428964a4831ce4292523f80f20f040f0523d86961e5a91dc5950b52079a896d1a9124a44b291cc69b220548de1c890a9073148d60f99068a467117c3cc8df88acf0f643e944af88c218342578566a46345b42b4522f8f6e1c64402522d80a211f243ac8750ff148ae39c851ea45344349025143a2864182913c065014548963ee92158f6e4852911c19b12cb03cc4b252218146487e00e818aa43b242443f521b8fba47c290cc171114545de3cc9176a42f16343e952158e3e2012909c7c306861e5a908c5e30ffd483e5da8d81228b451483449758b8a25d2906c7dd1001102e2058602a4172fbc8a4906c91db155c26384c30906117c476890b0ac948268fb82492321481e4208986a0e31a2c83891db8cc61eaa49cc9390ac906b60d691daa40b21f44838964a40747dc124906ca3e347c45f752018fc647fe3db87fea35b1e648d6519187a246428fec4890a4147ee230908aa3f3134c28251f7833e0f440e051f5890a1462896c79f0d7e44b28f9c6910e1d25c62688602836306c44b851f1930a220410451ef820a148a8f6c7390a45422e303879f20d6422c2b251eb9b1a18c28f4c6070f46470a8f3c91f130920fe28b875f107e256a8f2c1ab0059478e3db91e18fba1ffa8efc6fb0ec14776063802ca3b70d040b351d98d2e11f28ebd1510ac91ece267851e8f5f1ecc32d87aea29716dc3cf860f0ad2228c485858d2295126e3dd85b70aae1e7c307906d12c2258c48c890b093615928eac4cd0a3117862f08518a3a719f482f51c58c0e1e7c8e1c62f211615a28dec1ab02cd465649c84a8a1e343c43e7515f9052218a87cc79f20d943c62c484a6a19b1afc3ec50ad976a24ac31a5099899a145a422c05508f920b6346847882d700cc0b5808b105a2112844c3cd23852eee0538a73808e012c2b9497d80d616b24bac6130c7925c60d6802c92df070c47d496786c643324b2c61d238904be29a812e8c37186c87c482f847220ba4afc5cf237925660f9915e92a307cc8ca485f861e217a4a7c5bb2275093e343824e855f08dc15741778cfe05da4a6c3dd14e525061419098917b08ec45e4935851642b2494c23921e1249e11a8bba91c3086484442078c42081a133c23704cd18d630d8634867308ec19c433d84760cf219bc23b066d09ae11b826a84df08dc13742ad84720ab2154c23905510aae11c82aa856308e4158446588aa1192233c45508cd11a622a8468849b08d41264253846a094a28cc61d0a3115a62ab85688acb155c2b246338c3618ca3ffc61f0ffd080e31082028413188410448018c3e2002402c61f1009147630e851c8a2f187428b451b8c3a146a128c23504a1092e11a824a91432384450491f926a247a477c93511dd20c64af883090cb257c432484792be211a416c9711059221e4b8888692032564480486192b2218244fc959113d163e4b3858e913b259c44e492592ce259248dc975123523f64ba88fc923b25f448e48d591aa)))) (q (q (ReplayFast.packedGroup 6 0x9dc18453a98c4618a49f593ef045a4ea29f8c06900ca0c229f7d3eb0be617d4159840d068a090c9b686250c4e188c2d286290b264fb41c181e503ce08bc9d38139229e04fc332866b05b609dc18487470ed24eb29f6c5f30bea0acc206834704864db49d583a105ae4f9434486af04ee008488c53eb8bea17cc159840d26da4eac313862306fa0fcc4118d0b27d3322c65381d9051e2fea9f3c5f50be2188c2d286290b2608b4117914f03ce060c01682b501f60354063514f8bea17c409f914ea7cb4f8c6788c9304f632ba9f1d3e3191e0a3465b53e3850209e464b4b3d8cfe2cf29f0c6af27bf01a413b53dd8dba0ab26b0d1a92319312662a8281189134de6b0829b1a6d4f6e4118c8aa36f066c8db53d9853a2f429ebc33727ab054c12953d38076094a9e8cc6d18d209f45e653cf98da0a0463e4ccb9a760a0466553cd99060a6c63e53c7a79a4f1c5f853cd853a0a6469753cba79632bc5ee827d19254f2e9e5827905062f429e5cbd5051e323a9e4c6db0dfd41ce2889072a78f0a6c14e8be4a78b188c314822ca7872fec1498ca6a74700e49d153c1889a31f26b2cd5f0fe63592863d0c706354efe1c781ac982330449df8c8f052233029dfc28504f2327a608cc9319f609fc6574c0598220a0460253bd8232017404353bb91521dac20b53b9888e112464552658f7e49929dbc5e70b260e0c1c29060a76b045c11553b38ea60c5a9d8c6270c46208a9d7d2e301954eb669f84411a154eae3138623155a45ac55853a998ea110463e53a78c4616943148593045a08bc04981e6a74b008433a53a3a19e032a9d0cd01088234da8a7c139229e0ad4063539f8b46189c2d28629087a0c041df539d8c4618a4190822ea737017c9bf5399816a0ab29cbc4a50d8d4e56313862310494d9e3128629016e4d9a9c9c6df05594d9e0999366a7231d4c34f86c6a71f045c072538d80c24dfa9c5c06900594e2663a844d1a154e1e030826a90ff1b7443f8884a70b1aa431286270dc61d9c3a35383a1e609aa9c0c3e703d14dfe353826aa6fb1b7c9aa537b8e924d329bcc7030ce94dde05b8114a6eb0184352826aa6e7189c311881ea6e3079c116536d8bea17cc9b650778f6e41da9b7c5bb0c69486e0d0921aa6db0cfc206536b8c4618a411753698d8e248c44c536780ca04529b2c0b526ab4d5418a53638076092a1d0c3a11a5e33c41488c968c83173432043a1874233ec14a8c9287430a3414d8c9e873f0e842c6839ea6c30a4414b8dd28367071c0d9535f872615bc1c8535d806a417a9adc69505921c529acd0b10dfd4d5e01d905ea6ab431c156484f8632213c06650eb863243ac13546478c8e193c37f535381660ab2754d3531d520dd47b0535386c60d8474c53518b9a088c47a50ad81e614e48568206a69f1e3c1aa531f808a04cc98f534d8dc61c32398c731091e147a382c617099e1c1423a8502a69712ec346804b08fd4d262dc85310c5d4d1e2dc86348fab1eec36287d4a293172404c818503c52676025868d097611f2075c2c7009e03aa4cdc9d30d7e27124ccc7b72291265e4cb8f6b1e9a0a1c6dc4997932e09ec1498dc4932f37a413e8f9c931326644cb899d13362624079812ea68b255c4985343892a1b329a0cb150d822a92997caaf0d7e2a926dfcdbf05220a1414e8db09b7f4cbc14b827f1b7d4cbe9978db2a67f1a641c587b0a67b0054072533b8732057c1ac5339802200740c653378ece448299ac027003203aa999c69521d1470e2d891c2a6630f3c996425d8d320972962d2c50fad4cbe1458f46a65b16ec360919f0c614cae13c8a9aa653418c98680e2a64f184c2e28640a64b05a498950b58c1218ba087c60921690426087810900594c8e028931ea643047c737531f816e039249fc5bd0a96020431a910f23ed121e22b86a3090e24fc363531d80a6015c2b952b995a614dc56c529383421eec2dd92b922c34a4c318515f8066081410485dd03e207bc02e858f02f2115c8af45df924a44342ef464d8b8e37ec326879902d245821d2c23704760e9243fd0df0555176643f890910fa188407984850b1e176428c52858b8606f28d6c5c32509177e2e191ad20d9145e2ef8516a35b46b40de51618f7645828a1c5c50c2637e48308055031502ae3dd85c3246a07cc43e80ab124a05a48a1531b85660b5a98cc7dd22931f4c8a48804a62f135c01653158f961aac26353138b8e1932988c6e709b51e1e3c3833ca61f171c263530d809a01442b9530b81f603f401652bd809e4af2984c5bd0c614c1e7f781251ca10d4e32d8352a60b1f8c0ca53039dfa0fe477653018bfa140a97fc5990b52131297ec49101fe1482073c0e704d548c63db9230a2cb18c44978925221a459297dc7bf227146f60fa91bca5f30acc16d52e5899a146a8f2c17125c906be0d791e494fb16d42df8a7ca5ef067c0cd8a86a5eb1eec3db8aeca5e723bc3eb52f18b96131a8b6c79f22d94bbe39b877ca5db185432152eb8b96191281ec4610f3e40f2974c4611e5145b68b68564a0df068483752e790363d12972c60f114502ae0d080ab20d14b8e8578850a5c3182c4a741b382b606ca131c0530d32098a53fc5bb14fd4b7e0cd80ab04094b7602a9102a5b745243eb52d98ba618c296bcd8d0c5d29fe2da85c314fd4b5635686ab0b594aee29083070a3d) (q (ReplayFast.packedGroup 6 0x41846a485050ac6139458d4c49953609f41748cce8463188c31481d9028a08c261dcb8f02b2179c2c98a9b1876329c1c4838b2166319c8308d771702352261dc279051e0a446678bfb1ad230c61d893e0971f2f6412fcb8f04be302e0ac8a9a84bf10fc0ac93ad26d605146058c31047a0e3c1c1825f0d1e34fc5fd829f1ad130c69e18d3e985b1a2c3694c198d1e3012605c6230b4a18a42c99370980b01248744c0185c610325f0cbe111192f962738abc97c3212c0434bdd8116212c4464bd999162e3e21f93b09703158c56049f38d0a4f4a0acc15913e6322a0acc159063e0c8c9ca49f382b20c7c9ce49f1856e0ad49fc93a504ed27ae4f58bf1051e327a4f5c29127b1225635789d882b322549dc815893d31ad413b489582b24eac44a83a127ca1abc4eb8069083e09da4f2c50301c927663b9912093af275c4ec8c9305262f724ecc299051a2f424ebccf1192e0a3c5f2489582b222549e08d3e912b276444a82d305924eac4eb825705360a6414089e913d627c45c089e913b2225416993ab189230149d589d913e6275c44a82d3053627a41648299050227ac1ad815913e210fc41783f913ca4edc1c28ccb269630b42b183cf15cd2e0618086af270a1b3c3b98bfa93e3300460c8c5d06020c0c01c8c3b1a6e44bc87188a493d72f6465593e119c127a69d589d905020a6414d88950592275c1c183cf02b2106c313862313d227941fc8b8122d62dfa4f2cbe11a2e279465949e997b232ac67089e586024e124ecc89505a60b249d5835b19e2334c60580b313b20e0c1c78ced1a0a1e241fc82a9114e22ec1e7833893b34eac4eb815919e216942c989e4912b4eac4eb81590b4a164c4ec838f112a33c44f2c3e1079e293c685844d03c922564ec83850b4a17d41c7816713ae095c12a823d13d227ac4f882db171e22544f286af0d6a1dfa4f2c459071e4eac4eb825704aa08f431185a50c52164c13b867500d21e9c0f3910301be08ac4f24b8f88b24eac3138623171e006c13b86af103e34fc14d8d68971f4fe401686cf00d24f1a4f8c2f513d127ae12b89d713b20e3c4f485930bce15cc4f5806923b609da4f5d3ab04ae27a42c985a1278e1abc26086d293d327641c285a50bea0e3c0b393ab13ae095c12a89f113d227cc60082c726ce0c2435486cf0eda27aa4f4cc2d13d217c431386230c52179c602850b09d62c745478b2125262b8a4f8c9f3180208f431386230b4a18a42c98459097627c436986d503ca453c39980a527e201941638b8f180a046c4fe8a05142a4a4c50849f393e60a041418be493e732dc14c8bd493e317c42f384bb133a02a44f7c0df0a1127a66998281198927669d5815904ae275c9c489d913d21b3c60093df278d27a64f482771b2a11344f549e993ca11344f489eb9a7e0a0466749e986061e024f2cc7d1b2a0a640348bcc93b327643f98d3305360a046b286af1989276669d8ccb05361abc6b249d7883e056244ac5f30be21cbc379415982b2188c31393da907b0f9c21e45a3a75e094a0acc15913ca189c314843d07ce4f120acd3c5275605641ee835b2756279441e8159112a17d44eb81d1035a168c2d28cf118aa27649f283bf047a0e149db8ccb269634942b193a7139a4f9a4ecc39b07720c0417a830318e24e824ebc1592756279444a86250b4a164c0f3936b02fa275c4ec823f27ce0ee49cf82f506064e844f48441186e336468783f913d6144469549e999da334c1fc89b893b3168c2d293e507060efa4ebc5a10b4a27ba0acc9e5112a16842d286290b2605644eb89d913d2079c9b5817d27ce27be13880fd00ed27a631489d913ae17d40e881ad279922563138629087905661ad93ab13ca20f4313862902b210f444a85a30b4a164c1df823f04e227a40f3817d13824f9a4f4c5a50b460efc138823f0bea189c31185e70b2607440d693e713d227cc4f8895108b2181c2b989ee912b4eac2d2859304860ee41a093e3276e0e141c18ccb03ce31249a58895185b34941408cba971f30b41408c3682b30d6c9d589e5107a189c2d286290b2610f40ac824307720d049f293b7070a0e0c68281e7189e4d2c67a88958ac627bc9e641598c52189c21e839b0b46188c2d283bf273e33b417a83031862334c68088a507f2229c5c78b931176182c3ee833702b2225241ec6270c5234bc6788cfb087a0a2414f839b195e2f7418082f506060ee40e88c3119a63404676883d189d34be3138629278e074421e839b18020c0417a8303077234dc638829b1a2e338462e883d187531c662a8c3719b2343c41ec157114a0fe441e83369803300465b82851a5d3006140829b198127969d585f50be60acc9b6840d04860d149d493eb27da4edc60093f3278e31c49e289e5279b453c9b54c71a79a4eaa600c5f30bea0acc20693ed07064fac9d4936d07ee0d6c9e782db27f631c44178c00a7f7188c2d286290b264f1411781e702724e129e7d3ed05a617cc2fa82b3081a0e0c9f586230b4a18a42c993cf278a08bc09f81e6a79f17cc2fa82b3081a4fb49db825727520d1c121936d0be227949e786750de61cbc36753cfa7d64eac3578d95a79e31d24f2c6270c4627944f989ef1b2a27c29f6d3eb27d94fe6332827500594fde6498bdd052e33ea9c2d38527e20c249fac6af04ed4fa69f493f38c46189c4118d0aa7df) (ReplayFast.packedGroup 6 0x504636287b70fc64682a07c389281b014c130540ba5020e8a908c7d312c22ed46c092110409502603f91b6a6774cec1c95407884a207aa02c15f06ad4b6e3db91ff0d824b6aa01c6570f9550062e2826923b231a29ffc74f20394ff62468cf489e708f412082d489df13bc2e884f2a4b741b492d9234a7f7165c2cc83bea7f3107440f53f792c635a29f9c5b522b14fb67eb90290eaa406a9f5c6930dce1c329f4c69504c14f9e374870ca7cb1a2c92e86cea7c71a2436693db8cc21c32990cdaf26423c329ecc81d0656114a9e9c7f320a94f463c687eea79f196433487aca79b03cc28c53aba75643da9e3c065014133b63ee8cec96a31eec3db8b50a78b196433487aa96cf1a641668b66a787107c1ac53c187720d629dcc05122054ede9d5939ca7633f748168753204d33b667691e2a75b1e3c9ad53ab8cb619a438653a98a8e3cb29d3c52b21694e961e292c8a74304140a6539f8d320982964c7b725914e7634887aaa28b21f48a2539587a21eec49288c720da0e8c3cc833307294e262488526a70b055c19e52a1a54236528f7c73923dd4e062a0848526314dc6362860d08c246ca9b6c11100594dae1ba8f7ea6cf0f5c3e9536184aa0b7a92ac7010ce9419603c906493671eec92a44df9296242c30885b50f3e159426f89b2a6b71a643d644df89be1fe29a0c53d03294cde2a290b4a66708f41c85331a306443c984532f94e6078a8e1c79f23852fa62e58be8a2ab455410450a792f61604853487983e621e48ab5319899a03cc101921d0a314c5e0cd87b7262e4b965da8d8125c9455e0f99156a62f0f7c2e1896110da1f4c1bc8c9292f71edc221915711ae178c4bd52e5a3fe178c102526ba35e480283cc19b24d641e422252ad976a360410385e323fd49c62e183df0fad46de2e191b6a00b16fc30684610f4649824b9c9730ff13eee7dd83f920092e163dd87b717092dd63d0879f16e949be9a086c5265d493606a80db005947262e4817f239146ce2da91b2a4630d148fd52099fa639e42888fd8a407196433086d2a3f7068c0b351f78b2e49328f8c1a700ed47a6121823f077d479626384c123bf1a34881514d9f920fe48054c378b6a45324e5cc37186a16b24d9c5570c1a246a4d7c9cb139a00b249cc9b3135e00b2048c5bf0c2211843cf8939094d023e047800101211f460d493808aff1f442bf87d8895f14fc35f84aea3af1ce492951c58e3e200c89fd13f25c9470e30685b50d7e11848d9d1d70fb121d62da8874a3230e641c8878f06b145ee0d3809703c545e639c9096907f1bec35f853f099a121441f514f8c2211848b65123a19a43ae2ca863ea19b0414845c7450a493ebe30f8d811232176c8ff4f838c7e16542cc85210bfe084a5e8cbd127951f561e787d49e9f1eec9984e018f6e4c626dfc5bb24611e963d291e49b2b170c8bc4d8d8b86480a6bbc5b923f535a62e192709acb170c9044d49834247c269fc5bb23d112be2d984ae9a7716e48664d378d1643ea699c29526c134be30391c29a571ba49ad4d258b62422a68bc5c32321343e2e191f6906b115c41a4c678d2e319a53ec6a9266d06ce03381b281d702ec075424f8b8629f211ac235049d05de01e817698d317146344263871e098a682c34721c9145e38f851710013406292852309224c5a67dc225264d33d62ac912299e301ac2598492979b2f341cc4c9f88b2116c332865d0b8e327a676c97f19c3252c3fc4cd98b8a184c6fc4cd388ba116c667c1050a41332e22c845d2365327e36784be9207327c481828b052e3d3a662d0191fce0a047d14cc188b219bc32e85c90ae637e40c387ac99771fbc30148758f3e21d20e3c1c70b5932de81f8fe70e9e410264fce011f5e09f47c149419b7e327c4a08f4d051e3712659d17b0ffd32be1948452880b10143014cab8c4e156c22d8c978f8e325a653c45908b6027c2e784c0993f36fc6ec8f5904fa3e5264bc1a90b59324e1ef9284991f4d3438686e5102921d630788750ad1320e2a391de98d3184c2b94c678ade11fa627c2b304ae0b52605c6a90dd619d2600c5bb238902ae1e880aa97f7174c2f1911c97e336344004bd98b864ab48c84bd587321a445e6c3910f1e1eaa50bc0510d26285a12fc7330e5e19d2118c79f16b905661188159157108c65ec823104bd2e3e1218241081924d637986748beb018487545f3846e24d2118cc67046210fc3118629189e324c6338b8f046210fc0ac85f502820cc42f98c6918da322c3bc8c8304fe2a6a2facc93046205645e68c0a8be717d42f9837d18012f366368bcd27a20a2c6248c8282a7054c19e4bd197a21de46678ca704fa2fea5e8cbd5191e327c1458bd097ab325c5ea827f17e1325e13e82971981324e1748c6698fb05049374c7180d20282633cc6718fa302c5c7843f18e20cfc1f9843f27624fa24f5c9eb27ed31c62fa85f318e131f65c785f50be60df4638c2f50819319e21f86270c46208c0ac8a9b199e342c13c8283050a329c5fd8c191ad12e3e21f86270c4618a421e8b8f07ce08b45ec4c5d8dc60c2262ac04f2665313e0a1822e98931a3c5b34c3b815a4d8a611c6df055517c63c4833c846310fc3138623104608c22f3c2911535164e01d85a284632e3c5ec843f1876342c1188bfb184605642f885e70b26356c6248ca707120e2c8598c671aee))) (q (ReplayFast.packedGroup 6 0x28b62088af691ef104456e4869849e17340da89e306b621a400788f7145e23d45164a2f88622bb2516c5cd085a1f441f38a2d013e2ac450a83dd061a3bfc1918ac6945b2c842b094b907ba2ac247bc24f087e23dc30a94790c8123de4f1835b049e06d4434800f0ac210fc51688f6801f1e7c30785b50aae18843dd83cb034250ec8b692b312c211540208bb5118624648348209074a003a516c24f0f3e10b45718aeb0df628b2514c547145128b62168aeb15c61734516853f0a5a151c31f8ae115ca28142f58dba945b16d454f8a2987ba462a4d1c157066e42e40b948f790424a1c59048ef8cfa4f52448c3e7112121a632a84311659192e19e864b04a5126643488be849f093c4f1835b093250cc8b189a28933093c24c865514b512668f18981124a1edc2da879f292a1f4a127c8ef0932473432a824f25da205c47b819b165a1e7c58b8ab107be0214362944291ef23bc24c92ed102e2982437c0c911ed1266477843f09321f6641092ec8933473432a824f08622e6ca58841109321f643cf860f03364734a5e8a2924ee2d523ecd1cd172a28b435f854d283912661ef8411033647345cb8ba1145e0204307879f088a21b44378841176a070c485896d0aca1f6424c849f2446470c5ce4b9b8862473432a824f296210440cd91cd1736183c3cf8afb297a2bc25cdc615239a2e845ca86bf283a14cc8918b9aa97b0f7c35f91b30fb225ac1238445094241c2a5dc68704a5470e3a290eaa0e33cc48388f2a91df470c59091c30c42184432a8a6107be066c2088b2d15fa1e7ca5c85cb11de1eec2148aeca9732cb43cf8b1726e22ac2943cb33165a1bec3cf8f3f276e3d128e1d1c3082210c457951c38c4252c41ef819b0b8610448e1881725d64c9ca5c843115e22bdc9438adca97310b45788af728ae2a828e1d4b107be10440cd86110c4210c457d843715ba1eec32a8af70f3e470c57894b78b9623baa17c461285e4262a5ad30d01c952ce2398a73261a4c7402c54b1886252be2088a50a92b0f7452448d391a61cd42f585ed0a3e169c40a50998a524262a43c5bb0f6e066c9728bfb1256525483a49e3882a521c4f191e3130a37dc56b94778b76524a4f1d487082a51dc4f185cd11ea2b42538c60f27e5278e20a865513c61e7c9088a4c93c7278ca198a70a90f521c20a8adaa95b1b142bf54ab88d6027c26154a988520fbaa53c0df0a0d5296267942ca947037c0a85487882210c4a4350eb8c2a43ac3d954a18b9a18faa4fc47519b152763f98f34a9331eec0d083a3119237dc4409498a93750ec4b0896b176a37dca4cd069292b175431852578f5e17f42f6925708ea5252a4bc5fd0bda37ec2359257292b1a4428154938c1618c2a48c60b258f16ec96345d981e616fc3dd81a10bb20822a47c81725d9485e2c09216a8ef1054a3b948d88222b2a850c57321424182a3bc43128ee195420a861115ae16ec318892b1b02478c56d548b8336080a253c6bf0b7e24942538589226d4ade19992b6a8ef51dca44c411290f10545655477a8fe51dc31587af087e1e7c7a284311045521640b8644a90714fca355481902e2b6aa3bd47728ff105456a547d8df62cbaa3dd24d02a151de3cf87af087e3d1420a842915ae51dca3cc431104151de3cf8f45102e3cc43cf860d0b6a2b6c56487b719da0f2c271916ca8eb0f741868442a8e70f5ca28542fa85e519aa38c46128cd51be5c183cf16bd51b65d2937116bd462e18786c1231551ae30684610d7e43c2a34cb550d822e5aa33c5b50c1a15929fec1a727f9462e8c587d8a8cb34a467781231869518e71e8ddf023239f2a30c7b712f61604852545f834225ea8e3c7c9238d514e07984cd28a5517653981e6a8b710b44114879861e1b041ee8878a8b31a4c23c50f18b7e43c2a2bc79f26e130de4618c36a82f0cb4a0b54558912479261bc961186d511e26680f3288d49862da9260a31f0b5c16a86f5231d514e104921d288d43c62b28915121642744b190f0a8a31b042bf50a5a14a1f4a378c6f109b5513e29784eca2ab0f2c0d080ef22a951362648602a89703cc26686110c4207cc3f08207287e21ec2c2891aa8931e7c67654478a5e1462931c541099a498a933c905121a499c48d528789364a1a134c5c504d1511612b82d6a26b116c89a4a238be64512477c5570b86288c3e9848311dd49b62e2930d280148ce24485cb24da2fa2511c5c30fa6258c4b5890b048e159451181c0894f24948d487d92466129aa21c7d904921112908c3df0b861edc90854418e721dfa469c8170e6a190c469863ca87f188426680f30a5e4c641018583123621eaa1ec8172281003e03181ef03e2003c4338172a8771eec1e587d2a8731cdc184543791b217ce1ef8925221a231c68b906d192611141d183a70f12055c2f954359096022a2f9c33d21ae17caa19c3df0336170c31087b70fba1ffc9728981130a258443688810fa611140de879f22bd50c63dd85c311ae23644618925221a0e8c8368369037950be4848914a85b1cd4291542b8ce21eb2a14c04f273d497632b925ca84f0dd47b754258bee149aa11c37304ed508632e86650d9d4f6e32b93da997719bc335845d1975507e32e86650d99507636a8f2aa837197c33386cea83318840f987e109bd505e04f8150a82b1b0479d523980ae48e2a09c0811b5d) (q (ReplayFast.packedGroup 6 0x3c03d88ef0f6e195458089b58b86066c3108611160a1e7c8a794b715fd23be0078b06900b037c55c407b8c56170c0da800f292601ec495892f124a26d44028b09104e32244778b0b085a2b7c87c906d1a2e2c143cc86bf1bf62bfa477cd810b86066c31092250f6e2c0c48c84cf0906333a402c00f14f6170ca49892f221a24944958bb5001e26ec0cd8621037a07044028adf24f643e485c48058b86524c497862b136a24944958d81001e23bc2168b0b0fba1edc40287d70e321af41938782936b003c0da90d715dd22e61e88b4e80f7182c0078a53261224bc8868925033601ec2dd862124462bbc45c8aff136a2b7c3dd83d121f2343c68b8c79160a01e435e858f0b8e120c26349b5801e26d453dc3e1154526d6a2d8f249173003c891407ba2be29ec007807b160120d63db842d161501ee2dd83c1001e294c0cd860b261224bc4958d81136a18849118aef00f62b7c9498431161501ee2dd83c1221a0704551807b159a2bbc19f839b092a10b449285bb10462c2c6448f331e361edc3ee88050b1e14ac0ab83370fae1a7c45c8834a447003c86b51c3960a35dc57f515f86b60fd28a5c6d51e761afc3628b5e94f7003c53d51238c162a8c2b88a5294f70f0453d8afea1af07cc4f38a5294f7182c53d90d7223b1b1455150d78b76182c29e862f125e46a449287d70b1212b4551808514a529ee53d857116b529de53b896a9b8f173c30585bb256645b40b4845f1b8d41a64c08e95924a1f3a5cec3d7295922de8f188b714e129de6fb9476945f11ac28248e980e223a24f6c7a72425279e305911c93c71de441349b58c164cc249bc0650059230e2da92a491831e7ca41483987ba0f2c54f47b98b7e453a2f9c5bf248912be2da879f2375126696c91fe849f07ec918416fa48e1412007c9e306b610fc100824f02de1fec3db87dd23c6208c4c08985130e231c6fb88df28ee126421e83f7095e297457483cb034207ac6a4800f074e110c0f680ef16520c2c5618187155a27444e79231061a0a0c5088daf012649340a644afa3c626146fb947713021edc0cd94330be6279a24cc39b23c626146fb947712fe242c1ad8499036a45743dc88911d2a12bc2d783f7067e2ca478d860f0f3e26d42b247b982d229c459444afa3c626146fb947702e912668f189851bee51dc1ad8499067e3c6c11d943314b912668f189851bee51dc1ad841113da50cc53b416f849e05bc598824f02de10c40bac41115f105be4f1835b02de07bc0ba8aec874b22f40ab849883df10442dd9493126e237c49789251256230c5da87bb079607ba0bac43102e907be0d09499293641a41d387d7088608243cd81ef00c21a94142833d21ae09aa0bac41102ea0f2c56e41758b76524c49b88df125e249449588c315ba1eec0d083a70fae110c1428aa082df05bc12789e3087e0e6c8ae8411074a10b419f88231e3616eca49892d1216182c0da835b02ea4fcc5964175917a055c45f883902ea05cc0208d24874b05bc1d283dd17390e964f1841122ba16eca49892f124a24b4485860b15ee1e7c9f9857f02d222442e78af10d8a2a820b7c24f095e05bc2188b3082df05bc5308431095d05be2dd9493125e24ac4618bb5095e05bc4f1835b145e16ec0cd910d07be07048c186210f764a341d244af82de2304a5785bb292624ac5da892f13c60d6c2088add251a12ba0b7c16f224610443dc88f7886e2bf2460c411049e2be23dcc3df0822170c0cd839b0e92278c1ad833f2296524c4978925221a460c0e0803311ee3c9478d8157117a22fc4608839124605e43cf8d251e8a15fc3e9867b0716128c3dc8ed5052e1b1a8a5c24f085a2cc25cbc86d08892d563d38796936b01044d148f7849e10fc477c437104505be127843f104e2e5c0b78b54874b0e948af44af8336443422283df250a170c3108add136a42e20b7c43f049e209c4f1835b073612bc2b0879f1e8a448c1ef841122963c940b783810716461c78d8ed51e7623bc45e44af972e12bc127912317360f7c20885c3145a2be4550860b292615c4360892f11ee2bc2891c43714c12e5e21f824f104e448c21f8b96a2470fdc257843f049e209c4f1835b07360cfc2168f1b224615843cf8f4514c20f7c8a58f2502de22f41c59067230e3b544428f3b231719f41295123885a2ccc53083df165a170c5988ab10c16524c2b886c1125e2c5c47bd325258512be47b84af087e093c4138b5596aa52ba85cc7bb22bd12be47b84af1743104457944af887e093c41388f717361bec79f93db095e1f1c64786891e761b045cec41115412e6e2088afa91ef10fc127882711ee2e5e5cb8b5587be2d525cbc43114c12d561f98f2491ef10b459988f71e7e28a637d8b2091ef10b459993db095f4484a0a8ab0849f278c1ad824f036a173425787b723c625fc4c0890b124a28a42da860f0f3e4fcc00788f6945317343db8a290caa18fc2f685ef15ce0f2c0d0926528162b0495b8af6945345742148a2c91ef1f4c0b483dd11222a7a434cb2b061e2aaa257c24f036a278c1ad8869095e2d54007841115ba15842e6889115fa060c40b92eb25da2bc423d92e915e512be434824f036a278c1ad8b55001e23dc2e687d1112205a42088afb095e23d457944af8f3e104403c85b50df612bc578809f154228a45034b958b9a23d25aac8690caa) (ReplayFast.packedGroup 6 0x1efc8b08bfb0baa41d2928d25113094bf61e681c0a5e703cc6a445e183862ed407982098412081c2c585e0a5d3066c10452d98b7a524a963c3dd15351f2e35887caa56f1b2c3648674a54b0f2c221528f89a6031a946cbd505b94a2e3848508a50f0f74a28527ba51e0e4292cc54f0c692e9692c8a310a9e2e9293bc6bf0ebd49662a585491471491e1219332a48b025c8474c938336324a477c86711cd07be47781eea2cb0f643db85bb0c164592920c4cf0a451c162ac8625099e1cc438251698c4a45a223bc4770ae5475e26791d6a47f1fcc82444f989f2147a918c10b26d948962d38076a4470f8499651d98f3e1f3a8e1c7452373133c92947058e0a51328d0c489092d37d66fa8f7704fa3e8a899c59f034e44ca8cbc3212635457e96a86cea2b316a48f28055098115962dd86070f4615928a7c3f91de9452e3609192a25b068c0be81e2a23b1c7c58150f987a2177c8a250d7a0c215e42e390dc968f1a4c8814a6f968e29a41eb8a6e968f0f641f08b46a19b3b5413c8eeaa14f014c0c95087a1fe09aa633c05518cd41e62988b21164e41be26791ee9e6b06a421e4dc78ae647648304dbf8f6e34ec3eb85d324b134ee3db91a094c70f541ee83df14c530de0429078973b36bc76a827d1dd5093e0be824e893316ec24c4b858342082246ec5cf030a52ca24cc8d711ba36046fb849897071eec61b906e945f0c3c36090a68ec74d143b149b58f3209a24afc7551e3924ce141939a91df0f542dd949b06ca5262476c0ef210d20d624490cc900b2bd42958af2892f041492043c5a13a24c203dc83500f64d441e285b50f3e183c00788ef092e2c244028aff0a9218b4600892f02d22494896923f1a7520162da879f0c1e188404f85cf100a2b7c0d087bb1b8e23b41e086bd22a649842d48932900b173c2da879f0c1e06a43e881e315462b340b48565a8e645448ac4497906a01ec9a888ef078a003c4af8aff0f3e183c310856515be06843dd911d0b6a155c3e7926112c225ac48c8df7092e18ba2b2c5b50f3e44742b28aef085a2c2c3db928b0f9d15962da879f0c1e15944b1892d0f9e4d2458184cf020a1edca168b0a8acb1f84307890b129615943fc845f1009257e41a807b26a223bc00783c50f3e027c2e790d715be06a43e8915303c62b341e081691b7e2c2c209842d15dd0f16007807b160a20d44da9351078a209c007914b0daa2e94a0a8b58878b20d44da8a2f0c2e33042ac9351001e23bc4de8adf0b76182c3dd8aff12be2b343d08413078a26cc57792c712c214c46c08b032386189426787350fd2180ca1687b303fa07ec03885a9229200b24afc60b0b76257c4b0896b1b0237dc8e1934916060414a5249b5a62606140c389b496bf1c2419682de936b37eca5589b50d1650aa517c1a92292457441a8617198215649a8800f11de26f45668aa30c161e844da8aff173a25ac6fb841326922bbc5818625099e1c1439884c90c064bf488849b58b92185c2ac931308d6027ca4b817f0982168489a906309a628ba41ac00f160220d4007807b170a2d7c8af879f0b6a26d479a948317061eeca37914e936b1e7c3088adf013e16d42ab85cd0c4206843dd88ed232e1af44da4f35a2be2e1487c800f174a1bec5d2879f0daa2d643608f39276e3cd25afcb85106a01ec2e68611001e06a491184950b7e457c3cf948308c22d7ca3685650d8a0f0448a81e9213a01e48dc5223906a01ec5c2800f22be16d43cf85cd0352184457f809f22a6078c1e0816922b2242c4b1857f16121b04551515fa1f2003c5824b85906a01ec2e6861121f2003ca42915f160a1e7c2da8b8515fe11842b289111b02470e56f912b16152e162e68611013e2e128cbc09f0fa61f3c1e086bd22a616a49784b858b6a1e7c5c2862115be2c2c0d0912b11da260435e8e94a2bf20d403d85cd290a184487c800f0352457c8e1919715fd470e04f915303c60f040b48b0525661edc58551b98b7e49842c484aa8953121429484a8a32f2c145518b0b08c21b143db9260a2bf43e4007879f1609448e260868d0d9d43e632a8835906a23ba4dad26112c2117c48c8483098120d64da800f00f620d45808b0523862b7c04f90d78f76371c1e78aa2906b01ec4da800f1602003c86b81a9159a2c148e18413013e454c2e78aef03c60f040b488352565435e00781a907ce454c8e1407b80f6003c529507180de09da63cc7bb079e467a53dc6930d2237e24dac07b001e23bc52985bb292624bc49285bb12be2b343d0841313662bbc56f8aa3106a4d9a4afd15d030e2a8c56f91930be61af44af8afe809b01340c6490d921a220c10148058dea2014283407b80f629ec00789b511ea4bb48e685950b8a208463c879f16122bfc35f90710a6643345814c7991ea171458249b5801e2c040079123160a1e7c03d90d715de29ec58489b507a22b7c63c92eb085a208263cd0f90a7e2bfa4dac07b001e448c86b8aef18f226d458587bb085a2b7a891c65500f543e6a358afea1af003c03d8655160a1e7c3f081f3001e29ec584862116022a8c26f93f6a173170c1e887bb25e501ee03d88ee9e37163c43e8202999f4c4c1c68dfa94f701ec4778a7b291e47340cd800f16161edc57f91b9154529ee03d88ef001e29ec58588170c864bac7998b010bda2bfc2949197160529ee0078a7b18f3))))) (q (q (q (ReplayFast.packedGroup 6 0x1e0a8e2c5bb23d648020dec19f07a206f238bc717233906460e2815b0321465e5398dc6a2fb184c5399400923b0364070802c8a5714ac85a891d1255452615482ab000600340a9c6490ca6054c12949358ab615742fb85f9126944f6346847ea1631b749cc508d89c612842324929a1be24a2808c5cd0c890eb636a868b075a0e043c786cf25aa171c3d843b78b320edc039464b914e42bc45d864a9ecf1a349dc4f6581663c6636e82b09d5b1abc0394eab8e12141a039c36704ee01cc2d64d3f8eea448269bd0b104a5300625d8b38973f0b2460c4b8997120dd41bb83611d552e265c4836306f23d925c4ce9706ca3a7a5c3c11d1c3d2e0e7868e6f023638a25bfc74f27912de63a693c896ef1e2c3c9839696e703dc42d88aa84a309ec1284899913222b45b8c26b00120ab259dd323263e130259cc68d0da52cd62e0913c900b173c89a802d012e13023d6c1f50425035e04f85cf0c2e11ac98988dd098205fc89a80d723f11b963df940a8c33055c0b9456584fa0a3c7cc44db89b63a841b18f6689b70dd41b08eac8053106c2b283eb0dca136c11087ad00521864653880502d211249758b7707d22dc43dd83c125651b962b2844904424bac26d809f0652528c58e82210c3215943d68029194e20140b484db07d21b92402c09f0b9e34dc0f181a324991b9697583c1100a2e2496786e4900b4bac213880516fe4b345cf480595d22a545c18b288dcb104c5cf4619813e0884194815082bb05740ff45658052088404f8329211a07840d181a7194e49340a3930b030650b226dc221013e0ca40148ca709b6069c0d1947a89b7027c11084db0652036c0a84515a7b6448226dc2210f5a027c19494a316f2136c5a384c289b72de437286590cae088404f83292946173c3d6945503c605a48a983e907d6064c00e80230abe0574211827709b614548be877f09860bfc87e82d68a2b0f0419494a3167218643fd8803166a14545648a9f0aca2b9a401c5431e31145628a8b1b1a7e2b4228ac1a10f6e16ec3fd8609216a2dcc49586c11b023ebc55491c50a2a200a30ccb390c56186480886270c061fa440292ab15a920164028c0096730f0456c8aeb163e4b345954b35966a250487e84c2966b2d4459d8b39259e2cd25bcc22122a60fac1f4809f0b9e078c372832929461eb4a2a81690d1e1b2c344919716f12dce8e48b73239234fc5c3501195622cb42b28ada96f30f044028b789e3314dc58c4805900a104c95c4b79a5fe2b2469f8ae68dcb088404f85cf03c61eb419494a325ba1b9424584c08dcb08848a983eb04c20ca478c82d7194e00a404f85cf03c61eb40c9815d02be528c96e80230abe0fa4a2a8169078218ac30c87af08921b9438091e50986136c33a85a10d7a180c87287db0f5e16ec8088d3b16f22dcc95846e58d9e1c3426286e70dca16843014f198442454c1f583291e320b2c8a4917d08920c1c3c051498442027c19494a30b9e078c3d692dd0d9e130a78cc2610442027c19494a3282e0b7c9f3932480531eb4110809f0652528c2e7865f002e00a4881914907d63c640c981e29e33027c2e78f18a293027c2e7908d1e3316a426047ad8442027c8a48f1903c2061c3d64f19844245241f587ad935619c411e865f04861eb478c5149994e45228e4c5bb2589452604f8221065247248a480db0442027c985814ea293088404f91c90652505c0a3947307d6452498552ff8b761eec30594910c5e1e844978ad9153a24948a55149813e173c2399149030a15dc9f292fea8e7027c1108329028e47240f08185261551be3d09490a38b2ac45548aaf238a2a9a9b3c21d0dad4d269a49366a8db4fa416d825a96e71edc3dd8b72911316ec35f862d11121f3aa35c04928b71a3c130544da89a3fdc3a88feea89b1d543a99044a65f17240c2932ea88707cc0d08202a81b0e3ca06543383b20282a16d42d05f60b52a16c05327d20bec16d542b831209a22bac5c90ae9401e1128a6a9edf3dbc7b2836b200d3dbe1ae83611edd1e9663f8c810c050f4e1e987a4a83b1e7c90854158b860f7c3e949b582d226d29fbc81b264d30b68ed8c2ca7e700e406553eb87164e7a9eac29126ad4f3603480a6a6db3d547b582851e914d9e7618ec705363b329a4d34905220a3478f53499e0a0a5477f5333883652a21d3c7bf074d4cb630485450c65247630e860912394ca60ae818a8a27160c289891a9f07040c7c1821d0bd617bc29085a9042549ee34486d2a4bf20749764f1b9e361ffc4c089850b1e22042ee82029e37178c2ed8f1a9767005400883550cc609da5d1c117174a2e8c2a68bb29d333ac41bb8e98a47b1c64a174dc3a46a370ca3b521da4f60e5274ac60b0b761edc8f1819519da26043ab8e94840f14e42f0892b040d3e0e10e8f828fab16fc3ea517b8f8648f227ac4f527d534de2e7917a99671db469b49f1847e27c22efc3d10bbd25962ac93288937067c24d464d87a21932486c61f24bd21c629a89648bab14a443845d189a21bca2bec1f31b022ed43f18cb2840f03cc29c932d0c6a17542e8857d040e48749e6451b81e6243428d53318a964d1a996c5390c661784495532585b64fa416a531b85660c8416d530986de1fe273dce11024a39ea97ec3c70885162640185890a2d458603f92fca0eb37dc44093090baa08125fdc5bd0336) (ReplayFast.packedGroup 6 0x640158989031a16d407194e5139219ac33287fd13ba206c3a389d50e3e26640db91d113b63d024eec66b0cba26444e3870d22091ff63cf87fd1d7a206c4ea4991a396507c4e2899b0a6641124c4c5610cde1974a7287ab01c61e7c4c4879f044a272433586650e8e275438f8f4093130894973432b81be1c3a071c0e313a20caca728995084653744f389a0865753944e4832b194e26242dd89c50a6210944ea87b70c164c124c4c0e313a10cae07189d11392263ca7894dd0b7642b44d040e3a9ca2074071822524be4ac44e394e519f640f44e240e3a9ca20744e4866f0cba0cac071822725d64bb499387ab138e262421189dc9313271422c85290f3e118481a40e3932a538400c80210146038c19594e5103a26244c889db843e26824c8c0190042028c22c802b004e4c9c4e289af131e11840408da29313276c4fa8991043e504a195d4e513920cac11394e101c626544e3819b03e64b044e2432b83e60804a7289c924be4ac4195830b065e26240cd89c5138e4b069c0898e86570cac00c94e5256208044e4802700424cd408a80a32582263a99ac32b29ca4ac400c8021014e0542195c01929ca2074958925f004e4cd407294e506560064332865d00421b4c0538783060e053aa79c81d0c8153c621194e4a9df0c4c22154ed86264a92a70c4590032116c01085cb29c153ae8a589a6a2a708540d29152a173067c85c503d88b219bc32e89cd0f5640f2a74c21d25d9038e22c801908ba009c07154e78106001aa72c41113813aae06f8eaa9983185c66054e38ab6116c2e48c96a9c3028426053b98e124ee2a6fc21d0ca93dbe315822c81c7185428185050e12038a7b0cf6f1ec20dbc7b75251a4a24672a6ec1f3134150fe0cd943e8953427425452158fc64852a6dc5c90ae54ea63098cc0a36317249d4472b8b7246c2394c7290c9e1caa90cc3d9243149563839254a9b31a4433a54d791aa22b207bc6db01ed5356867885b019a000407a54d385823012a68c1872625533e30985cb0bbd47662d986bf23b1533606482daa997046c6bd54039b360fe46cf48f18f16500c3d54519890a118426684a911e214628adc18722b54bee2de92faa99308dc353893ca98f1b1469d54c58e121e021a9c35304c1530636094c0a9870a347cc54c18a6e4722a5fd00d204e0e747d85295a2962a6a19ac7bf066a46728b8c6bf1a753ebe0cf8b351f5e21b2511c7bb03424c5c9328a228b130c4c2c49170a26f0f440cf87bb24d64a52851c7bb07960c4c89b90a32549145e24285330a2d52f60899242a97309ec7ea54b787c237c23e9c5c3230626d43e954ad83762a6a649c1691925234e2ff8502866b4ad419a43c3902e234a19ac19f066a0f0a9d4c1870aed4a0649789250be62a6a097c12f153543e60cd90f8a2b3068494083a68b1336040e1871f0a761622840d475153536ee6dd8abb239a456495890810e262af456294ad140145669d48ab9296610bc54150818caa47342e692eb2102027c22881e922b20782a59c411156d52c60d282138202084aa57c81d202136ee6dd8abaa52b4a5422153a9801e2ae26ddc5cb1b7618fa8e0c3311fd136ee8e08749239a1c4c2f58abd0df64ea45008f2d0a5a36ec55f51c1a95e2ae456292eb102e19545258ac707be170c8e08ac0a95f2aec8e68abd0c224bac32a881d10362b0456294ab158d52b62a386fb1e5952ae3cf86fb19d917762ee858ea45303cc29a8485033648a459a54a9a9523f4c7cd82791ed152a6a548f5705023d2aa54c27b051a3e4aa52cdd31b8209e46da5221808e4882a51c0b720b91cb639686f2a9373e741488f908bab11842ea54999d7e0a447715497851e3afaa48c1f325bd523e2de9161833e4582382c6170e0907260eb81c90b5930b63458c2ca2a3198c36947d58faa4544a3850898a8a42225b9c2232021217605a851116e60ac207bc74d0d4e144407b872711aa2172044c1b5011152161fb8358a8f70a2c76e42bd80820af2477c82b0082158c477547987360d62a39c1570be101d605b8074a8ab07541fa54379e761f3479248ef91de05ea97ec30d25f94a5694a9436a863088c03d5295833e50c2482c18704d1177e0cf85de90f7172c94a92528413241443d8208a85b06bc2d654278b6a47063cf87b72381505e6778ceb073a32b2a06ccfd28171fcc681523f845a01ea205d23f209d1026204840aa813006c07253e58b8e15da9ebc2250b9a0fac0c3917d03c132be1f58caea42f065c90b83c103c94f4e2308fde92f7066c1ef897aa79307cc4f340dd8bfe17bc23780dd0a09457e347915e9f7f1a64a064b718d4e1b7c5b84bb7a1fe437c5db864f055d37d67df8f4b051637d27dfc245052e37d26e7cfbf0946373a9e2c6890e194ee630b846b0a05469e16a8ab88c63469c31853999c3e04646ce50c5a18a034264bc627192d168e34085a2a3e74f148f95323847e09041845133834644ca02cc18300b14bfe36083e12811425635590950da907de0fb8212a5bb4f4c82c52cf802a0d6239fc0430e7e119274cce9906f2509a7b0c3771ec14b361b28f6ea58b07740e685ac81d303a445382b1000600349eb40e9a15e22ec07452b9a5723de433f8f72a5731a1c3409032a563207497552ab845e003a8fcc19b0f764a9420a9436945f0f74517497192e219d28f5c2ef060e)) (q (ReplayFast.packedGroup 6 0xa341b5824b049a43dc3408ce2a1ef1564021803b19b6285c6034f6f893e3372633c08d05d232a250dc0450b36164425f80a6919b129466e476b80ba047c04543e3860a33921b8d2e719bd09462ac8051227a125466e812b011d02361b5827b0ab20944446884b011a1a1c34086850cfa336c6718ce719be285c9a58c0717ae00ec02f92d70116021c24a81b918ce312a046c37105de09ec128888d1096023466d804307c6301c3b5839d19aa090c1b8893717ae017c4668a1b19a136ce09f8c6e86e331bc1f18c0706e2011413d8251185e1dac1ce8cd50aba0e6c2af8355110a43fc1e082450ab249b49c386a5246e337a1b8c27b04a2023466d8043185e01841f18c07111a212c44290ff17ae0dc408f935c86e309ec1b89215010d1dae128888521fe09ec3b54a1b97ae336c2cd859119ba1304250812b1435233608b8db301151dae86c82670d4e01846728307185d0f8e128888b119a221487f827b048a03243b5839b18de4db42ac83e3036a29ac96082d48ed731bc7b783c1048a1dac2af855d232233541aa8399008e1564934476b848a09ec128888521fe3dbc445919119aa1dac2ae855f21ee0e6c1ac83f726da105a87bc24504f6094444290ff1ede222c466919119aa03242ac933521ee31bc946936d88824d769608cd0a51b0f0412283e3036a4a3453550f78aba2acc87b82dca66b15642af8047070e064a8c8c265078217ec2fc85590abe16742cf8333073a0efc20691911896011c0c6930583a231ba8c8c55f02d246445644f6f84a2023466d8043111a212c13d8bd700be4b5c0458bd71b67128466e408d911e248c446884b04f615642af808d180e00ec7b78db3260a2f5a6d9c55d0ab24d2c66f86a519ba36cc24a86c70eae1f34671939d19cd36ce2fb85590bd236ca98ccce7261f1fcc671530580be4b5c1b88087189606d40c652d782324b5a7b7c27b009601545eb8c4b00be06e41b88f6f25af049461782ef19a136ce0b7847a811b223c491888d109609ec2ac805119ba4b5c66f934b227a2f5c24a803500be02346d99215836a485462552e78f9a339a96bc559142e338c02886a50eae1b1c24a87cd2492339a128c25104f61564343868119b6338c50b9363180d0946128802f006a00fc5eb8c4b259b49b463752c185de0bc4617938d19c94a5e3b89130926f01142ad855f016e24da51dca3b19b949b62ac855f24d307440c652158ab2157c0264be1989a06e45ed437184fa00d41b881b917c209428e8d0dd1f7e37e28d5c4e71a8945f62308ace9c8f40841b7904e9c83390c7208e46968b0d6c5c48b451d3139062718e409ec34b347b04e9f8d161ec274cce9906da0dac1b78e9e8c931924158517b892a49a2203c6df080d439e36f80b3080f4e6c87382ac880b101c2024b418f862d028bac15f031945b630585bb25ae4832882c79f28e1168e30b8df8876f16ac1db45878076168a289c5870a253a563ee8e949b7f16ec6df4b5f8c1e2d7a7b7c031277906f62e181bc8fcf08047b7472d8fce1cb2844c609211142b62e2917ca11b19fc846507b828a50ca821c2c9252d0da61b49472a07b0dd449342bd8d060af27cec0492799334e66980e29f2b01249f54c49859a312262ac2d318a91bc606286f09e9b067c9ca4f478a5e4c625afc5b522d9159e2e185668dcb06843724a6f81be2d7a531ca6314dd3d06309926c9dd73c3479282811dd537163f5917a9b6706e40464da38166431212dc0530712096a6b4c5cd104d32ee0288a1709fe4c3c9344cab9ed60a2c7a44ca785060a04a5244778c2e11da4fac9f5194e3d5c1428f76994f09fc13c8fe693eb3e8c7c982911e95279e4f389f520f60a6c14c8dc493eb279c6e08f91053a3e724f3c9e713ea0a0c1428de893eb279c6e9828b1fa9279e1408289050e37624eec9e713ba4db414082891eb1279e4f3949b051a0a547ca49e79e923d1c14d8f4c93bb09e413f94b8939b1a049ae49c1892a124a4d3cf431e661d3479f49398cb645d2155c6df07f20aaa3e9c0df0e123aac3bf934b02950cae82290490e9641320dbc66b0cba06da071c32b0836038a195c9c112720cac4e889cd13aa1edc8f189810fa60f744d349cd8862038a3e9c925221a230c4e693a90fa6265249cc0e3065600640158027004216ec4e081ef292624e44958d8123c610b44ea49db8b9a08a24e4c79f1c0126e6634838d19b1145e48389810a2d26861e091aa93371eec0cf8918933337e41c785728af30e0c1c285788657268421780e381c626e20dbcccb065606da4c8c22725d5262614d82951b651ff6361918c836f116422e86150a09038e4e480190cde00ac013865d0042038c0db85bb13a614dc305862f125624bc6c08925242a27543fe898929c632ac4d787ab0b9e1e7ca0f899b208526262dd860b0c5e274c4978925003200ac0138021132a26244d7879f1ad2269a4c4c9950b76182c31789d3125e24944c489a708b235a42b8879927ca27124c4c9950b76274c305862f125e05a44d386c107c24b0a3fec0190056009c01094eb127106de4e880e313a6038ca7283f7139200640158027004206dc3fe8995135e1f844c4842710364fdca6e89a11322089c4e3898f0c2250fa4c4c6130b8a188c2ad802b004e32ec0ff821f0c7d1ff69d489cc836f26244ca85610cde19743d5879f0fc2) (q (ReplayFast.packedGroup 6 0x9760468c9101ce335412d82cf19c60b3460390fd19b613ac2f485f721fa142c568425b811a32441b1836518963efc673408f811a324407382cf19c6023c128424d85da24d2047ccd7011e2f5c0468c9101ce0b3460380310b3e16447df8c4b03ce0db40dc8a4d14920e141438cd5195218641758867185e214c08c833081cf023c5eb808d1922167c2c880e704c6312c12e838b19ae079c0dc8a4a81cf339c073808d1922014c673825b21d2335c347831c81cf02346488559189642cc5c08cda811f0bbc0738cd7011a32441268fbf19ce023c60c831d8f9a337a047c08d192209347df808e849b30bc0738cd7011a3244024823d0bf617dc2ad85590abe16742cf8c4b049a0b341678c07018e338c0578039005a016c0348ca9046e4c649cf8385077e33541ce8157153e26c4418828910a2337c068934b09d6336a128c7f319cd09360738cd7011a32446028c190d320dc2073c08d192201249f58ce701ce301434a930e81cf0234648804927d6023e67382cf261d0236046831d18950236637837b185e00fc1288cdf011a0ba4654827f0d4a01840738c7c811b023466b808f03b20dec617803f04a2337c126824519a20b541488045027e31f444290ff26ea31c4654437b84a2023c126808d19ae0914032837b18de07641778a1b05a90dee0468cd7011e0dec6738065007e15640259249092a48dc1288cdf0cfa33441488c7d111e15444918ca927220f8a1bdc08f08f20dec09c8c6e889f012c5a3437b88f200fc1288cdf0cfa0dec129888d0e22113c28e8cdb1ede0af228ec08f049a17ec2fb855b0abe012c2a88ca9047e01a492691dc889f113c23cc03f04a2337c33e837b04a6221487f847919b6154c28e8ca88aa3094466f86a504fe023c025888f1246221487f824d048a15646689387185e1a8423f84950aa21d7466e46a18cbe1a4c49b82d88a3b094466f86a504fe14749c38c2e8a3b023c025851c8aa7023c025808d19ae01a461880a08aa319f413f86a50d8d11e601f825119be19f41bd8253111a1c444458867011e158c15e849508f1094618e8251189511e605481b502f50c7604780472599094666e831d04a2023c2ac934b19b60934122855d08f2334416a8551185e048c50785630f56339a2a8c08f008a0c7428ec08d19ae30c49e34479849a023c2ac934b19b6010c343837504a6223c41d888d0e22433c18e82450bee17a423c851d180e0b7428284e50eea2834232854d163d14762fb85e9008a0b4405b89e488f3336c2fb859b0bd230bc2908479180e0b44671850309c611945bc849519ca1dbc51d4479823a0cc605793f2863b0c746378245049a023c0a282d4863b36cc047426b892a02a2128c6890d164c62047c31d04a233745eb826b185e048402e859b0bee1484047803518fa287450f888d0a6250d2128c24d04a20c84668426b97ae094466882eb195209f401a826a863b2f5c13e8ca904a20ba4668426b98fa221487f8b6884a32f5c01a828f18fa221c4588cdd025609446728755063109465eb8cdd006a0a3c63e888f12462234425825119be19f43ae84a50d8e1dac3528c2f060a32a2128cbd719ba04ac01a828f18fa223442585590d52094490a823f002e32a402f808b092a128489e8cda84a32f5c66e812b006a0a3c63e88871162223442587110616023c12682450ab2166c2c88ce305b242343ad8cdb063a1a340288251087e11fc8f281b501be08cc637419d87624fd2047c33117ae334401a828f18fa223c491888d121e212c867888521fe18ac5df85f70aaa15642f4859119ba18f4095808f19be067424a84a119b61a3489e847900a213742848c070ee64384066869d0d5e00241358ca8833b04ac01a828f18fa221c458888d10961dac0458c2f00be32a4357830513b23394671874d0631023e095828f006a19f43ae84a50ed61b1c2a8808b011e154c34f86a30d42170c266819d0b1e241c28e433197ae0cc401a874921ee338c3408a2119be0a5c63e888f124633a43b88ce519ba1a7c9cb4a218bd216443bc863c8663113c5eb80350662288463ed05f04961a1433e835b19ce319c66f4a2199ba17dc2cd8885111a43fc4258b69185e148402e8121143a2884299808a96d30bcc1758ce5273632a23d8c6a92429113e190824c86632f5c2cd8591052e09f466f844f195109362cd8591049a33a454d833117ae0a5c13e8cdf19521de4227c6d50d5e448a198ca9b0f6233a4227824d011a335c2f4859124d20cc43bb877919be18fc13f81d916d232a40258c7ca4d317a42c881450c7d42de2b184eb16d531f62ad855f047e01a401685fb0bee31f4050813b018d1ec63d890b7261d48de83d8c6e96d3336c6718cdf0bee166c2f4859119ba12fc281849f09c62da285bc24d089e42dc674444f849a02342278cd6a1ef17a42c887770c79113e2278c6e98cf15742ac8e9e8f63339c126808d19ae17ec2fc8ce908a22ae43d88381081a52ca3d8c24d011a335c67484510aba15643d8868b19be2a6c0468cd7052e0fd45eb8c3183b231ba126c24d19a1179e2b18c4a84cf0e6c133424d849a179c66f424d849a4cac654424d811a335c54d828f18622f5a046c08d1952319c6688441051a093444388b121ee0c5290ac55d0ab61a2493e5191889a33a287bccd121ee0c0461750f782463372126cc6719a2) (ReplayFast.packedGroup 6 0xfe405982a9114e22ec879800b07360dc408b812502362f246128c4303b24342005c3370672002c328826e86e30fe415488ab10b617e42fd82a7066610341838c2500c203d4100843d102231921abc13904510c76432861884a3094465c4263850a32720a9c1530c960ac212dc369106e22a4154424d80760a3412540cd85364eca047c6af04990226047845f01921a3c2fb85590bd20c2c044850b019a2fcc27594cd21d22dac029856317910336064830b05b603242f4845f0bee142c2ac90e91536014c14c8c53216e34c2044c23d0f6201740478683007a1154059835b0d1e08e42ae855b0ab2157c066825b17c6314c69a812500a60e0c36f939321d2343445383f90f1222ec4238bb9067a1a7400592550da21254044818c84b7023c02e823d0f620334059825b04c6049418e838318c211049be431d811e08f43d8805d019a096c1318125016617ec2fc840d08821a3c11e855d0ab616742cf937d1a360fe49aa86d90cea1abc1df8cc7073a2d32131c05d01660d6c5fa8bc90dbe4e4c1c1844126aa229c5ef811b11760fe43c48bc722120c045e9425b847a1a3c2ae855b05320a045e48bd300a61abc88c90e8819b1e642b185910b3e05a40f380b30ab20e545558a5b019a2f8c69a81252726438c9f940cd8ab20a6414083cd17a60ee4573408f80ba02cc1ad823d0092306404782cf0f620334131825b09ca09b62b1803d00ba02cc13688eb057a125418e93f3109a437c9c98d52863b045c9f880a484db02cc42b886b115a44bc0bd9393190e30fc073c1b501cd096e01e80b304b5098e01e819d04b74314415419d89ca33da066c08f0d06115406684e5033a012411e825b0706316212dc05d016603242fd85f70ab6157c12d8069005a097618080c684b74e4c45686df04b61e24689425ba99232f20cec23d0f62354a066c23d011e1ec460c82cf00921a0c22f805d019217dc2f480cd0a0a0672066c03d0166318462686df055a229c45590c3219e11940668495022e046c05280651849067611e808f0f621a0c01e805d016617ec2fc8383081a06741fc8d1b0dbe0ab445388ab2186433c23280cd092a045c05481d118ed06762ac879f1731023e02e819d0fe603242f4845f0bee142c02e85fb0bf216742cf8c5f1a620e0c206808f1a320efc66183f9073a096c5be419d8bd2032422f85f70a1615642b1819d1636096e2728d50833b158c059817711c6437c9ee408f8d1e08f4046c6af04b5022e024943280bb0234648808b00ba023c1c7819c84b70c0c49a425189ba48e2047c08d1922022c128838519ce0174046808f19210946128808b0aba156490e425180ba022c0468c9107160676673808f98aa4c3a043c9330506441a02ec05d232231ba02ec08f19a2022c0468c9100ba004412a804915362ae45eb829d0506110466f8ca9033a335a02ec5590abe021c0c6805c84770a041ce8b4e81cf04e49e3405d810e023c668808d192208f42fd85f70ab6157c625805d19ae110452981b915462f5c6378281195201a401680a10272031a02ecc4b0bf617a4045808f19a2023464885f90bee15641be838b081a339c0738cdb247201749a58cdf19ba1424859875d0e122e6c584405d8ab202346488c4b0bf6301c045837d19aa17e4206838b19ce039c66d923909ba055c11d8039010e023c668823d17ae0494069884d00ba0944637405d811e33446038bd7024a30bc02e80af1052052c4c642518ab6157c108930b0451039e2b18af708222c12043c08f19a2301c045835b011a32440da80e7189600e4128837d19aa18644338853109244bc6178c3117ae04949f980090602021c1418ca884a3023c668808b011a324411e855d0ab6335c2208ab905b6095c551829b0502337c65486af2231039e982808d1922022c0478cd10712335c2208bd705322a8a045c08d192215642af90a70abe15742fc85fb011610341aa83a90832023c6688cd70882312c1b68acc811715742af835719aa023c668808d1922022c073825119ae0ec4654825b0092014c5eb8c4b05060d8c54e425b811e0234a368c9084a33354047808d19220f041ae825d04b5039e0468c91009e09445eb80e719ae516c0468c91009e0c72073c08d19224af4671804f0736023c668945b0762337c654829d0eb219e4466805f0d4a4da4136408b8aba157c1ab8cd5011a32442ac808b06ba0d940738cd68117022c603825117ae0234648804f011e3344a2d8cdf053a098a198c59b0b22131a128c08d19224af4027946b04a2335c18ec08d19224e7c1b8425199c602346488f9504a1022e047808d19220324045825b97ae0124a36408b8aba157c1ab8cd5011632a412d808f19a203245598a9d264a0a7400893f519bd097603c808d1922167c2c88cd704ba312c0f381b9149909762ac855f214d022e018808f19a204942ae855f06ae33540468c910ab209741ce8cd701160d94073d33f19cd022e0478cd1050601e40468c910ab2166c2c880e70116131c865408b99be1a940478cd10506017c66d84a30116421c421426399be01e40468c910b36164487e8cdb098a128c5a440e7811a32442ac868f01ce319ca078cdb1696179c673425d811e3344141825b1685039e04690fd1921023e0468c910aba157c04780e706fa0ea41aa40e7811e023464880e7059e338c12e838b04a1)))) (q (q (ReplayFast.packedGroup 6 0xad4867802d225e019462040e7889a03242fb85590bd211e41b8824d08f2330c2268c470072022466380c906b617dc2f48cb90a1619fc27583fd128e25248618865219e20ac6648385225e034c55e8cb11856049412a861917a6039c6354479889a0934044800100ba166c2ce82a90d7633343b99042889b09342ac8c8d05220a3c65f8bd3269632e422684e5197911361ad8c8d188e00e43438253111a1c442ac8465105612546168cc887fb1d3c36d84eb0dfd0fee3f98d6287c717dc2ac85e906e3142491c42a9848215742ad86e90d2a19d2136cd630fe63572131c55921662b042b18be6849b0004125c2f500b9033613c826281170a149ba408980020bf402e405ba19e22fa005c281053632fa000c00b0486016c05980c90bee15742ad85e901123164094808b0dc61ec462d875d019a137428286930cea1a7435a8c47050a0c6442788b300024e0a066c00b0486016c044808b0f62316415380c90ab2166c2c880cd09ca315c5a394590096131a066cc5904861ec462d875d061615642cd8591019a0b541be923918a6315c25f829b093e2d8a066cb6d0ed23192045cc59019217a4153830b0bee0b6c0458c5e811303242f482a70616033416d85f70a122af4005835b0ab20934125837d070a48e41288d4d1aaa02246a0425189ca46aa125c03901661564128812909ca139c9f98ca11a8a3574428934b215e2fcc147824a84a315646a68d511936161c27581251a824d2c5f5424d86b603242f482a70616033416d85f70a122af4005824d04a209b41c082a91aa20c563f98d54855300e4059812909ce4fcc6508851215e462a136cd3109ce34a2128c29b1535093635e8abd0ab22b042cd859106fa0e1491c84bf05522aec3e684611a8d0336005824300b602cc153835b0f6203346a6824d06fa0e1469487cd1aa9093601c830b01920b5464d918b1ab222343b490cf158a4fcc1898c7f089a469a066c00b00b602cc01c81290196433c45a8851215e03241ad80cd049a1d745628769231632941be83851a7a1f346ba424d84861ec4371835b1ace1da48808c9d049609e41818cbe819b090c3d886e3054e0c2c2ae855b05aa095c1be86750d6a03346968cbf08820a0418a40cd8eba0c64142829b1969002e02d800b01660a9c18580c90aba156c6288d1302524fcc86788b5019a1b8c12682d504ae08f433a87b10d6a3454658875d050a0c62126c9a91a3e1ec43b48d150eba2b12066cd13019217dc2f48d1905b6022e2848be480b7093402d800b01660a9c2fd85f90aaa15640668bc11a363144658840d272600e41b888a711560fec1fe90f3219e24cc9f980d1225e2f7c63b811709ba30cc0329239011634441ca84e109d213ac3cc891f12f21fe2066c24d00b602cc153830b06b615641be83850aa2095406683e31a6a32d469c80392726229c45590f3219e24cc9f980d117c604a426e826d2472348a066c05b06b615742af8441019a331c140882f08f22a8a066c05b049a11041c2837d01660a9c2ac93931156437c86788af019a14746238cc9197e00e4044825101a1147622080b32726229c879835b0aba157c353828121b20e6c28e83588aa309341c2837d06b615441f18c6508822ae42268c428aa315742af85530aa234d22a9c559158200e4059855d0abe4e4c45590cf01a2137491c82a90aa311044178ab908f30fdc9e142a99a72158c691424d816609346228ca3272622ac86793f30252326a126c30b01920a9c02d835b00160aa416a8559049a0f041c083e3153609e4148828f199232fc5e9934b1582158c65c42a98166346c6588c95272609e461d424d80760aa4442824d049609e465a42a9816615742af90ff21be4e4c69a8cc7051a4d4c154864f07ee51e486c405b801602cc02d843f08820f8c01c84791a36343463b93931156433c9f9912f024a30cc5ef81d906ad11e601c844104ca0a9c18580c906b6154423c8d35190e0ee41fb837d07020b546518d71156a1a141cf9125119230fc4408211170a2a0a2a8c039088202cc153830b06b615649c988a7115642bc86793f3225e03440948125061a13749b1855106fa0e1491c8be31a72348c024826c8aa30c0461443e3801602cc1ad8c5118c2314c9c9837d0702229c6228c63215e27ca1bdc68504a5016e00580b300b61abc1bd8c5118c2316c9c9875321be22bc066831718a60a441be8c4486f702cc01c83e307ee0dea23cc55d0abe11e21f1c35b105d016e005835b00b60f8c28ec3f7105d11e69e08d1a87c700e4059837b86f6346c9c988ab219e44bc1808c3286f715742af93c080b7002c059855d0abe3144630939321be22bc9e0841b0016314419f82a7061603248d3837d04ee314c1808069184a2f2414c910a801715742ac8333243a016c1fc85fb0bf20a9c199840d06e2002c1818c4680b70fe42fd80c90bf20a9c199840d06e20dec612811b0bee031c059800b188e0aa445590cf18c21b7c1f1805b10ba31621f1c23f0ab6157c016802f225d0dee1fc85fb0bf20a9c199840d06e2002c1808c4686e30d6c55080b3055220bc455830d2745002e2fc85fb054e0ccc20683f901660d6c15488ab219e002c41793f3061a2a82005c3f901660aa445390f304ca0a9c185800b18c224cc5e4837118860764184835784220d5a005c00b06e3111c621400b86b6) (q (ReplayFast.packedGroup 6 0x154c3674bc782d22f1a843d037249e3942839c7bb07964292830c2191729410e35f90269a0348848564a3b8d4e1c9a4f1ca3b1a01114622889e29f5f1d4483943b78b3e0eda7cfc22529e5214e275885284db1a2c1364f6f870a4eb27b6c22724bd3dae33e93d4960b30a45824d378b9234da7acc41123f13c6e30f8f1a81ef018407b4f4d8b4a44ca4cdc5c313351f4e19687d29e474aa49cc811f29953b4e30985c505be0b5c05d94b49c8f0c8c6fac7090efd36de0408535000d36ce3f589ec9b1f170c7d74d878236363a066c1a901991f063e08de29ae31ea4a4f4d6b870609a26b3c345237935866fa800680eb0c8c03a480589a64c4c235817f100935062668d40874b00e41d24d5388d6141a6a6c2230ca9350629491f49a6f061423b4d1fa1ca1d024b8c4c912e133a610a94b099cf156453d90ee99cb148407145198b6614a428c4ce39b02478266fc61525153376071930a99ab1ce43d94c2b99aa0e4a49ec18301c91c8e0c1825507211c863848c2a8ddb1c84391893c8d671acc3764cdb856a0c2266bc6a9061133568bb839099a3044c9204ccd890a14a40e191d4998f205c83f4caf80860aa2654c70b26f1329676c8f0505163672651c2d717320b6a3a0c74501c61d02081c10324811ff629987fc994344fc906420b8416180a64ec0790889311e1008229001d23e63608d950b1a49c243bc7fd010a21dc47c4c29988e30a264cc221295d311e20d8af703e6107c5738425188d325614e919299233cfc1688e28991b08846574c879c7a385c0918e5098fb0044a044c778a82001a637c28b1555319e886916098cb422454d45179ac2145a630c1bd10f930662dd8c1898b34a0c92c4c4b941e51d45554c4783d62cb2622c5ed0bfa141261fc7b7244530ee0cf8d94986b03849b04c319d5643f45374c2f8e060adc16d4c2d8e121df2615c0df263530a62118a92984b391c810836b06da3dfc7df8eb4983349646db94ee842708748cc85ef0c8a16641094c078e7221ea5fbc3cb28bd2fd65f783c9235d2f265eb8bc897d709fc6e04be785be0b5453d93e697cb1bc42024bd7a1ba26625e7c6c50fba16fc69d47fd8b8202143fe4bc9a63a47449cf90d6978f173410c81a503c52f0630a9168977f52345664b99809e516a2c3c58714a52e0629e934696db139c72046318b7a18c25b5c5ef08192da63dd91c896c7196c8a84b4f8b2a165c35d4b498bd617bc0634a6d969229b49f08b4b1fba2d3613c8f9e969709eca614b499ee23d7c14c82811b7a4f847a84b4394da3dc47af82991b7929b65368df1051a377a536c29314d928ee22d845d0a3e038a510c45b08ba48ac0714a1f8f021aa43c2425f8e72038c12f4a1d851e3fda50dc6710f8600b41a6879693e7433478649ef8a7e118427749e5899e1cc20ffd487149905960b281fe93674b5436949a985323db24c6c047031525e69838dfc92930c2c095811f1cf5251e32b91da926706f44c0491f80464cf2487c90f06ee0dbc763490f9e460dac769450b8bfe07ec88f850a920f069c92248eb91d60a4c14c8f5891d73f541478f6a919b2084321488f95022a844478aac9173061c19988b187d60e52447cdc3153d222e1138654837b44347a681690379221e3a687551e0d21760c791750725211666c884504d1216e1c2939e90a719fc01e84649097212c091812b1b0d212e6ce81211cc921267818da5024a3892423c84714ca29a2423ca651171210e16790b2906702cc13e8406905f396c72887571cb120ae1a4879690530ecc2d6476f8d1e1b3a3b5c7a920c11b4674c94051ec11a86008921e8cf31c244f7465194f61c32327c5bb0f4229dc4d944e9884a13a2325c413149913a62748acd0fd2179e2098aee8b0f05c4582455587b205c43d18eb08aa71a343458df88aa30054052451d84321902274c7e9291111e62e290a0889b2a0410c8aac87ff46bc89543fd882a2aca154c6811a6e1bfa073c68126b2249a066c3e703cd0226044874f0eb6354a044cd6b0eaa3542000c0e70112000402e82410aba156c2cd859d019a1ba41fe83ff05ea0aa435d94d907310ffe2ae8559273a0e5a1fec00100ba039c1fe80cc855315742af82a887fb1a242ae855f04da0e641cb82a987fe0ea41ac426d8aba15643d540cd819a039c18580c905be2a6a131c7bb16bd09361268d5c84a3317c6b685631a8909366b687cd1a6108de128824d1a81039e06480e707c608dc1288d4101920f8c128824d89d6354211bc0c90bd2039c2fb83e30a16033455340e7800201741648a9b019b0224000805d0ab2166c2ce824d01ce0a0c11b80cd05520b2435d8c1917f22f243b991f304c62fda066c00100ba08dc07380cd04f20a0c5e7855926961ba406485f70bd214149e28773194908de073828304f20c2c06485f70ab217a411b80cd179e32849a5850b193213ac16f8abc846f039c142828305020224000805d048203242ad855f046e314c69a8d3117c634b401c804918320f8c691867f07fa252415a90cf005a44bc0328c34846f039c14282830112000402e837d071609b411b8bf306e31fcc5fb4237819217a42fb83e30a1615640248c19046e317c6b68d450ac62c6c1288d50846f08dc1b88c6118ae314463186a70db6115433f83fd0f1220ca1b8c2410ab6157c01c87f31ae2351c33f83fd1292) (ReplayFast.packedGroup 6 0x106c0cc8449083e230a61dca51140e2bf457d8a890f6e4bfa461c3c107e233ec61484252656104c46149b188262b6a4d6ca1506222cca461cafd15ba2b2c57d86c10f4215fc4b08d8122551bb62118a8883330c7c0cc4631a33a170c63389808333066420d863107ca4cf2318c19915d2106c57c8a11084a2cc48ce8981221a4cf41f58c3b14b9066620f841b26a610941f5910f06b60f04305935525a626c44d68a4f15da170c03f857112a24bd43188c3f29262b84543816915d624ac496892f2106360447e8925221a2b9490688c324fe1f5c0e087190dda30a43cc86bd033237d443585c70aee2b8c0bc845f0072513a969c60b25c24b4a9aad10f142a4b8450252d394c216f4969948ea21f29445038add0b7a523c8879492a6a710949aa860b26a6104c4a78adaa6ab2b743278acaa6a72b7499fc41315914cf657c841315ad4c2e2ff85ef0a0a0b4c2814e9f92723a7a734ce692616365c14e8ecc849309246ca50a78712435a749ce8d050a3a4a2b2d33f267a159485349c98b6a272299fd33d1b7a09e46e4533d9bbe15947af5335a5ea230a995d42715b54c96a138ab09cbb2c8437d8b3286ab00741aa4e5b9cb61fcc72e5207a40e36522b3c7b70acd25ce3db87dd0f3e25cc46153198b7e531a53bc7b714ed4c3e1428d98a61739a4148828f1b4d4b2e30887f894ef29dc2b35165a59616ec985819b0c9e459457652cb96622ba49658a5ca61729849d28a4ea60b0d547b052e79b5a1fcc6d44d058f4e3412971c5f3111d4af63629468a4fb037c3848eab257a28c487e927c96731c247558785143e11ac59c52578dc61d1a15fc2df05b6095c15f4551803a1542402c6c1079e409a009d4d10b9e185c2358dfb100a141492b93b9002544762a7911c975f14e45d7516f848645ba3b1c62d0a921b0c3b152d786b2487293ac6d50b9e457a5dcc74b1fd51e6e2a486bf23911c761f983948e37483493a871d0e361e743cd8bb8a59b108c55c46ed8f3a1e6c37652c18ed2511412f51978b92465a402c45d10094af619694c4a22f0f4488b4bc98c262f22846c5cf2119329e1858ca6a20304cc88043b78b4a0eda884c4ff2211363e1e58d8e90ef170443b450b8bde142a402cd3710094aa605794d4988f10fc6234a1b8cde286a458c187116111e63098478994f0994653410d8226038c086529fa74e295a3f3c43f0fcd2e9e29c8ba6a51b295c52a912914b13fee4a88a969fc71b045ec4ea79d4e3f8c2b18ffaa4fb0bfc16c48a1914225b23f3c7e7001d49ce583800f152948fe100923ea4db0a6c1408ee2a4d34dc454d52198f464862666cad1159e230456c48fb999a23ea931c9751851492e92591070106295289ecbc300022f6a6c3c033227917562d985d49b0b361c6c2524f84fe3722925c1b500fe441a416c82d28b21dea924c48524c6514c484858d130647828cbc1d1232d491698f8e28948718840d087bb148648d291bc1f315dd48b608d81291d0d43de87b8b08a3df01ac84251e98c1e47ba069d1e92716034a915c06700d6426a914c17d23f5145e35f85330a2d33d63118c69215a12cc67a4493a5aa12d4249455595b629840c7855491e73c2c3e68f048ffb1b0c47987fca44b25645424e699b3a3c1414b8ec29c47368471181191cd145c62df9170a22f1eec88b51dd887e4772911c71f14b14886523926514a1487e20a8a4ca42b0c4c50051f98cc2198c3f745e18a761782414c3b5105125564aa8764a3eb134c06c8cde8bab18342ea51f39b3a3c042518f04a3df184458d4d79824604a46bc4e0d824e38328f2cda128f63c7a42ad2a510aa2e128eecc47148d3a163cc879f120a283a73bc34902cd393e29285230b2a17ac31f4e33801e2a0a70ace331c2a049c7424e33824204647274e0b9cee38cc0908e0a9cef04640938e76a23b150c51946d3892a1b4a859c2c921651c5634a82d30e291eb62978545175906ae0d587ac99cb116c22e8ce486a300541a84fafa9ae1c9a459c317116622bc85790df22392f76a6b8fae939b16ac912405f939a017c5ee4a4588d629128edc2cd253d475608f936492fb019c4be51d180924e7a469c5ef11a51b862f686e0a35f17bc925448189ee12028d5c6af0edd2f262e28bc8a34f076c0e585aca3330df43cb50e1a1c22a028c8c6170aa5251611e8944a2ef1a3c87d43d383360f4a8bac629285931c60248c7081a706c41df40cf8f66165483f4003819e000c06951518b3a17e440a513f92ea48e25b8d0df16e111f624a847ca27b06e430c51338976141a892d12325c64d5a891c03b217d447e05990cd01a1251634c825e8beb1d6c09185f506322514323511da726000c82f46a58d4a1b1c4918898980b1a541678c04a23300f409484e5221749cc0694bb7976e221411a50c5807a431423251098d2648b2871d0e30195441e4ff8a4901022a92874d0e914b5430687f90c0a20301149e350f7a23a2c2a877d1ef020a1ce42928a798bd6165431e49fb93f629e40418a68a1d3509c53050e193fe29245549229154943765908461162d43663cf8b0496df2dbc56250d1a8fa2c72866d0e3272542de3cf8b8ca14f0a0c7a84a31865a037c0a64a1996b228640428a3096b3020403f8b58a14b20748a050a18bbe2602846c09f098d30b61918c2c92cb05f41a091bc8027004c30b8964a113))) (q (ReplayFast.packedGroup 6 0x16ec8e485d31a751f562e183d925911bb61eb90248daf518c6c2811f024a385a2dbcf7f204209ec7d5457d95ba0f4463342d39ec237cc74c416fa196140c169816e884f16d41f443a793622bf21a9c39902be0e4a115c41f04550c7e49991fe84570c7c115821f074e2a7c5408425156249941a943cd940e4b4c50a43a7883e109418f822b044a087c1d3841b240e2b721d3c42504560c7c10f822502e20e9c21387bf0afa207420d87dd0ffe2604886922100fe0f348b08df10b6e02a46148613214915f618f84250456089410f9207083630ea213c41b240e2bf21d3c9fd142a499420d8a0684570c7c1d3842304550e9e212831f042e0e9c54a8a871532182c20d894f15110e9e18f8425042e106c1d3857d24b510761eb8ac8874f0e9c574431f883e1074213831f14922a7c1e8841b0846420c550463194e64f1a213c31f083a109420d817127b2108c90388c2883b18c4556841d0c620c7c5248a9f156216f4305913b06a51076318841d084e223a325c60b24a118c6212863115d245ac5764631863e106c212864b14ba2be450886311661192e8878423240d0e9e598926515f10c7e20f831f074e108c540431f884605c432593d9074e2a1c1e7831f084a1b5a325c41b0c96108c447464b874e192c2118a868c970e9c20d83cf0dda1eec3f08423084a27f454a8a990b76104c3058d3b284e065454286c518521514546818726262a3a1d3c171074e106c100888f084a4f645578a9f15622a845a8919d130219544928c29089247648e68aa4874f05c41d3842527b21f5457685670c951f561d38171063e10949ec83cf0daf1954614879f0ace2ccc4d686c11fb6461c7ea464b8caa30a21d3c31f0402106c0b8864b084a496c2be933d13a22ba44e78b3103420f3c8ce94270dca26044c28c290666231c440818722b60e444588723074e510c0d381a304ae1e9c016826501de097c66d457da8ee24ac5da857d246a2bb2325c31f02e2501c22945678b6a509c1f483cf0d822baa224cab1154e2abc8f494aa888f0a2476c43e98f6e1e7c83491e287cb4a4488b42499fa20fe47dc4199a67a104c3278adc82e30f040cc824902e20f94552888b1852089c3cf83e9154e2304557881d122617ac2f686450b2a165c9929289102a48f455443e9911630a411392ed10364c921f2c88b1852089c4c892b10dae473440d8aaf0c0a2a9c1f48ab086a7106c550417186a60f940b8819904920f041f5c88b1852089c1f58f6d256210943cf942715da2c843ea8b1687d7109497a888b1852183c3cf87e1266a2d7c4b1845f12961fe437a94a7284e39721a9c171033209241a983f10842222c61483c108264caa1a9c171033209244458c29005232649a88413199905c60cc8249083605c41f583e506a50fa637d897286a7222c614879f15ba2944212929915f905c60cc8249111630a420d83c115960d4c1f88a51084205c49688afc86a7106c0cc888b18520fa40148c9926a22b7495e8af115e61eec802435186a20d4a124c42304920f9444481990652106c447842507ca0fac1e087e1088e2ba45988a5d152a187c7f18bd917de07cca138b2f0d8a25fc4c08c291626231c66791a1222e2c7459282850c22133448d84491a0d111e1f2860b088e170c2b38a8712a22bb22b3c60b07824f2454c8fe317b248047fd86c5284e26145468c291bee46846678a91274e2a3a223c7e107d60f045308a4725b649642be85bb234243a44958a59199e4a7a19ac64b088e2b5c19a8ae8888f192c223860b12a226c2124ca7707e210d453b88890492489456b8b3114ba2a542b3857d12c14896305841315b625445424249849229de444819908360f0401492f714ee2fee99e85bb08262b6ca088ace94ef0fa4444933f1112106c99e92f7033200a43dd819904420ca41e0860b08262b3c362879b23922b6429e881924fa2b42444c41b15f222241f583e514a22b742128afd17f61bb2444c41b15f2106c4448a5115960fc42108a7715f9222620d8acb0c1606641e083e900522b7457887bb0f4251bc444853d15f630c457941998332106c550922526322a7a912c19925fe106c55092e107824d4c40e84252106087c9929224a6a74b8452483c12106109c558919d17b24c944c0926f299e30a2841ca490b86420c54052e187d64b8297fd2ff0332106c54f8aa126330f9497052ff83322ab497f819908360e6c447842725f62ac297fc19908364bfa19ac33516614bfe97b83eb14914bde55092e188262a7296fc6af0ac94b6e3f18a5d14be16ec96d5259a63229528cfc5bb0d82467c92c52d393ee25644fe52a1952a2ba49328b30a4b72bf457c8add25262a22912d327185121ce44f887299f7009400b823d048213cc072870905ad111e54c8a85066a2a1a124c42107e106660cc841b078209241f583e519f620742128423088e4c9c6148c67240f48945438a9913fa291c8ce92f7240d4896912895924ca293a912ca1515da29840d092a099f709241f283eb03320f042248425088e33ec99394271851420e0f9925b25be1e643cf816904d230a267dca1515da2ccc53087bb25fe108c54c48c3884630ea124c1990836230c2118cfb07d210dc12489b108264894526424994a2281c57e8acb1512159c0cd824899f720741e083f119f630a4212932b0826319ea138afc9187) (q (ReplayFast.packedGroup 6 0x2b1c097843b150504be1928ac7126608945008207158632241fe8ab5064a2b1c2dd812f18b248d45218ac5176a120c49592a7266e2af21fec325086e2b1a192c7b7040e2b0c2dd9138844b081c5618325157205c455a8225158e4a4c2118a82844b081c5618325157205c455a8a01044a2af42a285bb216a24bc4928819252a2b12192c207064908961038225064b10fc411800f111d089609782251576475c103812f2386207a112c207158628042a58ab902e22ad42dd92810c69081e0978a01040e2ae43268ac70fba0ff437687b7044a36ec192881d158a23048ec8abd12c243ac6c0922e864b081c50083fd044a36ec3268ac70f6e1bb420f860f0f3e2ae4460854108c22b148788b5f0d8a0f0419284528c9b04bc1e18ac5040e2ae440d8a0107fa1bb41128dbb1182107e9768abc844b401c55c4207840e08945629215083e2b1c37685b50f3e41cc326441f840e089421f87fb1041089640b88c3158d081e500812f040e1ce4067887b12ea2af455d8ac10a8211844169036840f10fc5008ac5242a081c2a3854d157a472c55d4207825e081c06782f11fdd081e3898b6f238104be5008abf040e089455c841f150603cc45c890d158e311c2e6893f198e472c5628abb242a04ba49fc90d158e280420f8a83157e2af4a25893388622ada486c2251572081c461c8c30dd922e61128ab9040e1bb445c8ac711874b1ca1348b9844a2ae41038411156e1bb43cf85b5102e10b45628ab5242a41ca20fc2251572104448d42258846081c55f8225084a36ec2428a83158e1bb42df8557121a107c55a4225940210fc103822507fa29aa103cabf14022b0c45c8207150522e69668abf14022b0c29c8207150622e4563936f12563604461919d123710bc55b48c394022b0c55f853926de24ac6c088b9158e230c9008ab691872afc5008ac3040e2a0c2158ab48c9b193455a48b994022afc5618207111f223c541464d885a52ca10bcac31402085c55c864d082210ac55b464d9586280410b94771256360455c8ab5225610445638433156d085e10b81710c9a292c55a8c651579193610b817114962ad449f864d15751bb656083fd0dda195410e8a00911f10cca5946ed95820ff43768e33111d1bb65418ac107fa1bb4447cab911162802376cac107fa28041118a4b1582104455b85f30afb478c90889810f324434649826887fb15f454186ed259a08646dd84950c26069499785c520c2371c0c383fc8ddb171430986ed111e22e45258abb1186246c56387a3086a2ad248dcab9157a045ca1e8ac50e262dbc18985472381230e4478ab90dda292c55d864d156a10442148ab69173223c3768dbb022e08a2447c6ed1b7615f410f8a828f47428489546ed9496171430994ac8afb1bb42be841f15711bb62be8ab90b8a1bb43d182251b7612542df8ab5158e4e9455988f527ad1e8e37685c50c262ad452590f9158d1bb62be8425157115f62be94b30be710c4563457da3c6261c46f908083ff0c2c0ff822a8acf12cc25c85ac8577090415d45319c0609f47d844498ea21d347c08fad04fa37fa210c74b0e9a411220ed44d1ffe415c3ae904c8837076464543a7953a2a8c2078aa0866b0cd47f38ff10e9a3fca19ac3350eae1d447fc433597723fa2115ccb70eaa1d6c82841ff8ea61d7482341bd837a046c0918e42837b39fc0948e0e83334fec06641959fc23a942b18ff4830b17240c2417188461084305802908322adc0b88a82830b0614a2e417192a22b1a014c41f0846159c212802908364a8457c40298846107c014841b066a05c40ff9477125624bc5da81bd074d00a620e87dd066a08ac20d8199084a159c014860b0b761edc8f181951302249444784490be615f4546444995c21124298906f15c915f68f18981124a0f3c8dd94270dca1e6445c8c28883b106c1158199084a159c014860b15da2c5c2dd841d0c5e24bc49292e288932b8457185bb25ea4d0220ec53d20f10cd619a8567155a2b5c224842507ae4b245984335883e108c1158567084a106c447841d0b7615f419a802917f515f65658add274a2bf22b3c199045605c411393d8889308ac2e185bf14ba00a4589441d879e10721f5cf9b050a3f4a0ccc42303310e9e1d38a508653041466e4199883e106c0cc84250456222c61483290892159c2be83e107d5159e2b38a60889308ac4458c29065200a49a8926f25ea183c3cf856721ba4982194ca9f264a0f445249351089106661948425033208ac0b8881f16622a5464687dd14ba256418f8af908322ba2194c4250332106c115862b103e323420f862b065115563f289ec865307fc305888f1e9e0ca21d3d235148d0ca652f8a9727922bea0ffca4f150e4f2456e419984560ca40b8819908a6089c11083a7084a2a1456b81ff15b50e9e0cc842504560ca40b88453044e08843d0855522ca10641d38b3115f2256452e43a7a2d60e9a2aaca9715323a5454a41998332206c115888b185215542da8ad915b60fa43608a9c8aab066440d822b111630a42da81710f5e1bb42aa92c906da22da376c22b111630a43d181710f5e00a49a8926f0daa1bb42244199903e10849fc8199267a08ac56c8a8515922b2c30587bb279229340148acf0f360f3c4474199a7f20662458cea906d60db41ae8e96911337841b08db48fff01fca5b45d38f6e) (ReplayFast.packedGroup 6 0xf24832814a81bb2c9c57292fb2519035e080823d042a33a406b91a522a606ac06e81938712064a07ac7d3093208aca74842301ea2c1c40085490a6e2bfc8948b02900308aca74842301ea2c1c8b68b0a81eb03d43ee89291002261c46f822b29d21f4c24c843515d2461455649298fa6126411380df01ea1f7408084dd1252152429b814d042a4a345f892d8925345b407ac22b0fa6126408081170402137406f8227125223b407a4929861e2ac244bc2270202045c1008fef1ca2052c0a692a900f2085444b918d1f3a022c7d5485988222bf207cc929109903d671e8fff1cfa000c057884d10b203e407a850f00c21d1c35a8f988457108c1154991962e1c7c58749718a9214dc58746358eca4d1431a433596621c7c592422b8fa620820ffc33503fe1d6411547d382020cb44b8821d111e0b743e990cb132210ec41147d382020cb406f888f08d61f4c38489d185fa086a4e7cadf1616294c9578aee938f1a3c3bf49c58d76114a4d8c3fd16151d0e1c78f6f23791c3e1c4837d23791c1615a80c689330b74097cb09166604bc8b58742825f2ccc38784990e09006600c812e935f4a2c09749ada61604ba0b7c16f025d26ae67d812e8ce719cc0974995986a04ba33cc679025d264659c812e931f4b040974973a3ea04ba4b8ca31025d253e6fa812e927f30b409747238e4604ba499ced3025d2476723812e8ccb199409747218e4204ba48dcc91025d245e66f812e921b328c09748ed985e04ba466cc31025d230e97c812e8fa71f4c097464d8c9a04ba45cd3b9025d223e755812e9117463c097483594de04ba416d31b025d16f62de812e903f313c097479b93e204ba381c703025d0b3e167812e84ab095409742c7858e04ba166c2cd025d0b46168812e85970b2c09740e181c204ba164c2c9025d0b06160812e858b0b1409742c3858604ba15bc2b7025d0ad615a812e81b3036409747018e0204ba196c32d025d0c8e191812e8e131c2409742df85be04ba16cc2d9025d1c2e385812e8e0f1c1c097425784ae04ba16ac2d5025d035606a812e81b7036c09742b9857204ba387c79b0e261c3c54b481b87be509a3cdcb330e861c4c3cd8aeb241e235c97e8aae90332f9c097479b88522e6a06fc0df025d0afe15f812e8e870b74597882114262ccc3a1879b0446297a3cdc7432022297a3a1c7b70e864bac976879b16120f7c58f87b916291fb61ef87b88f374c9c5954743843a1d0c5958b090afa2a5a3a1cb09283a2a5a39dc3dd24d51c4e16e8b088e1f10bc5cd41f783ee00b2382d475155d1bb687f8b7085771bbc229401980320aea15fc019057d19d600c92308ce7006448e410980320422069c01901a519be00c91748cd700644b84665803232a232ec0191681193600c9254835f00640d7462580323d3230dc019285517ce00c92b68ba7006438245bd803249320d8c0190361156e00c8c0a89f3006488844f380321cea0c4c0190311136e00c91468993006487a445d8032132222dc0192125116600c87ec88a7006433a402d803200b220fd1e3256a445a1fec60f28910cbe4f5807285670acc097432986d60dbc7be4325953e07bc54040c1803216942cf806d22220304016432186e60efa16dcba5174628da16bccf3122e313202fc03504fa017a112c2f7028d08868de810c84170b744de8415135506de41184da81c713cc097402b85ae04ba014c5ed2601009e00c8241253900860d085b104490066510865d0cca006436680210cd61c344e989c70df629044e24019993e0062010c0190c2e330416e80e30c4a11742ad845b004217143d99085144241fc47a81b7104208a4404820a8043008401389d1003233044ca85c301c6116c27c8719292624ac6c0920d0e8a2752013c0190c2e038c22c907c8043006422c845d0c2e141200cca2100321974335870d05b600a200cc2211996288400c8325283d00661108ccb0cba038c91989c50442332c51089c7003200ac01380210642274ca4189ae8053088466980e3003219ac015867308b6197430a8ccb210a1c3c014810d104223344ed907e864b197411080e3284248ca110ca2105ba197441389d10cde1eac00c802b0ce60c8411089d3131e153c8274321803200ac01380210f3e26ba16ec029025d0b6e071866f0ce6116c32e87410f65089e190812e84430ca4672421b85b604ba10bc2dd025d081e26890ed0a05080e3a187b282e33a2c3f98e88825f086c10b8ac5040e04bc5618dbb0dda1afc46085bf07d22af4563881b25d904be10b8ac5040e05c42dd8ab504422a0c0d0812f158e2a6c1e786c1229634ec2e989610bc614dc2a18549176a080c55f8abd11da2aea097c20702e22ad43dd8217158a04bc3058a9b079e1e6ca608abb106a2afa110c423040d086e10b8ac5040e04bc113822104362b0c5258171150616f483a8ab512d64a5210bc207042e2b0c8b58425158d085e097832f1116089c40e925f158236ec2298abd0f3e0f0493442079572085c5618207156e10bc541812f2862292c376941d0be5089630d9184842f081c55b8ab922d62b1c2198a8303de10b455a420788222ae2097c207158604bc1128ab502e208bc10b8ac10c0e10ec2158ac7238a2ada112c207158608945419293158e04bc212822e844b04bc1038ac3042e2b04303843b158e253c48d412f864a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8ae11594e892931c242e1818b12920f6c208842f140e26dc03f830d297a0c8c0038ddb1ba62bd44ca87f31c023774288838d070208846c4494988222522115c817045528665188a190afa2ada50cd163146127ee6238a30919b205c1158411119a25262178aa0919b10bc3ee8a07061a2fd43ffc43515b908ae115883488eb2074931418b919a1c240c58a18874f3a647b0818f02be450a0c5c8cd05ba20d41d3881707ea298c0c5845f08ea11ac0c787af1d322b544a48ada88eb233441a84750ffe441c4fb808514151ffe4668835249611d646688350152062c16e83f514c61c246f587ff0b8a195423a822913f62a7420a8aa293f72f8c31180e112e6082c0d789b31bd236d41918d328fff1ebc350c7f31bdd0e9e1fa89752396063c3d780a9074d062e16e83f5119a20d435080a9031625d40c787af074f3a645018a4d0ffe2a720c5c6a101c2062c191870905ba0fd4466802b0efe0be44ee82b3074d062e38486150a0617dc46688350c461de401589fb0316063c0ad85c5232226ca4fdc2dd07ea31a44fd82b329111a8638486150a0617dc16e83f514c6233441a86230b96472c4a687790d9600ac55e8c691bf61a8485d91bf05662efc1d394891412294c03f8888957b0b741fa818f0f5e3a641598bbe919b185431190fd0e1225cc46685070a0641f48ed8b99285217dc3bf8cd9157a172c4a64abd85ba0fd453180a913f65224217822921c20c0c8f249fb94c61ebc0548b7513f637ba50cc32305bd27ee50c89fa929b130c25f91bf0b4e25f2423c94d108d290e66187f319910fee2fc85f707f6290a0dece070fe6381208ec1bd1c6e39e408e8fd28033061c6d9876b003125c603280268a6f14dc4b88e09025239924b8c123170d212e4258f031cd6047c6d249498f6e2d7a2a8d0970aa2278a081c10304b225244b849db8c7a276c3214ab794920f7c49e4ab3a6562b52518ca3115312a0e2718cae8bbb066c2e185dd040925c64b88d8894d3061c0c29400946f0f7c98b932b0afa51fa51aca4d0446280a4d0cf031e0e138c780493da64a2aaa1ead427134222da193c73905f645e47278327127a0f54193873905f6148c26b85eb0a4a12449208e4f22f20f0c51a8a3707861ce417d91791c9e490429284910a4617ac26b832707aa28d45418223156e2acc52a8a6114d2296a55bcab314ad2a0e39c82fb24820f0c8bc8e4f0a4a124429185eb09ae0c9c1ea8a3500f2120c5418b1b15372a6c1ee8aa695072a0c20882b315e12a0e5418a15165a15042df8461232a4412541c411056629a457b4a358482465c8568189146a2acc90f43d5864e1ce417d8653103a393c29185eb0a4a12442ca924122f20f0c5808b0b15fe29a41ea8b0494d344149518910927b3e0c10c80a887ab465c5dd432787861ce417d92410a4a148c7278653103a0f5410e8223064e052c8bc849109ae24f453483dd146a2a0c52a8bcf14c12a0e8b18b17186e2ada49ec223043a24f45418a35946a291a541c2411566295c52a8a6123c610544bf8a4d121644145418a5a956710445598ab785662bf2559c41107be15f4a1382b315ed2a0e0c48f4094d32c2c5458a5312b20acc577493d94d22d8459b8959156d0f5639c82fb0ca62074727852309ae14942ca924122f22a0c55e8ab310720f544ff843505c62a7451c8229127a033255ec3dd15652a0e39c82fb0ca62074920917915062aca55bc2b316a52ace5048b0115fe2ae45514a838e720bec920917907862acc9928ab715062a6c55cc08318ed2ace39c82fb0a46135c2f585250b2a49045598ab8957710445444ab985f645e41e18ab7064628e255bca0b13fe2f3c50a4ab58fba34ea559d4b5056628b254dd42716412a0ea138b169473040c00389711472362253cc0071253362c0918dd28207040c49442d38da20b4c1a68f6094ef1e9c4824a37946e2a4a537cd991b3a09e46cb4a6b85ba08a24d8c9b11609271e34a89c68ca7149453c8522801b437c83383370672003432982b094bf13e420649499472252412c4a4b97862f143014a439abe35743014a39929235e215dc6a9057528de3cf85b5146e2a1ca1d841112c22a246c0912b08622a6251bc41108522a22518c3df146e28c4a138a92946f45ac54a4a31882228c45444a35887e2a641ef8411151206d41169427152628c62e286130f4610a45434325864a2ab2510c35b14c5280634589b293e301948f749ed8f2a1fba053c495014d27ae7f2849f1fdd27561468dd88ad715ac3d749d3893e19ec88c49919636283c2a2852f177925c6091811d1af9040e0908102925339ec0958e0c912f4ebc82f48018d5a1992316c8eb0c5a0a5c7aa47d38dda2212366c55f005918b614e88ea8a6f3c0c712811b1cd50b6e316853705b518b63168a370a8e2cba316c5450a8628e229bc62d0a6e46e488e8baa8a6f14dc5d78a388c5b2cbc5d491b90a6f14dc5d6853b146d14de2a785371469108e1d88308866b059c01640f981f2000a0bad2eb0d99040e4a48e7b023238e207ac175160d03762088af481af1f4c24c822b29d203d438c8103066a182c080842321ee137406b897113223a1c2dc862d01be089c4978fef23520c3c44b8aa881af1f4c24c822b29d203d438c8103066a182c080842321ee137424a843501ae037429b871f15da298406f8227033e) (ReplayFast.packedGroup 6 0x65c0df81a9019a471c4ce825f0c9a0c8c3bf41eb8c9a0c8c15f41bf802604840b78155120a19542e686131a9a061c3cc821900ea00643fd843f0879065e0c38a770c2617345eb919728020e4406692ce830b04840aa816f0caa08643fd80130b9a184c6a68187120a1e6403a8019087e20f203ac025047a0904923899f296a0b541e0830b28c1006603a86110fba04840b781550caa24143cc86130ab21734009862300324c7498691e312fe252c3fc81850dea073410b8723064e1bc420441858c26173498e88dd0c2224143cc8d4d0ab2004c3118185078228040df87710ed224ca00cc12102de055431180130ff617343098a77049e065c00c8655030e1dac2ac8dc709f200b4103848b0d92131c41c81cb03d5081e22e84d908a507ae090815502de01d430887dd030e31a4482879914ee1fec0098cf5133a1ed43e591e1037f25fc4c3894b11be1fe422186f506161dfa00cc5cd030e184c3b585590026188c0d483e7067e061453484f9238e006422c4197830e004400d8dc7226a025c9fe80cd262905ce2f68b6a82ab0554217812102de1d2403a8131145905560b7812100ea10fc3a491e3130e237c0988a932862312a098c7dd23c625fc4c188611302249448587b706b617340da861f0aae16d445b879f284e0ff41f484df220a519c0b483c107ba110437e815508c6138c275817310d6248c36386a30b1e065c90b81e7044601e409889fe82df10540b791e3130e237c526416f8242033e2e681b5082a28d4501800f1a9a2a140678ad4824305bc09087fb087e06fc531841515922acc30985c50f4506fe0b781210ff610d451b8a3082df487c090c16f0242081ca6f8a47065a104452889930fba10a41598a4f14ca1b940f591591a920ccc0f6826501de06fa103c12113ee478c4c388df28ea2922090c16f040e537c090842b23c6261c20888df090e281a103c16f0ff6081a090c16f0b8a184c3fd8121085e081e2be8a30837f103418487eb131d04863fd8120833f28142158a0682df067c3fd8411085205ba0cfc43f040e296c57387b714ca478c3ee85c3033e107c4c08d3b124a4434463941507461e64199871d02d231bc0df420794ca509a03ac01300ea06be0d78b1a83eb2bcc2148ae2835f1fec54d40cf834a0f5203ac655002601d452b8223141a478c4c388df28ea2a9a03ac0130b8a184c2be87a308222a3c571842b15e5013639c8652802707d40d78075002606d402684250fba282423a80cf0f3e0f349058419140907d603a81af03ea004c0cd87b70c2a244c8e7872115dd07d630a891300ea07d458294df151507d630a891300ea07d49b38a8a83eb158441a41af80ea1094078c2dd161501d6212804d00ea004c0da822b142901d621288cd084a004c0da822a80270b7403a801301e210443908a5081e303c4009c2dd00ea0134212862326a228548f184151302280c4928e850f6e004c507942707ba27fa009c98b0026282c2df87cf0d8a27fa078c04d13ed01d60268a5326a22822026c075297a013403a80cf20c2473408b842f015203c20c5c41102df2bdc57e881b14a10136191804c81e305bc48e80f1000d05be2088af115ea36dc528412188222b7452887a315f9037606e8b02809b01d40268917019e418421a811707e605bc42380a914f101362e5807520c2045c311870903160c8c4d5804d117237ec55d84d10f4e17ca026c42500ea033c830818b0e120c8c4ca8973022e26ac0d789170c2a188c02686c90d9607d4106842f086a0fcc4238ab708b6169c25884b5226a00a410381210be620ac3cc893d061a273a22dd061239610d455b83f30b96045c30a862308b616b427b83bb11e213041ca9339237d116e311820d086a2adc22d41f5a26628e2026c70906461dfc4e8870906461dfc399842500ea033c830818b132a25cc08b89ab035e172c48b86150c462af421a83f3156e2534236825f009a01cc2b389e7127901362d388f10f2626cc1ca81f500992af603a80cf20c210d44234abb8ab2354c235894c824339e46e981211fa52ade1f9884728c926ce25f84f708b524765ac8a52922f084403a48f59bde220e3f98dea903b110410f87bf87c2294a226c299043f1104551416f822e492a078cb030a6a2bfa067c21f24bd01d60788117064e475c16e870900ea033c015844d0c2a133c48b80e102de1564384907d0d3617343118cd50e7216a44d9891c819f045c30a89da80eb133c30a92430e72033c3bb907d0a12014403a444d903a1ce411490ea81e30b740788a8b157618ac08b82dd01e2109454c8a8b111e173447a8429150e44ac4c388df25fa1132078c0f101e6109455b87bf170a2ed444188d7130e4bf48958ab0956f03c4079842516161f7483b8d4915de10a456f47bf81e203cc21287bf15da4ab446b9475153d1efe07880f3084a10a43df4a4da8ea2a723dfc859255a41dc46b8487a8ea2a82078c0f105ba2b94581842901b903c62128b270c2a1d248f1898711be03c452c8f9f160651d455440f1a3c626144408981221a24943df87dd034218842e183d12416352468b91610bba2cd43ce80f1090d2866159802a93f71af4930488f93f64772212c425111e205c30a843b13b5252603b802c911f205c4ba8615287a20d644790cb10692336208872115f908ae50c822b129208ac46691cb0151)) (q (ReplayFast.packedGroup 6 0x33bc6268cf319d60104164805d081a13621e4c19f093a05ec1c5838506b6118c24a82dd0792017416084df19de31346798ceb19fa302401c84eb10a62a9c58088e707b6219c30c43c9893a05ec0cf838b070a0d6c2fd85f9054e10342438b6719de313467983c919d513661fc82d6890f17e42fd82a7081a0d6c24a831d181a303c5fe8c1307930fe402082d785ba0b5a18ec5fb0bf20a9c20682dd06b602cc1e48c571a8a348c68880390dba0fe41588aef1542229c1ed831c879317ec2fc82a7081a0b741ad803d04a2317c6988d1907f20b5e5778aa107b60f1c30c825d801a218a128c03d09d6368c429419f893a05ec1c5838506b6125411e85fb0bf2157c26c825100ba103412e893718aa0f240cf849d00ba0b741c5838508c60b5c1fc8d111a3230cc6898d0d09c6048c2208a3285af127418582dd0bf217ec1c2840d0716118c16b84411a4634a4a328d3109c628aa16bc23d0bf217dc2ae8b53144e0c445c885f3128a1bca0cfcc5505ba067c62d8c5318a20fe4281419f847a24dc16b808b1a22345468c8cb10cf61b743ac819e81170b742cd859d0b3e16441fc808b1872140c4e5408b87f20b7495f88a7117643cc45e84870a06022c65a44879a5a0e7465f42d7847a24dc63881b5090e350c68a8c3900820fe416b448785ba14642438d0c8a330b742cd859d0b3e16441fc85031a46272c02082d68a07110414d8b5285af4afc18e88a684bb17e42fd849d02f60e14128840d00ba13640248001071617dc2af859d0b3e303460783f908820b745a9850301a609741df4251893a00040bd869909be2ff412882c9183509466098041092a15742cd85910cfe12fc60a81f109c6307423288e516fd05ee2cd859109820b5c1288d4702f6137c02e8c551ada19fc6318041092a08f449b8c412162229c861846509c6355216bc2cd02f509460bd825118aa1fcc67e425182f6315412882d689bf118c07542d782f6118c11e85f70ab2157c16e8c55058e136449b83c9141e0b5c8fe84de89db1aec49a44df8bf217dc2ae85590b3617a42c884bf0be61bcc3b6863d132235621e4c0950b790b5e16b830d06222ec216bcb5d06262d920bdc59b0b2205ec26042bd983e000468142518fe609420bdc49d092a13b4602817b05ae137c0008c1e82f715645828a2d0ab217ec5828c050bf205ec0008441181e0df4164840c82f70fdc2ac8b0506b630246818c4d19e60af401c88e311ce419c433836902f633ac1be833f19de0f2457345038002303c14d8281182e4f8460144df85ae000426f44ed88c615642768b1b09ee08dc60d44f789ee13ac3f98d4689ef1fcc60f44ed893a094424a87f31a8e307c01e885309d600046d182d70582017226fcbfd0ac6304a26cc5910b361302254c869160912762cd85910982166c2c8946b097d121e14d821e88eb209c68480011841113667e8d31089a2fca231c5f70bd2140c62a850488b70e641a9815f1ec20fa222bd22314c1112e1d593de88870e5c5c483e8887f3e741844425830e536a201c29f13110e661cc8e9907d1100620184011479044624881110a4110662cf859b0abe2522204c5950b3201da1fec6c11eed0fa616e816f15990f360d8919b00590e8e90788d725f90d7e3789311005505be0b7841108622b2a0b7c16f15b22b6c1af8a85145e2a720b7cadb079a2b5c03180dd159e004c568854106be2a141d1924915a60c9c4ba8ad522fa05ba1e6d16b15b50e8e00c948086bf10bca4440dd803225d406e42d386a60b4a0ccc3e703310afe1ad86d0857714d42ec422ba8da0b52109c44b252d081e1af8d86840b04d4a5141f5808652ea0f8c2410575070e8b7820a837f491c10541af84861e3c229419f850a1a920cbc5330ff9062e299887682ab14bc2308155024a047c47d84ec82df421c81b80c928b2065a098c13102d7018c08b80190ff6223c026c113009904c606e8063002604c40b5816f161a12143db84111b1e07d20b7c16f10362c420c2c42915c105be24287b707be10446c787b915ce10a457b416b94b6295c52a84610b6605ac882413181ba004c5878b23163229643db87ec81bb018c08b8019087e4bac0c28131045205bc21780dc826310540c581850e9205bc591813115a5065e91c82168317004c0d7418580324bac0318013030a08643ee84110a1e0c8c0c581970a5e2bca0cbc50f064610a40c5852f15c64bcc547418b822e3fbc220902103b237f4983811f18fa4ddc743418580324bac0318117087e08a421787fb031505be00c8c0682d724542548915120224440e184610c1a513c08c8d40819f1044578406380321fec03180cf16e6084c090ca31148d033e03189fd0032033c4fb83df0822509c50786130b8a1e8c0cf40cf8b9a14740d282190c260f545074063819e018c00c897516e61feca4a90e8819f018c4fb80cf00c627dc2e68013141a00643a491e3130224940908613120a061c8a08799215a282c06685bf28762812090c131141d018e3db92e512c249c435e83df033621b4942812100f225ec185801912ea458c30f87830e3248344c089851102177497482050906115c031849d03e24bc44e1816b1621055628c811b0ba904860cd92e5172d01d6077804c8033004c31181210b9a05bc0aa85590c2629dc4828d4d030e1dac3cc865518d2086403a8019030a) (q (ReplayFast.packedGroup 6 0x1ce408985248477116c98283e8846f14447d742318b2e169c2608bec845317ac2f68893043f1324396820789b620520f9cbcd0f5d06e60418258833f45ac50a419d879e2b7a0c9c39307d105ee7c38f51051636f2097c289053e36c2069cf5522e63e42047c6ef0dc600aa046c2fd0055022e50380898822021e16e8a0880bb0194016405b83e61f8c8f39200808308dc6098c1b09c63052019c2dd09d62e84580400b8082002c044838b06fa00cc2ac9239047a17ec2fc85f70bd2016c38489af0cf25034163805d081a022c3f98d551a3a0fe4503812b02460dc449b8c4080b700cc005808907160df434d82dd0ab248e411e85fb0bf2157c02d8a17058e037c339805d081a5034043808b9a3235441fc8a070256048c5f989371879021e18a875b025e284c0958d1f27e20dc202dc08900160e2c1be80870ab200cc91c84dd057a1fcc0458c4d19fa302467580392166017405983f901a2016c1b4408b801602241c58087057a1fcc019837d0ab248e411e855d00022ff460d8c0d2166199402e83f906d220dc45482ab183a1aa435a8c17180605ec1428aae811343f401940878066015c00585590abe064a005c03300ae156491c823d0aba16742cf85e921fa0b74020808921661c24332805d010e12ec0458fbf070602340cf83bf108e0744a50882700163422046c5590abe1ad40c685e903a2027ca5088271ab2342469e844105b5022e01980870ab248e411e808900ae42cc50b85fb0abe022c034802d06024a3a045c59d0ab200cc91c823d0aba022433280870976166c35d8709142e010487e82dd08ea44c48e5408780660224859805d0ab248e411e855d0cca285c02090fd05ba166c2cf8591098e1ec4357808f010e423c89e881d195a302467f828721cd021e2ce859f07060efc0434089808200cc16e80570ab248e42fd85f90bee157c2f4820701be022c9a58089011a063411987a518862f2c6398c7b025606e414c89f8811b0224019855901164d2c10382c7247208f42af867301be0b7402b869b0b3e16440f4822f011a157c2cd859f021a01da044c0330ab2022c9a58207247208f42af867300820b7434d859b0b3e004c136844d28160dc43fa807714860a0c55783070111022e0198207058e01742ac9239047a157c33980df008243f41ad82dd09ba015c34d855d066224dc0348097033a063410f82330452472c0098811025e10d421780d306b2316c67c808b1a29087e2fd85f90bee17a43d28c6b184e31cc6428c7b050217d2103c3e3006501060208032833b166c2ce84ec82f700043ae8c1481a7034c3ac875d1aa1034e67b875719f901062ac92390bee17a442182cd0a1100ce24e8033071e0104069940b093a00cc1c4838f01a605ec37a8257047a17ec2ae85e9033a0a6c14083fb14861abc2298303056e24d20cec0d3093a0b740198383071e118c2fd85f90ab206745ad84f7058e0174206823116a60fe468e419d893a00cc1c4838f01a611040bdc7f31a71034e24e803307060e242ce859f02f60efc125849d00660e241c1817b073601041c7835b092a08f40ce80d31a7234c4686878907f2087c19c87b1106e34d445482aa833b340c6798ceb19fa1a0c1fc8c55001a3024471803d033a1192069c5f90bf612740198383054e10341c4817b071e118c2ce859f077e0b74029823d0ab2110411d8d1d1a3231540698d15053608c2069c2a70b3a167c1df85fb0bee157c3d88d1b06021b7c06380d3040d08ee22082dd0ab20fe42818b8d23d21e7c6768d631ada2e4c3d8889522a105ee020849d05ba00cc1c1838f071217ec2fc855904760174206817b18aa35b467e8d311a3211041fc90b68477010424e825705ba00cc1c1838900a60b2467e8d311a321104126823b198509362ae855f0f3505ee020849d00660e0c1c7838908c608f42ae82a7043605ec10f86af0c9a145210fc59b0b2212fa103cbdf18660a648ea417b85ba05ec0cf82070017002c10f419f8bf217ec153840d0ab233bc69c8d2d1a1a32d41fc82850f3e2d5a0bdc2a704360b743d8817b181e348c69c8d0d196a34d405984550d061e2436f94c9115a4e4a0bdc20702f6067c60142078bf217ec153840d19d6505c1fc8adc833f17e42fd82a7081a11040bd8cb1197232f41fc84e5171505ee140821e810f021c047cc0f19de32d45f18d3501660a0c203408785ba023c0438c0c811f17e42fd82a7081a0fe40478441282e2b72047cb5316f6505c1ce829917a5021e6758bdf1962346c0928441010d010624e825700660e0c1c7838908c6125411e85fb0bf216742cf82cd05820b3c02e840d0082023c1df817b1a62346460d8cc307f20e7411b8b7c82f71fcc6a38251183d010624e8033071e0b3c160805d059a0e2424a804102f6094460f8c0f0f9a305a0bdcd471a461f346a14041893a00cc1c4838f049900ce24e82dd02f60e2c2cf8041211e067c1c2835b0bf617e401984df16ce01742068cef189a33ac5ed8be107f229d453383c704ba081a019c49d02f60e2c2cf8041211e067c231803305820b246778cf319fa30245f084eb14ad00ce2f485fb093a05ec1c5859f0082423c0cf838506b612542fc85f700ba10341e482cf063a30346078bfd14960fe401982d6879333bc6758be107f22942020c19f093a05ec1c5838506b617ec2fc83c9180a) (ReplayFast.packedGroup 6 0x2a411f8b8f1282277c20889e081530b7432685a70b52315416587070e0244243bb80cf002602a406d85bd04460b6c19788451372206c377432f865e20ac50d83f0865f1ebc1c681af02cd0b6e16e80750d8a13b4475881d1bb102a6326859518aa1c1c3bb86f500260feca5a905d01520b6c15e8bd521760e6216dc3c105b6110c3cc832f0f620cd64a08074865f0b744d890e9003202046c68aec85b70b741e08013075226c497a801916421ee459640a985ba16a42ca877703ce02a43d786ef1b8a0fb2054c5950b4e0b6c19780748147004c051804501521ddc3b48335263e247c4d589e2866b04cc09f8e4e815322a4051c013087e1c0438380a312ea48cc19a80a90b9a404431e81d903a217ac1cc82bd0e6206ba19ac0a3180a4a6a051c8b700921da4383843f00260cd42a892330146489c24885248aa3004c30985c50aa22f5c68045518b8a184c3189096866b22dc024877701c61da400985510caa184c0ec81cb03a2465c134890724a63dbc2ff84d70669154645b80490eee038c3b48707087e004c91980a500ca154221fc8b921de1ddc3b482c923424e840828223087d22e687788b78eee22c619382d48fab0b743ea8a5291530b4494d4897973a01d2447c36909fe038a005c5590016432a04fc09f019d0fd616e83f48f1b1e343ca83948cbf130c067457d8cbe08f433887ab0af921e68e680ce90ef10ec3ec45dd85ba1772439c31100e921c6267886da4a6033a3ecc2dd00261f62435c9dd00e921a6186807480f70b7403d48678b8a184c423c1bb00e91df616e88468e3f480c5b186af0d1e114a1eac6c500e90f161e2872a8317062c03a4233861e01d20c2c25505bd05ae10d82d50d2a1c32067c77d019e05ac2188b1682d706140b5877d001e1c7a0c2c0cf0ef905ae3be886715e20f540c282010432087452a8a0b0fba08cc0b58b1508520c4c5fa8ae0830b219c5788a8d10d229543be8a23030921a654683d510ce2bc41118a0b0efa10a457083a300e9219e208877c90a728bc03a477d85ba2bfa38fc42f15190f568b58b1284672c3c3be8a8d16221c7c52a8233034a08642e683d5162d1c7e58881b507be08cc58b813113921c7c58a477d951a25d411982dd162e177600c8820846710442198af081bb0b74119407590d22ac42ee885310ce0b74436843115621f745518a9f225606844c1898512122204435877d0032037455288711a9201d4554486d885e2a02435c86705ba2a7c5578aa3079621a44108ab10fba509c8b88aab154a184c8a0486985ba2a8c20884311541219e214885290b3184ca50485385ba2a842088aa2907b011402482de87e70b741f9483785ba2c0c29d8b0884774cec11d41b785ba06da40dc1af08b11ff640d87fc86ab0eac1aa8276906b0b74377482785f200aa40dc37706ea3af23fecf8f06f23a8212ec2dd04ba15145d3432f8aba198c19789408407123c10147178026205c00c8b208b03068c0be81e686cb1c5c97e43258b022cc41b28325155a0c3c597458183de1604576842910b116063fa832506cb0b7410092aa864b0d9441c832486cb16041b283dd0bbb45ac556458185ba48fc196916b0d7a2ab414e86c5050a2c4c04f8783060637221b2cdbf156a1edc2c091cf08522be2192c2dd247e1edc10083251b7e2ba4372920f24ca0ccc4b08af90fae15fc15985b50f320d940b98b290aea2b5a192c3250d7a0a7436282850bba027c84683671b911fd68b581ef15da12642148afd10f22ac23f6c2dd104d13ae809901b09d639023f1cf7320620a4413f8fdf05d23e823e6c32304351f060d1802c8afb090c2be47bf87ba1efa3d8c3b107720af2224c903089235821b6c37506da3da23d6cd2f16091e96191802a8f4712ec36a477d80c62ac2145ce0520aa0a2c7d9476b8fca1f02396d39d0f1a1e2c6f143fb85ba0fec218808a8e5313244114723907206722fac7370be90fee1fd8a08833f067c50847218d1606ba37ecf5706c23f3a2cec23f13ba269227bc59d09ed087e1b4877d00561a3c10f418d831a4872377cbbf2912179a0c9cf6103251b1e0cd92188c5b0a3c6538f48825f04bc36344ed8c5a13b2368c32325dd1b1e4cb86c717d636d2363c29719551a966f58de509d635fa351c33b168d00c6059803121c63d9202ec045016e017233dc8a50a22535c394467997ba229233ad0c72161187e01d88968bf32d347b840d7845a035c11945f586461e022f9c65f0cda1c341b443d382622cb453083d3153106760ce8aa28bbb2a3457081ef1625176600e82768bab0d1401645918b220a3c4d445919fae0a4c7ad458fa45200b22bec397041515e678585678fe63c1a2a0d239239a432a28ec6170af114662718b1a8a0739042728b6d202913de2cd855d138904be4cb8295025d13b66f48d331b69137e0e990da844b0b8411244d989b21d5c3a88f8889b33de43a58f7a893b45ac57e4487a46e2a2a23ac323026d118e346911a85b3418c06182d888b7069479a444d85ba0fb21fdc06314290f8e191882682df10540b743c9871a10dc1f640c3818642aa1e3c87305490e4e342868720750dc6105802c86d308f4120802a8673183c8d9433196122c042968b02863b2a4429d8a96862b19d49c4802c85b7173406642d78cea278a15ec8b107220fa212ec7ad163909361f6823a8497)))) (q (q (ReplayFast.packedGroup 6 0x136413f8fa50e963e9a478c4eb1eed23366ce8849024e387a351c05709f21a8a252cdcf093e12946e644a19f863f042508dd08987130c06788f1120223346eb4901893e12946ea48f18986033c7f38dd909423f82475d0d32195128e82284a3206d151621f8545092d21ee261887a868b0d041a28adc91cb427c8c648cba396033a111c223010d21064658841222e0a0c687466d856e01ea334c3e100e919863b98fbd1c92405c81690210cb300f4272911e8b9f173c0674499864650e21a3c2570e0e00aa16dc45308ba0d1a047cf0d1e661d7479d407b811e01ec184866109324f7c047802b0cda19a433086650c9a0b6c389851508390b6e01586610cda19a432687ed0cda19a401586610cca193428a807b11ca053c111849907e613b203dc02b05aa23c416d86610cda0b544728101020a04d401586690c9a1c4c332807b11d6240203dc66d0cd200ac33086650c9a19643f687130caa1eac03d8a8f15262a443cf852d1e6124064018f3291d74bac9f148e585aa239463e802b0cc2126404788eb11e24fba47dc5470a762c62475c2d511ca31f401587010cc2126403a827722422502472c7030055126621b808f05aa00ac47588f10846126214ac8e51fce0a547ab4499805601d404786690cda1984326849922420ea43608f8727620a347fb48f18e064c7a475c6690cc219b421b802b0c9a12641d4807522421b04473ce03143a3e1a472cfb51cf23f547ec86791fa5238e15b802a89db01d4201c4ed080623ac4ea8db88c5b3cb4797874f1e05034e31680d291bb16ec2da8b2886431f2419048cd9fbe128c7f348c78882409a262c4c5019d200e4018b1d0a5a2c9245cd0c126fd22de1c590a6916302d40a948a99f7e224616f8691108920c60a68537010d1e1e17d82d4828f051c3c34225844a0bdc3c3cf23010d11561f9933a86f710d411643378b3206c475642af8eda45da133c4db078508e61f9844d06ce074c5bb92c483ef05f41f3889106824fea0b6c1ab03ed014e1bb837a806f19542a04015844e0b041668e3505de384c05a82cf1ca61e1c87e8e4b0cfe115436e8239010e0ba4718833700c20abc45390f3218622c46c188a9006e005402988311c3205b41bc836308ce395c71f808304ce4d3a458c2cd05d238c419b878723a2395c1b783791c8a1bbc70c4787859a1e1c1748e308f0f0d6c19bc2cd0f0e0b0471a82cf1ca60cdc4584787859a0b3c72982c11c6a22c445388bb116e1fcc72b8fbf275a386471f81570f0e4d6a45bc2c1059a38d41678e531162229c87983f707f238fc1a8839b05de0bc47098e5500c21a9c13748a9859a0b3c729939f115122c636e82af05de384a454c7f31cad0cde45388bb06b61fcc72b838507160e3c71f8e451c32055c1fc839d066d21ee25180ce908b0b7c9f382d489132fa406743fb859e141a044c489019d021e0448086833f0f7403a408b8d8201d2044c08b108a10c450a89fd01120fec42987128113067c0438089045e003c4fe4089811210cc5034845885e022a2e5c5cb019d20968a080ce90470bfc17982d490431c241d447a5830e0332389c713173610c424c432d8e260cb40434503876a0fca275d01904f63e8a193c50309d50106005804080230c9c008406f80a20b7a008c06f00221e92394c21929410b7616e87288f7f0b743df40d785ba035a391c2dd0e45207616e89b087c70b741f1448785ba121a22dc2dd08b5067616e819c8bcf0b742f343c985ba0f22198c2dd0661093616e824c8f630b74510479785ba207207ac2dd01e91e5616e92728e630b7487b458785ba161a38fc2dd16890d5e16e83568e3b0b746b446ef85ba51520acc2dd02b108be16e822e8c630b744de422d85ba08b21f7c2dd07dd16f616e8b028aa30b74577449785ba2c1a248c2dd15bd10fe16e8b00887b0b7452943f185ba26fa1f6c2dd13750f0e16e882287530b74410434f85ba2092197c2dd1515039616e843c8153006438b83dd28ae2cb2037c32300de0044a20406f8022004c1918739064e086c03790970912172c8d08b3a80df0c9c39c8323047a01bc38f830880df004c0088323064e086c39c823d009e0b5c011810501c901362b28074802301342f5873100221dcc3b3887b24f5013616e80110ee618f42ca804d092e276a008c01100dd028e11f823d066901be191929a8023028c3bb80a90ed210fc2ff832f0d2a0044037848f06021492037c2dd091e038c35d87c900ea279c1a583ed04aa0b5a008c32f01461ddc0548695059210fc26b85ff0bfa038c3b4864d00de2fa4067801307862f2403a86c513ce0d2c16b801104aa0ea41f8434b85ba503c00a826127d60df40d691fb0e3901be1a5825500de007413b93bf24250d2e16e86ef08b20d2c1a78bb300df00b403789e2887f0b743bb80a901c61da405187310a3e148c2d487070c9a1244300879508ba1bbc458825500ea10fc1c4816705ad124639887770152038c3b485230c9a147c24885a701462fa406783c300260cbc16483a9179201d436283f1087e0df41c58796887f0c044f343f185ba01d41f486ef0f5e2dd41eb8dc507da40921d4c019082a10441f48afd04aa0d1e1a38a5e865f1ddc45880a981461ddc62a80a905b701d4180894081530b7462a80a317d21da43bb83c30a4a148c7278491091e17ac2fe85ff09ae) (q (ReplayFast.packedGroup 6 0x184c53983df036a3d649048add106a26e43e3846b2456029a290caf300be171437d83cf044e184c04c8521044e06d403a83e127da165e21b83f28a431d2404c81b527b610dc56e83f307a201d484486c1093b3f543aa901889371714309855908d635c46348df9036712b43d3822701be23b40a58453086e06cc29044458dea25220c5c09910ce017a048c65500bf0f3c02f821d01221c4c0098011102e2bcc57a8f330c8a14a42e5409180be026457b879f012210e41e88adc8123026457b83cf00be0874307887715e6230437d85cb08722b74836855712c6175c670405f81322bdc54486210f3e15441ef805f15ba36342ab849b0b95017e41a8a8901322bdc3cf860f0aa2066c1ef88a302d2024424e8713079e188c11380750d82514418791b312d6340c8008ff508be091c0c584c7088a01e426085a90916457c4ec8f5d22ce3a9c02f8f96893b0244544809915ee1e7c2a883df0c42004c008881715e62bd482785290b961272048c09915ee2a242a883df001e18840488637093b155c1a2409181322bdc544855103360f3c04888170939155e3cf85570f7641b46c68b5f12c201e424d845f1336120c260449d8e260f7c3cf860f00ea461c3609451061e46cc4b5845f048e089c64e84c2831718ec395409195ee2a243cf818b00260044191863d15e62bd42e584850a5202448d1942e8317026457b879f0c1e1c4c31e85970b961afc4608af30aa20f7c0c591b3102a117c3f2939d0051062e389809903360f7c3a28af50132062c2e543cf813206d42a8843b1512054400742bb924a443447c409994a20f3c57c85e10e26004457a849d15fa205c4db8099086e1cdc191843b15ba1dac54482bb0bea1e0c364864c8bc3154452888f715ba022c2f08af30df61f4404c83130eca257446f92a48bc3294404c85e111ee2b7485185508bc329441e78af90c2a1ca4544849d15fa026444e8af511ee2b742f088d729da154247bc49d11ed227604487450f651f4652883cf15f202642a3852f0e26004457a47a580261c4a3b1c0830a9a001a24ec55114a2026403a87b728ea338c46b43cf893a18ac1e7472b801e1542303c97d0b5a0294259453d8ee651ac16f44ad81f603f40c444618b921e9204cc46115fa02648b58af888c302641e7c43715ba07bc2a84345886e2b720edc0df010d026603a82230132076a190c81715fa17742a841db8caa17342f38acb0fa22b743dd83cf0aa2003c57b8a89178e4aca0d6c223172905163848712813320d42a88093013226dc0a28223035a0694080816c835b2a240a28223001d051603a809f0126026403c89b715f207bc56e83e708c200b41a2817d072209140a2915d03ee2bdc132906b07ba1b14497889d054505164db809901261184016817d03de2b741f3834507220e5434c81ad0bfe157c0d48af902b20d6c03a809f036a051409c813f03b60c84256830f0e2647b40f589c10f16469a256c075095a1c4c2dc853d15e61c248d745b99c723a8c7e78039134512b63a485490d864d0c7f3446195f201d404f8099095a051409c813f03a211842dc87130a921b0c2638fe68b73118457c82b51692086c1a3870908fa2bcca6d853d27a62bda230c1ef15ba0f9c57c8075061e1c4c15a8b4904360d1c384847d15e6536c29e8af708c2110480944ad81f612b418580d5029912b604f807515f207bc56e80fb22ba2bdc835892f2352181c2dc807912e60c8c38985490d861d8c256872b0e32120c2928af492e70f9c03a83dd1dfd247e24685ac83df2be424e8af903de247a4a6c5cf013e078a407c80f01c9252606f8506927b0c8c3894933891612fa491c0890a49247e21d8a88923b052c043810104591ace082814a8c1b171c23585728a43122c480411781121482052c1170149028608b80a0822b045c08a426b822e09aa117c117045d037608b80dc82a3045c535408782a2021a0a4c149010d05360a68086829f053c043409b8136021a04ac095010d027e04f808681bf037c0434227844e021a0a1c143010d04d609a8086827b04f40434145828a021a0a0c141010d0416082808682030404043421d843a021a099c133010d03f607e808681ff03fc04340d581aa021a06dc0db010d04fe09f80868127024c0434215842a021a04cc099010d03ee07d8086827304e4043413b8276021a02dc62100b516862d086b2874f0d6c1d345dd8bba0f0a0aac60d02a9167611e859c89bf0dfc26f43938cfa0e4a2f3c4150bcd1b5619182d48ad70e342b544958d1e503a052c495014911fe24a847e88f7125423d44c7892a1b52067c4c7019d12fe25f80ce89831304067447388e6033a235c46b019d11be23780ce896f12dc067409b8136033a259c4b3019d12c625880ce8d931b24067447188e2033a236c46d019d1b2e36580ce896b12d406744bd897a033a25dc4bb019d12e625c80ce812b02540674097812e033a04ec09d019d171e2e380ce891b1234067448b8916033a298c20b08a505d60088174839307241fa44a3914e42bc0fa435d9ed20d747b14297894637f20bdc17b0a620a5c9274917844e08ba48ac7490fd9166e2cd9424922719343bf464f8c9e1242416c82d010d24463ad874d1fb1241e17b81029207279c03a41038206052e0a580869203189c3e285ac86db0db4480836b1d3524061b68eae89b3) (ReplayFast.packedGroup 6 0xd56140827b1d850d4616382fb10610d361478eea868b05f40d181e4867b25f4053400198e600045ff429f9e7e0a463f98f44851f075c14f93e10762075c12d829f27c20a4417a830107720a3c778844110620c0c77c83011cc64f8421b842900be10d462a8ef71de614443fb85bd01e20cbc4a88e4f01e90a46148829f860208da14ec42900bd0a460eb93e10852017c17a83b92605096e0eb86af047e096c63a8c731d860a4477f82931b3a4f8403482f500560b5403d8689008a114c32e81a9053a035405284bd06890a760168429069a4c0c02f41a9808a06a40d880a101a90a460eb86af07620c049ef823684b7075c180823727c20ec40eb86af05ea00ac344823f060208dc03d845327c2096c14787210686243c1f4425b9de20a3476042379096053a0ebc0ad0236075ca4c823705ea00aa11bc0ad0236075ca4c8e6905ea0b5411b82911d823b2c3ae87130e124c7c72f867906063b4211bc11b1cd202b40eb9499053e3bd479583b106064f7c79b83010d3a1b7c3aa8e6d046e22920ebc28504f23b320afc15f03aa0dfc4c6411b853e046c0eb825b05920ec429b425b83ae096c18183c884b7075c17a821a83af0a7c056811b03ae0a747ca835506a1075e14e8f9506a2012462a869527d2503c1ad8e930592075c1428e271dea3c4c05983f904b5075e76d8e1b1dae1e240ab80b307f20cf445f9067219e233c9f9830d082d046e056829f06fa075c14e8f9500920d449f4811a86a33ba41428f3882370a7c1be80ad0236086c1aa83ab05660d421aad49d050a1fcc772411b853e0df4056804f04c2195c08d8355053b0d8c14e930e86ab196c32b835486c73b8c1418da6823702b414f811b08963a4c1bc83e88237075486d40ad853e3c140568ca51db209fc7618f9500923c2c08d837d27d2159a08dc29f1e0a02b46528ed904fe3b0c7ca8f0b02360b2414f80ad194a3c1476c827f1d863e542bc411b9dfa3bb4981856718aa1a5470f940f0166096c74740ad853e02b408d81d787560df4226411b853e075c1d8811a83af075c7478efd06c602b414f82b306020f3478383e906b31fcc1c58f0a815b075c782829f1cd20ec47478ec306ea00fc0348c7318ea4f7c4f486631e120f3c056835902c60dcc0ef83f2815b3b0c1fb82b31dda462c0568c22879f3a3c7618375007e3bf40ab811b07ee0bd41808eed1162399208dc2f50235075e14f81d71cd207541f983b1053d075e1d8940f0cae0e2487e836727be0fbc8f981d709890a7e9a48447090a3c1477f829f1b3a01242538069079e31549f48e1f06b60b2477680b30a4227a478486df055a22ac86793f31d1e0e0c29bc11b06020f32290ceed016601241cd852110b63efc77e93031d1e003442693f28a4323cc77f4485a692121462a8447094e0c040a64447888e49b478f82851db9111e78284471dfd129e9a484a7090a31541808536894f0bd47768f0506020c0c7328f090cf23c0a24dc41100bd0f3e2428f051dfe0a241e78ed8890b121414d8285079e3b72242cf1f05023b8c1e7c30303fd0f3611f8c55028e01a4024822b14be13e42fe80c7005a093c050814c879331540ffc1ff07b10a3e147805f08524f84180884b08520c049f0814e851f0c041fb811b04e60fe41e4411b86020f3c02f811b07f2398a08dc3cf00be4c0c08d9403023e0a6414e828f07f23bd476083cd1de1046e02f93e1229e0a449f0830300be046c1fc8ec11df231543a983d98efe1c4a08dc3d9023638721ecc3f900bd0f3e02f93031dde0c0473383cf1b3e01a49f089e91e263c5c33c8f10879f047c14c829d051e3c3c7898ec5079b1abc347940f076e0f321e4ce671dfa0f241db83b127be367c08f8075053a0a3c7898ec50d1e503c1e6c3f30da625321e4c2f506063c5c78780751dfa11047778e67051a3b141e48e210237046c0a643c998aa3c4478a81230eaa19d215dc089098107be38486e083170c4c15d86c112a902663e386270799017e0c58a8900be154457c8099036a1f9a0c5c05f0aa207bc3ff4117899e045a098c7ed1e65017e1e4805f15fa1edc098818b01320f3c21a8a89011646da1e7c66901310f2656e8131031602640458d64868b12d42d6418b8aa2062c098874900be2bf404c807522c6021454485cb043a0c861d486448467172c31f418b831602620d9c3a912e9062e03f8074826304c41908712826325d4389805f15fa02640da81310aa102462e18925221a49fc4da918280bf017c0488713102e25d2048c05f0b8a184c04c80910316211c235418b812226dc02f818b0b8a184c6fc88351ae21e9c3a040918316017c4ba880d101226dc3a28af50e7a1c640488749079e0264579883f0df614b411381b30e1a1d0441a87a716aa15541348add06fe0f4480d41b38b8a184c2a984710cbe31a46fc813f1151062e11983cf031606cc57983450a5a2bd40828922868b02640da843715ba0fcc1e8901c8367062c048805f0c2608cc1e7821d0b8a15644db846b18d237e422283c9068a40a441a8a7b03650d1604c83cf043a017c4db83d909362b2a119c099079e024410e8a890336017c4db855107be148411380df04661acc0a58af5090a1d547ac8344890b03bc2e286130bae11ac24284a72409175e63484ad106908ce119809101320f3c10e8a890272490457a805f0b8a))) (q (ReplayFast.packedGroup 6 0x1c4c0188ecb00663c9c34380430d823cac263846700721e7c798403980623b2c0198f27008604dc44687110d0e00d426384670ac2221486f828d1de631fc64083ad1d3e00e4788835b229104de09b80311d9600cc79381f506b60dd41b58e910dde3c7209bc075000200d40188ecb00663c9c0218da5053209f477086af1a7e04dc7968f3104ba014a11ac7d9069d00d60188ecb00663c9c343828d1de61d2419180011e0600ac11a8885124200d47958f330ed23cbc36f869f1166075e39281318ff6177201ac031051a0c8c01587731e6500ce018828d006600d40a481d70261052601584ff05a904c601880331d9604c445390af02920b44796903d0fe63a44798856f230d052609888ab219e00d426e80311d960a3477991231c4904c601a828d1de604c427f8e2501660ab436f82f11e5d04c60a48f2c806b00cc14680311d9626741288da5006a04c40158f2d0d02094c12ec88521be05261468ef327ba02d41aa4131806626746d2828d00623b2c77980e705a238940a48e6b05d63b8441982f31e5d00ce0738031051a0c8c01982171c4a04c412e844f1b4a05241aac2ef1cd504c60198031051a085c79583230e261afc27d8233026100ce79583230e261afc799803309fa08cc3f6403386460b44796803300a2440c12ec655026109460188ecb06ee0dd479891151d2100ce34b825c8063039c1468ef3059a0b3c7128f2d006200cc79583550e921e8c79384c704a10d560198f2b01ce1c4c0ebc7791e6500ce0738075059e3cb41668e25051a3bcc0198f2704a21b0c59e403381ce01d41678f2d06aa3c741448ee105da075c797403181ce0b347128da5029239ac0188f1d01ce0bac770828700e900c66d280e7059e3cb41668e25051a3bcc1aa8f270a0e094403a808300660fdc018435581ce0a3477982cf1e5a1b741668e2500ae1a6c87e940f06fa3a444b38f1085333cac6d2887b1e4d0a3e389832301cd0a3617180e684bb1fcc798414981de04640a441d78e9624f2099c7850e25039e000807480733bcc1fc8f1080030a3c000807904ba00e409982831dc204ac04380db18aa4fac0738ee48267075c000825d007201e41aa8c5517320d6478340e78fe63ba201cc001051e00e414182991db900e6000828f1db20a1c77f400181ce000401581250e26075c01c82af0c5a221c784875b1e7900e607380010056049438981d722ee269a000c12503ae131c00081250e2604cc18880d50072011414781d7012a506c36687130622027c3448a7d0d9e0d7c0d4815907e904ce0008c55051a00e402281d70d12049463a8c731dfe3c0c09984bd0d9e1aac96a81a912fa073c05041a9813e025425e866725aa06a41f941338002075c3448039024a1c4c073828f0a9a4d0c0998cd68003075c01c81250002131c0738eed1c3e02cc0eb84bb1e023c0c2728373272629f47844373807a039c77680b3219100060eb81250e260c440008a7d051e0494389835f86be0a0477387551dc10d7e4af8f208003075c01c80e705aa51ac0928495000251ac0ac84c7097a12d404f835190520fca01cc1250e26039c14781d71b360d446ce8d9906220a046d084951b220d7c62a81471af602cc01c80cb109a437c9c983071b550d7e6ce828f024a1c4c0eb83510d1e36a43a790fb1b55049614781d7024a0d446ce8d9906be0a0462a8b991b4236a41c587f31b590496073828f03ae04943b9876d04360794880830883ef0da416e85d104cd07960eb80e70ee62434015883d04360da43b6828f02b20c249f8813300ba24dc05281a302fa093c0fb84bd096a07942d6870f101d0d36216805e824b0a3c4f981d7024a31543b38709133a039c77d8e291e663d0c32c8f28824b3cfc1a68f950521039e14780e706a20b1c092835f9af6367404381291b490496073828f06a20b1c1af8ed91c360494043435f8506039c1478351058e0d56466808686a329bc12ec25d04fa0a0c761425d851e525c76c40e7851e075c1a8828d04ba165425e80e71dba077c263826b13e60a3c0eb87730eda3b8416f8ee51dce440406f8e610a4a26742888edf09c62c62073c1d704ba12f42ca8351079a077c263826b01ce09e41b987730eda0b7c76780bb2202037c1f7852506bd039e0eb84c7051e039c4f9425d86a2075c1aa83c9079a09747618f03079e039c26384bb1e02010c34381f5111a1c4423289a109ca0b2c70f40e783ae3b0c1e787490ee61db416f8f071e121b6c07384dd133a2682073c1d70552039c0218e8f1e0207544ce84bb04d6037a1e7c35b06ea0fd40ea8e8e84bb075c1e4835106aa09e476583cf0e261dcc3b682df1d9e3b4436d8441088e2674764867f09c62de44a189211476143c2888e5f02660c3412e444781be048c17d8e5e87df3b44765899d263e3b2472f852309c60fba220c76d1da21dcc7678ecb102e19543ec801126963b2498f84e31cbe0fbe2888b18879f1d543ad8ed114fa3b3a1e6c28d23023b1a1e4c35106e70a3c4f9436381764e3a1aac351051e27cc1478ee103ae0a3c76c83550ee629f438987551dcd0d560eb8351051a0a3c76e8ebf18da31ac76c824105be20f477280bb0eb61c4c3b68ee70db60d541fa83f306b606c496a8c0115063b7a1aacc6d18d607540e78e8d25aa0dd401f8c010552138c76f428d851e0d5476c828d1d7d) (q (ReplayFast.packedGroup 6 0x160178db50d2200140d780f702521ddc6f841299b6a37a433e802f05a235fc153870d09ba448c892884d025e437c35a82eb094900163718ded0e021c4c01782d11afe02cc00293931156433c89185471bcd03de01787751b6a0b446bf80b30d221acc3868ded09ba4334891402f9bce03dc33f8ded1ba61d5438986cd025200ac002892905ee00bc094c0f70cfe37b46f586db1ba61d543898781000a04a46bf8929009e0b1c6e583011b821a9c09886ed113222bc46a81d7062d04c607b868f1ba619fc6f68005061a09841ad87f31bde216c6f082ab07f24eea07bcdd3000a379c09489291afe01d420189e718aa0c140ff40cb9bce37a46f2849f0cbd0026250865e800b00146e580f7019637ac16484ed01ee374c00487130cfe37b43aa8de6819703dc6e9800901961c4a07bcde7000a372c1628deb00121c4c3a687571bda0b9c6f440cb8e9e1d646f6867f1bd1002619182a312061d2407b80051b9600241648deb019635fc00188571076191c86788b5109a24846f883231ba619fc6f686db0e4a04c418d42a3819600146e580090646241a07bc0051b9600241648deb019635fc029c4e71bcd002619180cb1afe0b7c384800900a60af40c980f7222a22346f290cf000613946f340098646032c16f8db51ba61d246bf8dc1294a37c43b987691bd237b433e88b90012187a029c0051b960c8c06582df0dd235fc6da803b1ba6014c44690cf225e0bdc6c54053819635fc01d8f6b00a637a46f786af0e4103de6da8889032607d488a8de4819700146e582c3058e13b401786af059637ac35e80df04821fcc6f7868b1bce15fc4b1890b056e1aa422981af07d20af43d38169222a29c428c8de4805f529403a4005800a00bc33f80750606279a017c00501ee37a401780cb11e903de0658deb06461c4c3ab8de68197001437182d1059e35fc6da80b30076032c42890af00a637bc348802f1bd2474c8c5812f0d6a1a7a017ccb31be100166f68de7000a0c8c389874d0ea237ac6f482cf0dcd00166f38ded054e374c3aa871301ee35fc16a821b01661c249c988a71156437c45d90cf115e032c9f9831b005e001401e8d930456379488a835b070637bc6f084110be103de6f38ded1ba60a9c382824518aa37ac0ff86bd01ee129409a8da081ef37b46f387550dbe22b486f88d5115e0c646d081351b1602d4288867b01ee1c9c15187bd19c6226a382c4ed0dcf089c1538dd300561d5438986cd8ee637c2359c2f10cfd0b9e173867e8d5336d41bb88890e4237ba34fcdb506b60ddc44485310f1e37ba34ec3f91bc119fe33f876d1be119fe6e986a91bce1c4c3ad91211bd512966c58dcb114a37b2250c4a5094119e638987ed0839195e03480a087af1b140548d3b01e10dd637893110435049e71e81271bbd0afe51c814a849b0bfc08141c98b96171423f419180ea0fa415f850721fa0934389925d03924dcc3d083d70d821fb430a85090bee0dd426384b725aa11bc235887903221c7a1bac375204a0fd40e994a0857f0fa432b80e104c209343318679075249742188437089a0afa33cc24d0cae09840e487128bf71b0c2a69044839301d41f4925d1ade1e841eb86c120b235d481786ad0d5607243fe424d864619e450f80130cc649741e185fb173210dc12645fb8bf6141a33cc73303fd14d6117803086ab14d41aa4675a7da24449ff8fd28cb3035c0ed464581ba00ca321c0dd006118de2e785c908fd18b6999805e8bf743f416f45e181ba039a1bace9d1d6e0dd47c245d781fa13e22ccc42f02a115e667b8cfd0e9a33fa1e7c09d079d159e25a8c968aab16a40e580ce86cf508c1b38097019d154626d83a88a9700b424681a70a6f49d406745338b0213042468672825b21844ab812d10de1d92294c3230001148600887130a8e00c2287c6130b9633644cc87a70f5219b4229848b0d9212fa253c0e3056610a440f82db27be3172242ca1900bd061606d818488cf017c2148ae488cb172c15d444b80221c4a223c22702020532084c109022d11162358cd8888311ac634442d8866017a1f7c48d00ed0f3e04b802c804b009400b938f01c50f36159805e8227044c08b41838c7e00c42a685ca82db10bc02f41478abe17dc2fd87050059041e0d281070b9e05b489681e303064e3c086814682db069408385cf013a025c9c7816d005a1e1c3878344879308bc04f43ad845e039a1b9c075044e00021afc43100bd0d660d3891e824b049403a431f87e60c7a1aac54b16490b5e24580ce853319bc146c8e90229097639c82d684a316642d484be826f045c0449278824710fc29485bc806700cc07340358256048c0948daf248a39ba019c93d0e9200d401c803321f6269a019c03500721d2409b934d278a1b9c0194137806a00e407384dd0dea1d2485e8175026e3ca487d8f43059e0b1448d8ed51df600f434386df0166119451282ac82eb1d2426341378976210c44b403581163cea019c9a700661d24018880327b6147c01a808880731a24345829e806b00cc3a480310a9a152429f9343163a1a2434684451e7d00ce01886550c8619142f586150b2a172c35f85330a7e3cec58c8b1b0a3e1e7c3548f450d1605d2018c03100663c72018c137110a437c03a8001051a00c47658ef304f63b841768f2f05d622947354033826e22343888075006a) (ReplayFast.packedGroup 6 0x15d41d483851d7252fc1d2900c810f008412781590006002c8bf823d00ae00b40d3869b0c6e01ac23f812480cf0084005815900060314032806700ea1c4c188824f047a015c016811d034e1a6c02b863702b2002c0438125891a14da08ec3cf0f4615343618fe6818b07f406c82b90676086a033c021049e1c2403380c101b20ae410d40c18d36015c31b823d005a069c05683cf08fe01b48ad40ad83c6503c0f440678026015c384802100ca000c0ac800b045e07e4240821b0856093c03381d912e21c8c08e40678422040a010c065004201d403380130125019e010806700ca01d404380930b3221e2049c0dd0001021e38980750622020c36184c71bb10086033806500060b3416782c100ea0c8c3898429085e00848d7840c804305441c2808708d621e4973807f14b610f452e8a4f0042291a043c08325cd019e032800304d612ec03382cd059e0b048d7840d070a0c8c3898431085e054411a805280cf019413584bb00f2019c389842f010e023e0a88878810f4ed403a83110159019e009842f276a0492032c0df00ca019c1918709118501c63f684c71e7501b69f5940f212101ae02b869b0c6e069c2ba81870716079a032c0df044e05340a580650e12004c8d7806b045a10cc06b406780ae08f403385d700060194036813d049e015c06f815900160cec10d80fd004d01b606f8087059e0b048d7840d06fa0e0c0f0406780ca037c001815900ae1a6c005823d011e17bc0fc81fb09f246bc0608071059e1c0c043822d039218f42a885ac80cb01d4032813b02720002032c06500da019c035c0df0006056402b869b001608f404f824f012611fc016806b0c2e0314202406782b2002c001806501be01b419d87a300ae1a6c11e8067014e01aca69814d03fe10cc116861510222092035ca5f251e1752033c1590016015c34d823d012a019c035843308fe185c682866b120207243f6807d845a00ca036c0df00ae1a6c11e81f909f246bc04a806700d6024c167870308fe053426d909b045901960368057047a023c27c8065012601f2047c0df02b2002c001833b105901f606f91af059e05340d980d680db037c001815900ae1a6c005823d08fe0254351882c800717b43f4800300fa03dc093800300fa037c37082cf01ee1a6c11e845d0fd2056402b800b011e425425d81db029601b407d802d049e035a047c7e900fa03dc1a7800301be1b8416787130d3608f422e848b08d6023c4758658811f027c06b808e80fb1a6c11e845d00061fa403e870900261b240f782cd07861e1203ec0030fd217b403e81278752209203ec00308d61a6c03e87e9069e1c4c34d823d08ba000c245846b0fd617f42ad84bb0a3e461c042c0750622021420580d18a9e14ec592408598aa0b3c093897880fb1fa41a78713047a11744a3807506221b047fb82cf00a701d436092dc8007180402b869b047a11fc03a80530006004c2e980f701060d5412c40038d36015c23f8053098e1fa403a87130d8603441d4807509ba0d6c701900d010601f404280df1cb2000c42888650c323ae4a0781870f7e409a068c7e90bda0df41c28383067e15d4134877d069e131c81340538d36015c23f8075047a11743f485ed0016034438986c300a60df41c28383067e15d413487a30efa0d3c81340538d36015c23f800b0fd208f422e80d10566014a068c5ed0026034407bc0df03dd034603a815904d602942e481a70aea0f0c4be92d51f2a1b1481387c90e45014e34d805708fe01d411e845d0fd217b40ac800b0e261b0c029826b014a17242ba84c7075225f47ca8805204e1f2441c849080a7037c30087e90dc210bc16787a30d36015c23f8075047a014c08d40cb8a924112029c0df02724a3c0298093045a20844ba4053814e00b40c491fa805f173c2e5822c800b00bc02982cf1bd600143504053800a37bc44180051bde36d41bb8685005e0b141688d7f0076094c44290df00a60bc42524053805e0b146e58db5000a37bc1bb868505a235fc01d8253110a437c059802f05e60ab436f8dec800b032c6e5802f058600146f58d7f00a6032c6e5802f058236d407b888d219e0b0c6bf803b01a202bc1728d8a81ef032c6e5802f058236d41618d7f007600146f58681207a094c6c9888905661432065c0051bd61b7407b8db50d02032c09788a7115a42bc41d903d1b26445426e8de70dfe2de43ab8ded0d6637a2097c0051bd642c46c582ef005d032e0028deb1bca032c2718de6819703dc6f280cb1b6a378444483f903ea221486f9148819703dc6da8de5008600146f586810dba032c1ad82a903ea1d24446871108d21584854812e8197032c098c68b217504be6f48db5005e1c4c3a58ded05da0bcc6e0812f176e362a07bc005005e0b340988de50d4a03da098c131000a37ac01782cd1afe1a6436e8057222a364c4b38f6f1bc104c626e80f71bca015c42d84dd01ee379402b80051bd600bc1668d7f0d3208f436e82a71bc20fe44b3805f1b260e3c2b791130a16198c22c40f7800a37ac01782cd1afe02cc01e8da3217e05dc426856121be28fc34e8f18800b00bc167802f000a0b146e540059b6a1a4401782d11afe00ec05980051bc222241fc815302ae364c07b81292246137438691150db2379425182b08253214442690af21be192412940f7805e1dd438491150195))))) (q (q (q (ReplayFast.packedGroup 6 0x4faca07826900ca000419182cf0fda0a7a032c0032472015c9f5869b281e09a41bd83f2804301fc18883e10d82170c010858d00e1008603f831107c21b041e38d9480070194033846b00261c4c010800300be117c03a87bf0d821044034cb0521b20ce2033c69b00ae11fc03281c90c2a019a032c02100ca08b421d80d680cf008403a800300be06ec208843c80cb0dcc001805f00d20b04010806700ca037403a87bf00ae1a6c03682ef047a388c947837d07e60d2ca0183b1076600b404183ee80db0b3c03391ae80d300842f04067859a1782032c02104d6056400584b900ae02844be846b14fe01e412287b500ea024c3df830b00e21b0449e4021847a01a401080970976027c235808700ca315416686730d36015c31b81590016068c30387b500ea01e412288dd00ce1c4c18886c100da01c44b280be80cf07fc3c2880d0785019603480210976027c04380650d36015c31b8159001608f403387090a1246bc26884d3079e48a40d183490c0e114c26d86b107861dea033c05700d2008404f846b010e01e434d863702b2002c1228067034a181c3da80750e260c4446e86c100e210d43914071854a22843eb406780d2008403a809f08d6021c001806d059e019a036c22f00010086032869b00ae11fc2ba87990c6e01b40c3808700d201e4001805f02b2002c22f80750d8a02b406f80c3018a00842698071135e1e8a038c0750d8a046c1918070818b1b142df8079234e120c25591a9213a24bc4b494770afe0f7424b40c38b7e1ed48fb87cf042a25844b4896b176a42746fb84ab28ee162c49d8a94815b01d434d80570d8a16fc31b8159001602944be87b50f9e25ac6fb933101e9021e034807900ca1a6c02b800300be004c0d6871300ea021c23f80a50a9a1b0c2ba922b13e21e643da85bf11ca10442de408780d2019434d80570c6e000c0ac800b047a11ac43c84b309761ca42aa81d9234e074405680870f1a199422986e10dd60b340ff40ad8f922404072408782b208f404383950f26199422984d10c06142406c8164810f1e2c1c2921c80d3019434d80570c6e000c0348013035a1c4c03a8311010e02b4061882505ae033c24685a700ea1c4c36080f7018a09dc21b83a881ef08f49f580c10cca114c2688509059a031e7f887f31fe9031611e858113ce19cc01682cf21a9030e03a869b00ae18dc23f808308c2030a056c013098e1a6c02b8637015a03340098159001611ac43c92751272068c0e692d6815b004c0ac800b030e03dc2a0408780d201d40098713035a019434d80570c6e000c0ac800b047a021c62a82cd172a18f439480ad018a031c07bc1c524e9031e34d80570c6e033440580e4818b180416b80cf03fe132404485a0815b15340dc408780d201d40d6869b00ae18dc001805f010e0334056847f0106030e0368005017f0f740ce40ad88d621e42088b0511c2124491a887d124a12ba043c7db0006017c0b481870dc21bd42088875160901a6043800308d6117c0344087810e1c4c34d80570c6e000c02f847f08c201b43f684c700ea20142088490810f019434d80570c6e0564005823d0e1203dc043847f00da01ac2c08673005a030c3e6408781ee031c02b87090d3618dc0ac800b010e1dc43b680c5019e086c2d480ad01bd021e07b80c700ae1c24032869b0c6e021c16682c10ef214242e884d3017d021e07b80c700ae1c2403281590d36002c11e894f0d92021c8d782c70c4a07dc076408782b2002c240808681ef031c02b87090d3618dc11e80f7023a11fc37082cd0216253c36482dc818f1c2406386e1059a042c3c0411d830e01b40f081e7034a08ba085c60100ae1c24032869b0c6e000c0ac800b047a1bac40989ed27a21fbc91485750f2211fc1ac86730dc1031e02b870900ca1a6c31b8159001608f41918781018a086c06f8625015b1204056820d045d0316163824c817f08f406782d70b4e1234229802d01821602032c065064602fa060d3eb233102fe00184fd09f6185430b80650c0a086c05f934b05fa07fa05fc21b0d36015c23f863700be002c22f810308220bfc582894f0f021af425883c3192e43640ce91b2810f086c17d810280d3017c07a84111a4a2c12032c69b00ae185c23f861509f613f4001806500d2027c1138085843602fc08140698fda1c4c03a831100be01a42a7853b164a042c08b406988163fbc1c282c12299019e38980750fda1b0407a854f208a461c20540658e26015c03a861509f617bc0ac800b047a019403393eb06fa48a43f6802d0d824b740d3927480cf1a6c02b861708fe027c31b8159001608f42c0854a80cb1c4c34d80570c2e11fc30a84fb000608f4033802100ca08bc0e88fbf02fa04243f6808480cf1c4c9f587ed0816153c07a40658d36015c30b847f0c2a17bc31b823d004208bc0d281e7079e48a41c286170d36015c31b8615004208bc0d281e726961c4c27d87ed00a5008634d80570c6e0d14060400380ca00841278067059a0b0400185eb0bde185421782ef045e031c060400380ce0b04010824f0d36015c31b806500060564005823d22fe00b406081a700d2004c11781f9081a0df41c283830aea079c23f83ce80d3008412781590006002c8bf80c1047a015c016806700ea06d41fb835b0d361c4c218808703a207641e780690f4611fc36180150ac2) (q (ReplayFast.packedGroup 6 0x4f2c2b289d906d200ac15a81a7279616ac0d8817106b21f020b8c77d021b0fcc069c0d3000901de0d5812f00de11f44ce807680df06ac00b8075025e000c03786d3098e11fc35786ab13ca1c242ac82df0322037c0ac83550106024ca5480070c6e073c303406f8006052415a888f0356005c03a812f0cda12dc25d84b100de0434367870905be1e0406f84fd05ba024c31281a70c522f4417b8170834f099c2d6410d897601de001801700ea1abc36487ed0ac901be2cf855f0aba00b4229827505f601da00bc00300ea069c00b8623025e06cc35786ad0d5601bc0a480130c2a080c15a8713098e12dc237882510420b7c06f83110af24254337810d037501be0d98075025e000c0dc81c50d921dcc037847c838b000c03a801703660ea40dc41bb86120ad415981b101c906e64ce92de836b1b2438941b3800601d409786cf1802004c0d989752206053c2b241b3825e1b4c25884b70006069c36780130cda114c2ae80170ee60b7c015805103723d9c15a82b30c7e06cc41a935f0f260d0c33780e48367157431181b307ea113432e92c4836715743118a7706a1069e333824106d2046c4ec8974802f04bc0d38667002e038c1b486d30372276441241a7825e000c33681ab035e069c35784530d9e205c3b541af898e004c23e41a7825e000c33681ab039212ec25881a7035e081c0dc88170e261b3c0d981b4837313f43099102836b00ac0a48514836710dc15a82fb02ee1064480862507e61df433a41af8bda202c31e41ab80a2012c0d3410d80a2037c0e48298804f043401383ad01f905ce2ac856f148a49740ac81730721069e00182df03130b540bbc2cb05f60afa0b9c16325aa06ba0b8c22f046d054e20983e8829f0144025813d85aa0bdc15f413b90420042097c6930d1a07fa046c2f10119049e1768826817302e49c741258d8201a40078a8704c62a4a090c42b00bd04763c587aa823700ac50b82d482170e0422640f7844a0b52062c2df005601441b140c388220f3205bc47d00a22112042c2f90669019e3d087b11d6210542c3405789f2116201bc5e112390066327849680231e0c20e87128017356c68587551ae5000e87e80370066000c91c8019006e002c00882cf059a1a6c02b847d0b8e019c48b8187034a08540f393eb037a396c08c82ef02e1019e0018019006e01d40058011059e0b3434d805708fa26740ec83c906461c4c3608805105e10d4822905509ce2b8a01bc00b07c60042005c011000648e400c869b00ae11f40058613116e44fc01b807100cd00de32a85c7006e11842598c9700cf0c8c1d4403791c2088c0ce82ef0426248c04385bd01e639fa008c003247200dc00c86130caa061c134879914ee1a6c02b847d0b8e002c008805f00ce26740e584b319ea18f4042806b882201ac4704085847a325c3e483a90c9a25143bf406b80ea12440ce923524ca21f40788925102e51443894067800648e401b80190c2622dc32a8075030e09a434d805708fa171c11e846103ce01ac2c0802d056a019c4f3913f196601b418480b70109019e9fa85548023000c91c803700321954033869b00ae11f42e3823d07ee10c415984290022069c27c84590aaa1a6c02b847d227e1b241d44011803200dc00192390c2622dc32a822300ea29dc0338187036a1a6c02b847d0b8e05641ad800b03ce267467a863d06ce1f2c1d4801103fe331462a80c31f9e3f4c7c9839d0b71030e14d80c4806f00dc0b68019006e08f4001869b00ae11f491c81870186085403a8435034a171c0ac800b01ee079c9f5837d044210ec1e186d718aa0b1c9c781bd0492006c141811f284639d207bc07524721a6c02b847d0b8e002c4ce81d906ce10442a2819d07d60192062c2851f35030e0d28107129900de0738003247200640c3869b00ae11f42e3823d0792118403a80370d7a1b0438982d7019e169c91d88b70bda030412f8912806f01d403283dd01862a54208805f08620acc1e18325006e3f72061c5bb28ee24bc49287d725ea01c6218849a80cb125c24885bb18f251da01bc37d02e622da010c447020203540d5814f012a00b200cc00324721a6c02b847d048a019403a87bf006e03740a88613116e44fc010801100e2006421e807f000a195c19183ea803301d418683231fa5004640b8011010e1c5c00c852f164d021e21f852f0b7901c680c84bb0ef200147e9807f061a10f2010c71307520084219849b087900de03a87bf00ca015c01b8093059e01c47928f3f27d60a42038c07507c6024a036c7730a29019600192390d36015c23e807500ca01b403880870fda0f0c191843b017f08b400040878d36015c001923908fa0194036805f0b8e195410e84110c26017c21e832f01562564248843701e101c6038897500be01d43df822d01ea16ec208843d010e02b621d80f0810f524c49789251256360430587b7187e48343eb8713065a468a038c0750f7e3c92036c0750f7e01b432a8f250a521fb2036c4290b8e10bc11686130c7a10c403a85c7056601b486b879900e210f419780f121f21242038d2f50bba298457685c3282a41cc420896c80db0ea403a87bf047a05a4256806d04ca01c409085dd14c22bb42e183e5230501c621e80f1083e1242036c323047a0c2415787330e5e279c04a82da80cf0e146b5406580ea000c91c869b00ae) (ReplayFast.packedGroup 6 0x57c0d1815b1042448426383f30916172c04a809b0131056e0d18551035a069c1369187035a069c30a86550b8a29cc915821d005a056c0b9857282b748ac2e286150c4615bc0ae815b188a45a4249909a834f0e641d3804707d2058c915861a83471854263882482c721741cc415f81be089c16a8177029d035e06b8032829f037c11380b5816a141a097c9eb1fed049635586ce823325f4474814a81ef33dc67c875119fd033e24e9022816b000c16f406f886608ba00bc01705de012e00b822700c2012c05a853480a33dfc7d5827f2089012e030801706461c4c11380cf002e012c037832300c20144001803101ee41ec03a843b024903de0018017044e0144030806f064603dc01881190e2504961a785b6823301d406e81d9012e1b0c47840f78c521a3425d934b268609ac2ac81a5212901be0308017064601bc05a80f7087600c4314868d041e1b3c1a78d59212903de29a8226816b018400b83230e26033c113406f80c2014400b8323044e000c03782d1058a03dc0038d611c2a382c0978407016a02cc70840f78e26033e2a6853b0a9e248c592406f80a2005c1918713000601ba030c0510096005c1918713044e000c31180610b36149424786531c9e148c49192410b2a16a42d3863909aa11ec23186070ca201be224807480c301bc3118051002e0c8c389800300c201d406782d109b210d407b8f4b024a3dda07bc003002e089c028806f00c201d4067843b086a0b4431183230e2603dc0038449010609f4149868d0b9632f47cd86cf07e60c840e6909481ef01840288017019e0b0c217805f087601d4191871300de000c16884d9009603dc741903f1f86410427588a507f21cc44539009081e42bc0af89271d6503de34681af0975033e00b807500de014419180f70232033c739827d04fe001c3d18e8282330c8c717827d04fe001c3d18e4c819f005c0378051044e000c08c80070062086413585cb00ea0c8c389843b0752033a07bc01700ea01bc31180510096089c0018e711c5604640038031043209ac05085cb097603da097ce73023238ba030c06100e9046e3988f7a80c3005c171806f0c46014419187130006046c7bd8e711e963d4c3538061114a229c879826f07360ff4092cc9b0d1a1b3c26390950976001c14380311ed207341f9411b80de188c028804b002e0c8c08d868d0d9e131c25881c90d5612ec003827d052632f47cd882907e64b14018411b802e0b8c19187130d82000c028806f1ac2005c191871308be41047d18e8309d63f0c353827b00c2229445390f304de0e6c1f981d90caa049207bcf7719363d2c144897d0a063da2067c9751efe3eac826907f269609fc210844f207d01be00b83230e26089c2a68923019e01bc389853b085e10d421d8075106e017c5728365164d033e00b83230e26089c2a6892311f61854394808f863a1c4c41b80750a7601dc02f843108522c9c1d18ae480ef104441b406f8a9a023c47d405185d2005a025c01706461c4c113800300a2012c03782eb05c2085c067800700ee01d2067c54d08de248c47d4077a17a1b0474181191c9901be025801706461c4c113807500de1d8c237406f8006005c113832300de01d435e80550096014422f8077000e020c23991870a2a0e6410b83c10566126c034407786461c4c2a688fb0962248c28f82e509ea085a037c01706461c4c113800300ea012c6b0854d0a8e153c23788fb0112033c2e58b1c802f000c03a801700de012c0a7894080430404991820f004101be00b81ff00ea04bc001866d00de198c03b86b90d6e09cc08d81a302c6100c65d83f3258a03da0b1c00300ea005c037866d00ee09cc0d18275025e058c25c8637014d068e0ac844d0741058e00b812f00ea01bc33180030cda01dc139811b0d6e09d435c86670b5a068c16a8163005a035405091a704b5068e001879b02c7068c0ad816307e60af208dc0030abe15643cd811a80ef199c0978003182225044ee8b4f09ee069c35d8077067a122a0d3c667025e1f240d383f303b22e5442c9102834f099c008413b8f061c4a03bc1cf03b22d3c0ff812f00061aec303848b08fa052427f82fb029901be00b8075025e000c336806f182225044ee807702760fcc31b81d5039e069c2ac857d09ed069e2d68607096633c423e8105248104ee001801700ea01bc4ee8941025e19b40d3855d0006005c03a89dd128230440ff812f086e04ec881847d0b8e12cc41441a788a614c4071932307ce440203bc3b5025e11341f981d516ee114c0719323111e4c7a037c01703fe04bc001866d047e114c03785a70f8641c49ef8cbb057d01be0018075002e01bc03b812f0cda08fc229855d0cf2072403982f5077a0ec40a485ad080611f4259407782b20e841d8844c80df04bc001866d047e114c00b81ff0f061c24881847d0b8e01dc03781938c46189c1e140778b4e1f0c9ef80ce80df005c0ff870900de04bc881847d0b8e000c336823f08a6157403a85ad00e612cc1d8840280df04bc881847d0b8e000c336823f08a615742d285ab077a01ca00bc075025e000c3368017035601bc4ce910308fa156403b81a7047e114c0c981b30b4a0edc19b8b43056a225401541b38ab203b4313815913ae0fa422683ab078634820c9c65d0f261e2c22181930ada0fcc2ba844c834f12c425b80030cda))) (q (ReplayFast.packedGroup 6 0x24f40d540df8016020c3d2830d04c60d5406f41ab82621e9401d86bd00ea104424b860b0b7606ac317892f124a464c0d6c435092106ae3d284970262002c29c82630b7904c63d283ad001500ee005803b0f4a05b409883ac81d303a40054131807624f2094cc49004100ee094800b0076153404484cf257504a601d835f0016153429d82d301a22c9c30a85dd1049047e117879481d308bc019404380060b24283403b8076010c16882c3059a047c074868b0d1a0ba417881310fe6407c7e38f7d206a3ea4094904a8263406c7bc8fc520663e94823812983ea09ec3e940e9826200ec0748043059a047c1f481ab05a2038409481ad20363de403a829304f6001c9f08fa4835b1fcc80f8f7d00ea0a4c13d800727c23ea2094c26d025104c6074803b00860b3408f83e905860b448248f7f1f92102c1c38eb510fe40f2074c03b00860b3408f82c305a204c48248f7f1f92408480586f70df203a41ce82e91f5504c61af81a68253090c0ac800b070e42a40d389150c2e195430685c5085a07dc0a8831d0c4a4b5208fc35b023e3da41bb8361203e04c4801411f86b60dac194813106b9010e1e68043023e00ac34481ad02521bf20d6c8730015047e021835b0076002c62a8003058e26b4347946b005206b412c81290626047c14e816d06be1244197921b01e104a61ad8fd306de42ec7f6404380760384005804318aa000c16389ad005206b403a885b06223fb43f98fe8808700ec35e800b02520f3401588730dea0fa40ac84dd19ee3d5c7ef87650d0e07d4021873f12a62234485871108d2183c2d982bd185504a61e6814880771af410b803b02520d141f486f5001613741648003135a095462281ad00ea216c1c181ab0a3a0c447518e391f6e1d947ef8fed0ac602cc4ad868311de2b9c86282470b824582094c03b042e002c1ad83450592000c4d6946b02be31140d6810312f22124108822f0c4618545e083bb0c760ac4146403b842e0084162803b06be208201dc4dd1ca23dfc7e49021224602cc01d836b02510d161e682d4867f096c00b42178a0e000c1e682168677172c25f43398f5a125a00fc749003d039e3a480e6824b1d2492b40b5816a1c4a065c749019501be3a4812480bf01bc02f411b8e92046a047c749011d01de3a48076816f1d2405b405780ae017a19bc3d70e250cc6253805e865b143c389425d84ba1c4a191c9e50e250c863a4832083cb0794389431d8e924d0a18dc6cb0e250c6629e8712862f1d24448430589321c4a17bc74910890bbe1fb845482d71d240b542e78cc21c4a172c3470e2502a6054871285c70f4c38942e18e921fd216dc81b00bd0b5e1fb91f884770fdc11d42d38e9220da15ec40100bd087e10f8712857317d438942b38ed61c4a158d17f00bd05961fb8164855f1cb438942ad87ee121a155c3f708b50aa63a485f2854f1d24254422984521c4a152c3f70bcd0a8e36a8712853f1b44389424b84961c4a14dc7490661018e031871285330fdc1694291938e1c4a0f5c1eb0e250a2649f871281eb0fdc07a42878e924342142cd6700bd0a0e682805e84fb1d2439842758e92339a137c7491031097e12f871284cf2f9402f4263a97a1c4a130c7490edd096e3a490fa84a71d2449c424f8e921c72126c64d0e2509261fb933a84831d249b9423f8e924f1211bd1eb0e2505761fb815c846b1d2428a42258e924f6a110c7492835084e3a484f4841f1d249d5420d8e924eda101c749230d07f63a48c8e83f713e402f41f98e9244820fbc7e900bd07be380871283d3205c38941e38ef21c4a0f0c76d0e25076e3b4871283af1d9c38941cd8e6e1c4a0e5c7350e2507263998712838b1d243a341bb8f021c4a0dcc7070e2506ce3ba8712835f1dcc38941ad881a017a0d5c33f00bd069e3a483a883471d241a740e587ee03920c7cffd0fe640020a7c0f10c9612420a6c0dd07820f9c03a92f50d82467c0328b250b122cc200fc01f0aa225f2073c115051a007c2a840df8b7a125c1e2934680cf063c03340b58e1202d2065c5cb0cf1026628388010981008600183fa802704fc073400b801600840098615035a1c4c11380df029e23b407186f5013201e4065814d00060b244d68049188a057c5e081a3081a10c42148f6f10420fcc66c8825025e207435f88c68347004c389870b0c2a017c41a8411087a16f403a85c30d821efc0d1882101e2145c41241a389b61d040608811204d0536065822701be033e17e82d4819700840098713044e06b40058011075210dc218805f082210f424883d107e6022c06740998042004c11380df035a002c0a5830700220ea421b830107e6240a010c2270042002c0a787090fda0c1c00840218042002c04c80df029e1c240a5814d0e261fb4116809f0d7e032c07a40998042002c06f814f0e12052c0a687130fda08b40ec809f208610a43914021844e01d400580df029e1c242238713042a1fb442f843b092e03c421e860b187d002e0a7868901be089c384871301321fb403a81252242131c87d86ad002e002c0af8173123a02fc04d84bd004216b20b9c5cf013e13020afc5e90bee141204cc14f01320b240d686150e12089c34491ab02be131c87d823306ae0c220afc0990006053c384876f098e1ab40adc5cb098102660d6822701be038c0a787090e061a2416a82b50566) (q (ReplayFast.packedGroup 6 0x17345ca800b0aaa007c11e80030042010c4d685070a0a197c49984d30092074433283cf1cee08aa00fc061008e002c00f8b9503a207641cc86150c1a00cc01d85070e1607ca01dc04700c22e5400f81d103b20e6400586150c1a11b40f9401f801600a4035865e80170144005801f0ec601d200fc01f00a2002c2a68061008e173483f8b9503a207641cc836d037e0fa41c8878f0076005c34b8741034d00ee00f8061008e2e540ec81d100a2002c2a6836d07d200cc2838c6917a9007e03080470b9a41fc30a862300760144019800b000600844d68507188a057c28288ed22d21c2c26980e70206012400f80a4808f00ec0238060803f01843118051003e41fa030c03b00c203a2035c017000600cc17880ce80c32454028403b8076005c178803b002e000c17e814880a300cc49e80b4807710ec0198507104200cc01d800300420184465805080c300a401980b50022002c2a6812f1ca20c1c1084051805200cc01d80210022000c283843b016a044c09289330b9e035a01dc029001600ec1448cd102da01d421d85fb11960344826841104f900ee01980290016208c01d893d05da01d42fd8051026e232c068403b8066002c05a8c8705aa084403583cc806701dc3d2806100160c1c1818075062201fc0468003006601dc30a803b005204bc412407f80ee1e9430a8061007600a40058c550e0613fc4fa854d104a172c08b88111266071203bc029007601dc0a2813307860734030407780c201fc074800b00ee0c4c24b8163087605b421a814e80ff20440d14077807601dc0d1806b02d901de030803b102201ac2164061807600a40ff8501028a315400580612482334443887b30a9a165429a863f008e0c0443581d906690186014803b03fe05140088915007600a40ff8145002201dc030880b034d01de01d802903fe140427f814518aa0b2c06c80e1001601d418884c327e202843948b9503b204542ce829500ee07ea030c03b005207fc0a280110482002c51e887301ed00ee00582cd05a200ec30a87a500c21ca45ca82f1002e01d48da82e9011e00a422484d903b223c2030c07f00c20bc492040618076011c03f87a505a20b34185802900161374178816d054a104421e82d30b7a018421d807525721f8c13e81970e7e046a023c7a50c2a011c005407f85d600ec3d282d1059a00a417980752202112202cd485072d00ee49e82d1059a0384014800b00ea00ec068891506560bb4028403b8016133c08881370a9a0294a7340339022069a014c03b001600a40198059034e05d41f9891510f210e40a840598052002c32280330c2a05d44124033805201d400587a501ba024c0f18032805300ec01481d9006600ec01481d900b201d40f181e4805301643d2802903c60f0c21d8130805301643d2803b07821af4014814500fe1e642bf896112d636046fb808303761c649069477039a2cc2041c059127901fe0058059081604ac49e818e805301640148145037900a603f85cf00b20c6c0da8bf90f4a03a40d286290106130424681450636141c01488d30132185c69b860d084a418c0bf8370813342a43d787ab245219c4339408388d60474076407f9bfa01643d280e900ea1af400580df06aa377c19181b30da61a2c0de4059810601640058075062200ec1e086bd02ea173c03f81d301322384220806921b2117ca2884c112d202242de82d301e604b204cc03b00fe074c02c800b00ea0c4435e8497122a01942a78fef1d6a0f9c094936b07d101fe02c807f0015020e02c800b0076076403fcb95092e153c018405980b22e5448a80e900df10440b6405980de086401d81d903a6002c0ba8221082a10441f48285085a053408480e104aa11bc02c406f8076002c11781dd20fe01c40d3404782a2060a007c43d001e291a01dc075001606ac0378099092e153c023800700fe14d40d2803b0d7a0c4404185cf02a6079c0c38169160a0ce42d887f30c690266037807f008e06ac00585cd013215341698871022e022417f84c1000604dc0a4409980fe18542e6863d008e06ac005800700ea020c04c807f0b9a011c01d81ab00de001c03a81530016020c31882170a65058e005854f0a9a232c24b407f808e002c03a806f087a01fc3df800480df104401d4047835605d4005803b035601d4188804700d604a426e84bd097641fc074811301a23dfc61290370d0e1cfa035c00b1fde153c2a688cb01e9011e03a800b008e01ac049803b03560c44135806f088a1efc20890d91fb501be00581ab00ea0c4401d8cb310e21efc20882d31fa501ae0d58243007601bc3cc826d122a05d40d386150466159c035406f808e06ac12080750076070c03784bb096a071c0c886ab122a069c13081f90c2a201c16c8162838f157c0af80d9079d06468d3800080df05d40d54047835605d40d581290486090425d84b5008e06440af85070d12093c1cc806f038d093e23a89150406093c92e41918976011c0d5812900760364168816308ea24541018191049f1854212416383860f3c14c835307d1011e00581290356090c02382c301c20b440508029049e168c0b1424f848609043458cb304da174400f4047801604a40d582430482057c28386890e06007c0508047073211dc0f94243801612f4127826a8133245412982210b96026410bc68d067d0846916800a8357) (ReplayFast.packedGroup 6 0x88c10e81e908220102004c01f0016009c49e84ed066a0f04132813d026a00bc00b83d90cbe0b2c211800908220fe421f8491073e23246fb8881170248d424b821d065d00be49e802986060cd2013c01f127a009c0998c55046e052a013c00b0006007c49e84c30cbe009c11186390c76054c4cc841121b22c1403a879726e210fa013c3c3004e002c001801f0cbe24f414b813b039600a2013c01f03d20084208800b0006197c21f84970c22104c6bb83e9160a1e9c00180750cbe46c42b8843c804324f400f80190042028c013825f05ca095c0424027804e007c49e802103fe002c00b865f127a028c37a81ef049a052c0648715059610442768335001210fc1e0842304ca1ae41fc8611092214941cf85bd0246231426684f0804f002c00f893d0042028c00c80ef020a040409a81eb0392005c3f0865f082210fc19782ad0b7a184431084cd24ce3502010c00b0032056449e802101f603f4082813506ea038c0f581c9002e00741118027030a06ec01681e90c7218ec2af82d70c06058496a402780ea1efc00b86f5035e25d401d82fb0b2e0b9a010c93d00420da40eb93228043007c00c893d00ea00840f0825f05ca095c17c85648043002c03a801f003200840ac893d002e0074111814b0f7e035401386ad0d5e1064184817701d606ec0b880d30c7620a2013c075003e006400b801d04461efc10e893d049a06ec0f486390c761f84013831b0aa616fc19b40278fc209340dd81e900ea1efc00b86bd08a61b4c15b832d09820c243d5848d04ee00cc21190e9072a170c0b48d3b29222a62010c93d01b60afa00ec01d0636007c11881b50d7a00640ac893d004e0da40c28043057e0354010825f08a606ec47182b705ba091449a83090de617fc019802f086a09c42c7822c805f099403a872300e616bc2e7802f08764bd43eb896112d225b46c0889f24020a84576884114c100ce1dc85d92909008600c80750d7a00cc1a180208067007c00e893d036a0c6c118802700860afc00c818506d201d435e8037006600ac02385cf02fa0334010404780ea08b43df843505ea043201bc0d5005a123401b8271004100ce49e801f036a0c6c0138043057e0b1c00c818506d201d401982150e861c3c3df882b1f760b743f9902e806708b401780328087006449e818506d2007c07d80fd020204d4016822d005e07ac16f83490067160491486010181009e03a801f0032056449e81ef035e075c01380fb01fa040409a822d01c607ac180856504aa00b41a4817d03320acc0724027857e4c8c1658c5508a60c245a1855d084608e200ec93d006604d400e82cb0372075c18486af0da5007600f86bd0032009c00e804302fa011c1a08198808f01d435e80208087002c2df822d086a10ec3be92f50fae25844b58d811bee4804590810f1661007600e8019008608b421a93f480871abc00e817d0da61abc12b868b22ce09da013c93d06d2007c01980d501b604d400c802d004e011c13886d30cb6095c345824900860bba023c01f006604d406d80d5127a0da4013825d0032011c369893d0cb6095c345807505de159421b83c2808f002c03a86d30cb6095c34580432952034c1ee81228087074c1f38058806f27340214027927a072435686af0d56009c18440338b7e00cc01b4027804e00b4021c419081247c4337822c806f007c49e821b05f6052a019c00b003e24f40d78037029603d43f08411042a041421f82ad0b7a048c6ab852a803300cc1f4801f127a00640a983cd06be05b41168043008e25d4316804909da06bc01540498b8a184c105800319b231a498e93cf26520b6a023c00b23d20b8c582843d0d8e0cba021c3e9037200ac001869919b20fd40334041887a03c44ac832e8033054c00c403382a600cc00cc22307d2105414e80188067054c1af81c9002e05b411683e90f62497466c82e301e22c142c392d080531044091401f801604e409f893d003e00a402087230066011c021806d03b60f0c31d8223043a012c151830927e201249ef80a71265012e07283cc808740847248043202d011e005893d0006005c4ce82d505f221aa021ce81015e24f47ee89d3007a1394813884f03ae4f845368b9f0611010601486f5003e01040ec83f5053a010c01d89b912ea076c00b40438082076400f83c3086a01f2020c00b005207bc49e813f01c606e4020865d03ae01b402182f5077a09cc151824d0da601249f4855d097a12d40ac85ac8087002c0148139127a0c246958075008617e47ee404396963d7c1408f50808300a400f8139027e24f4020886b00160a740dc893d01c6012469593e900060c240ac825f0aba1f0c1a193fb077e046415580a704a1010614e80290dea007c09c813f127a0bd418182a3009604ec02493e9078618ec31c89990077104440e4029927a04fc10d82fd005100ce0ec83f28053002c09f893d0436007c0ff86bd133a0f3401480e5043a08543be83f3064e2c846df8b1c8053002c49e801f037604fc16f829103fe0c6403a821b056a0adc0ac899d107a038c09c865d03620f0c111863b0c722664014833d0152010421f4029812a12d40a385ac803f0d7c03a801f0446027c21b86c500431044032401f80ea04e421b83f3087610dc0e6893d017e07a44ba82b9056604ec15793e104760b24182400b805200cc0308615008e)))) (q (q (ReplayFast.packedGroup 6 0x2e40228f9500160204050400b81c2006c0e781d5017201147ca838107ce032c4be94230016059c02e802d017600ac34880670611032e2ac807f014300ac05d80f6803702e402280a1003603da05ccf950f320f0407480b58616028e03a805f00b615fc02880412312008a047c00f044d017e0078028807b001c272803d22150066044833a801f01d402d800f003221a4003947511b2236c4928957011e008c3cc87a10f3e01441f489050099003e0458007001e017c07e807480bf0f7c3f9857f12da237c051400f882205b40a8800e803300640cf80b48033017c43480b915d20f2c21d8a950342455c00c40b988220d3202fc01910d202e4598401990d2017c598801915d2048408f405f885a017c3ca40b98e7601d2002c0cb0009002e00580b8816f001400580b680a7014c00240fd8316001207dc00b08f9022e045800481ef002c9c740f586420012076c175000903ae00591de81d30014005831681cf001400582f681cb002c0b5800481c70b8400240e1800a002c15440df854e001206ec00500160a6a06cc4570009035e005820481a7002c143800481a3002c58e40cfa8a20012066c00b14520012062c71b0009030661f8004817b00140058274816b306400240af93de0012054c005001609ba053c00b04cd029612d8004814753bc002409d9182001204cc00b047e001204bd44d0009024e8c28004812300140058234811f4a1c002408da4ee0012043d14b00090216002800b0449020e109800481030014005820e80ff002c106800480fb080c002407799060012039c005001607f2036c00b263d01ae7a7800480cf0014005937a80cb46b4002406390be0012030ca410009016e360800480b30c440024057861e0012028c6fb0009013e0059127000901360058b1a8097002c52b40498a5a0012023c53f0009010e2a180048083151c002403b8ebe001201bc761000900d659f800480671524002402f922a0012014c00b087d00960d3800480471d94002402180162c8200fc00b151d00760058ae2800f001c00e8151087600140058547003a295c0038151087e0c4c5909137086a2b8a00ec0050016151c2a78b1d000e0864547801d164200140058853087d0076002800b0a9a151c21f831311f6002c21f8745086e248c8aa8ae280330f2c1ff4007800a002c2a3854f0a9a23ec58e8089030617ac95d4005800e002c00e80050a8a112c0434007803a001400f80070b7a112c044824b0a69001e005801f000a001c00c801d01e218c421f84cd004214d419780f31942184438c801700460f3401294470906056c19d809d012e0c6c0da8057053a0ccc248819d0dc9009600c801d01e21f74484898323fd008e07887b7065e016c2c2857b0b063c6a010c00b003a10fc00f8007000a00844c28df700464cb424b4023801624f400e8631000a08640b6810702a5008600c801d0041007e005801d087e007c24b8b8112563604002853500320086078816d233a06b200fc00b000a24f4003801d087e112c2de801f0042008c582865518d2074455c8074804705549e9401f8016007422585bd087e00144ba8fef02aa2c12003c01d000a10f400f8081000e09ac002401f803a0014321801901e218c449e801f160a25d4010832d0faa0fa2010c00b127a001400b800303b6031200fc01d003203c4a13801d0cd210f200ec41100ea0074225816d053a0014186801928ea235c6c091e315da2a6459380f310a9007649e8001000a05b41174019800a24f400c81e908760eb200cc43b001610dc1af893d000a00641178f0d01ea104401a936f09224a0c197401992ea002c00c81cd086e001449e8025003a07bc0dc82070bda19043be83f31e4900760058019039a007c225835f056610dc002893d004a0a7c015821b0d1e013c114938f0c82007401183f309d252140c6401f801624f400282b505f62e0c99082cb107a4e3a00cc2b3000a05442e68018803b002c1598005127a00940e688150f8a093400e802b043e086c02780bd271d0076005835f0566073440a87c5000a24f4012824d053e454431386f1056e0ad4301820702ca0574345868f088500660058005127a00940e6863d057204ec2f6889304990026005917a800b0a3c004829d00120d7c00c8491000a03c400e9293065d0076004816c8033002414e800528ee24bc4928009003e0d7c31583c325ea16ec49e883900ea1f5c35e86c50cbe04ec0018028800b008400c822300c6007453083df005e1714309803715da177c46c92a5003e170c03a83f3108200144b68c94805f008400c80630446007453083df001208740198621165a00bc01bc009053900be0058b2115da4bd401740338016112c5478a4715222a6430e834d03d22a1c4ba83cb0f762a4c017c7b90b96155a013c3cd043500660138a9500322ba40108009005e0d7c598402f8ff62fdc1e183248033009c1168a950042002449e8019069a0f9c1e18325033e3f72013c43b1662008410a80090242297420a83e90fba0c7c57440218042087424b4021865e125c00e80f10fba088c21e8009053a1df4248920b228a024486c401d86be0026013801d12ea002435e802f004100760198009127a007c00e8003009900ce004802700660074001801703ae049a019c0210d7a25d4017c2b3082203c42138b04804f00240f08017003a) (q (ReplayFast.packedGroup 6 0x234420b4009800a0d7c0714005801205b40024009800a18440218633125a252c00080510fc2104c20887f90f320fa486c8007087a24bc49285bb001212440438074801310e407880c100e9001e8d8818700060e62002c00508220cba002c611008618cc4958d81053a2a1c1af912b153100060008005000e002c1f4800900520144006800b02a611341a680248013023c004400b8012023c003800900020044228800b19b21a340528016802300a400280010016102c0218975092d003682d837706f23e3424a8eba8013001c35e800500020f04004802f031e00b4014849700a218440218b6920b6472424887a10f6e0fa407883e700ea10e405f4009800e00140008623001200342ac8cd904d21714309868d0006015431f80a901f600ac31e80d709be009487281f112461044053400d8012003c0038005082a10441f4818501d60044004800f000e0014000868f00ea03b401a80570d5a063c0b98025069a0fca004c005000200a4028800907d2054c3d0905b06be0092004c00b0b8a184c00480250c79002e1ad80050052014430880070d7a00041e08b0521b201a42da857f12c6242c4a5856900161fe420b87df11a242bc45d81f5270a3e2c1be900e801300a402880070d7a001400083c119b209a42e286130caa241422f868d000605a41bf80a901ae10f405b802b2586439406481f111fe248c06e84ee800f00240018075000a000400381ff0116031c02b8029024e01447d682791f01001e0048005044e000c03a805f000e014400b8f79207e049c13f8fa480130014004800100ea00342b0802900a2436402d9052801b00140048001001a2c12004c009001e00142088011844e1212006ccd9005e014a004c00d0012003c002800100ea015c3cf805b20a6065420880510582005407c8fca801b0014000807500b6015c06392dd002a00bc66c804d00a240e4272903e80130e240b74005800a1a5403382cf012201d4008800318aa006c000802f0f3e1e7402d8cd9160a037c0198fe6800b001438c8017000a024403a8009001a00bc04b400d801a089a004c01b0122000466c80090f3e013402380490676022459140098036000466c90d900ae00340458091003600047f382c505a20022006c08b00361bd4000805f001e001c308807500b2004c0114005800a1a4c0338016800b0014185801b0002003402f800f008201dc3088012801b089c0024009801a3ddc1c98fc31c9a3ddc0598592800b024400d86f50002001416580e70cee1a4c3d083e90012022c0618018806700dc019807500ae38ec01e8fe0806f01d402b8e3b09ca3f8200cc02900321844726803b1eee352c8188d4f0b261fc44ab84e101621792004c00f21b2017c02080088027256c6fb803e801b10541bb80291c5a3ddc2728f74800b00143d0801a800b0b5404883e9000a004c0068037005a130a01bc00f027e00c2009c2d507d20014048801b000200340098047006700cc0688cd90f3e0132009c00f0026197a002c09100361bd40008029000a019c34980370033011c02180dd0032125a01bc0290c2200fc4988957011600ea002c0290c220b54064809100361bd400080050082011401b88fd09de222c22f84cb099a16f4044852700da13142e390d8806f00a40208953006e016403a40458052010402288fd12a60232022c029008202bc2778b0508be00268d88cd90c850016070801b000200140148611009e16f402382d501b6002406a8105008a00a4023800905aa032437a80af11162c1426583150a4e06042ca8576809f011c266909912de222a002c0290c22024400d8001000a16f406e84cd002e222c022c8fd125a00fa002c86d0112020c00284be807f43643198cd9092d006e03a8001003600a402b8091007e022c7fa403f80be089a00dc0910c221bd41e0803f00ae006c07887dd0ff225dc49280ce807f00041e0804b00b6089c7fa402d80ae01d2006c6930019000601f80e100021a2c3cc83c1012203b403e803500ea012c2e3855924ba1aac35686af02b20e2c2d680e9030a03540d481b10aca0fcc016802e807f1e641e0804b044d00b6309822304650036336804e800300b43cc83c100ea016c2bf8963129625846c0800123c6003401280cd01e205ec14582cf00c500b603a805b00020ec4226838b005a009417488e6805b1e641e080750037016c2bf8963129600361af800b8fc210440148051259500063cc83c11f2a006c005803f008a01d402d857f12d637dc025805d06b600041f9839b0f8e0034012802c80bb00fc3c587af089a0fa423c87c7036d012e03a8059014501161c686ee807f0ebc085401b9f2a0f040ef856b07ea0fcc1ad8381073601e43cc807500b615fc4b58df7048e00342e285cb00fe006c012804500a2018200dceb91f0e00fc806400b801605640c9841b07e9002e005801b07e60e6c1fa8381071a0d6c7ca80790f320f0403a805b0afe258c4b5894b1bee091c006802d004a011402886110ff21f841a640458096170c21c801f03360702016c381071a0d6c7ca8eb91f0e4034016803fa0aa40f402888850052419c20888bc805b25d403f400d80b600bc75c8f87201a00fc0ab802d20aa1a4403f804f0ac21ba40bc8fcd10c60fe4006402da8ee034a00dc07500033e540ec8001044e03a2000c1410001002e3cc83c1016a) (ReplayFast.packedGroup 4 0x1c197800501e23d1c156835e8017001c248832f03420044308800b01ba16f42668017003603cc00682ad0fc2514c10485130a350036002800c8037088c0184017865e004e00280f1092210f41af8001246a31840a9400b800e0cbc008861100a2000400280f10922189c31880170ab2171430980130caa088c21e877d0156177c0fb887d12ee006c0f685e30c0602f43fc800b09ae406c3cc83e9008e336430d828308e203fc279852480370014078948b01de422a009c011002e001c309852102a2004c00cc7990f4215d41f44017800e00443088491160a436404e80130f76005c03c809f1b1a10f200bc4650912117c4fd40158f9e25844b189191296176c3fc40138e46012a008c007092e1824248806b00e900163fd8025000e01443fd800512ea2072005c00700a218443d087f880130014003c02908220a740148007003e00740388021241e235c0498074800f05b42088028800b0004017800500a240ac048807500b6409a002c19f092e002420880090fc200140218001005e18440288633125624b45da8d811296506490087f90f3208040a98b0501e248d40038491045a1f1c79f9437007201ca004c043000200bc810800907e20fb4005800d86be03c2005c611008618cc4978925125a252c4958d810b7601443ee80c52612))) (q (ReplayFast.packedGroup 3 0x2e002800b011e001c0028051005a3fa2005c005010a10440058c5505a219b404c800110d613b414e93de80170014047800508220f3404280e50dc6003403a835f053a015c0058feb020a00c40028057000200241118fd307b60362008c07b013213b2007c06f00090036007800480170c249ef82be800b0014078843700160014056400b8016125c1978491000a03c46e1835e8017002c248832f001a004406e801b00250046003849100160cbc006800109061884044804707aa00c4111843d0efa349c85c400d800e184402887bb09060cbc0d08621001a16f404485bf07aa019404e843d160a184c00c8014801b) (q (ReplayFast.packedGroup 2 0x10541f48139012a026c042800108220cc2001c007000a0004004800b0082011c2e58049001e052c077818900060aec548841106be2c9c90d84668003001c004800b0082088c000813f0286003462a82cb00210036002802d000e0014004800b008e00042e5804900a2376c7eb80750b220f6c00182bb14b1) (ReplayFast.packedGroup 1 0xe0014004800b0002011c2e5841106be03d2000c0050002000c2088027011e0012001c007001601041138007000a002c02080470006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38020 : (runProg 6 (evenMask 217) (s38020,get4 s38020 0) p38020).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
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
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [24] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [40] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6653 := (m.poolC false [39, 51] [40] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6655 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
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
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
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
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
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
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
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
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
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
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h22 h30 h60 h62 h64 h78 h84 h87 h95 h104 h124 h126
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u94 := (R u30 Z1519 30)
  have u31 := (R u95 Z1572 95)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s38020 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3235 u31 31) u64 64),(R Z7687 u64 64),(R u1 Z3 1)⟩,⟨Z724,(R (R (R Z4753 u14 14) u22 22) u78 78),Z724,Z724⟩,⟨(R u95 Z1504 95),(R Z6040 u16 16),(R u95 Z1504 95),(R u95 Z1504 95)⟩,⟨(R u109 Z2327 109),Z6875,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z159,Z3465,Z159,Z159⟩,⟨Z994,(R (R (R Z5057 u14 14) u78 78) u84 84),Z994,Z994⟩,⟨Z1782,(R (R Z6272 u16 16) u104 104),Z1782,Z1782⟩,⟨(R u49 Z2529 49),(R Z7136 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u87 Z334 87),Z3675,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u95 (R u87 Z1191 87) 95),(R (R Z5149 u14 14) u78 78),(R u95 (R u87 Z1191 87) 95),(R u95 (R u87 Z1191 87) 95)⟩,⟨Z1989,Z6484,Z1989,Z1989⟩,⟨Z2764,(R Z7336 u16 16),Z2764,Z2764⟩⟩,⟨⟨Z495,Z3883,Z495,Z495⟩,⟨Z1337,Z5662,Z1337,Z1337⟩,⟨(R u43 Z2214 43),(R Z6725 u104 104),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2890 u104 104),Z7479,(R Z2890 u104 104),(R Z2890 u104 104)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z3312 u124 124) u126 126),(R (R Z7758 u64 64) u104 104),(R u65 Z27 65)⟩,⟨Z820,(R Z4795 u84 84),Z820,Z820⟩,⟨(R u95 Z1605 95),(R Z6098 u64 64),(R u95 Z1605 95),(R u95 Z1605 95)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6921 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R Z188 u84 84),Z3515,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1011,(R (R (R Z5077 u14 14) u78 78) u84 84),Z1011,Z1011⟩,⟨Z1850,Z6334,Z1850,Z1850⟩,⟨(R u49 Z2577 49),(R Z7201 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z360,Z3733,Z360,Z360⟩,⟨(R u87 Z1230 87),(R (R Z5171 u14 14) u78 78),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨(R Z2044 u104 104),(R Z6532 u64 64),(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨Z2801,(R Z7359 u16 16),Z2801,Z2801⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4124 u14 14) u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1382 u31 31),Z5739,(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨(R u107 Z2235 107),(R Z6769 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u62 (R u60 Z2959 60) 62),(R Z7546 u104 104),(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3339,(R Z7834 u104 104),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4876,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u30 Z1636 30),Z6162,(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨Z2484,Z6994,Z2484,Z2484⟩⟩,⟨⟨(R u65 Z233 65),Z3561,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1122,(R (R (R Z5096 u14 14) u22 22) u78 78),Z1122,Z1122⟩,⟨(R Z1885 u104 104),Z6384,(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨(R u60 Z2646 60),(R Z7294 u16 16),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z391,Z3800,Z391,Z391⟩,⟨Z1283,(R (R Z5321 u22 22) u84 84),Z1283,Z1283⟩,⟨Z2062,(R Z6630 u104 104),Z2062,Z2062⟩,⟨(R u87 Z2831 87),(R Z7395 u16 16),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4152 u14 14) u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1413,Z5911,Z1413,Z1413⟩,⟨(R u43 Z2251 43),Z6796,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u107 Z3037 107),Z7613,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3395,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z933 u84 84),(R (R Z4920 u14 14) u78 78),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1742,Z6222,Z1742,Z1742⟩,⟨(R u113 Z2511 113),(R Z7054 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z292,Z3620,Z292,Z292⟩,⟨(R u87 Z1175 87),(R (R Z5129 u14 14) u78 78),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1950,Z6432,Z1950,Z1950⟩,⟨(R u49 Z2700 49),(R (R Z7314 u16 16) u104 104),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u65 Z443 65),Z3858,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u30 Z1312 30),(R Z5381 u84 84),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2155,Z6680,Z2155,Z2155⟩,⟨(R Z2864 u64 64),Z7434,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z612,(R Z4274 u84 84),Z612,Z612⟩,⟨(R u60 Z1433 60),Z5988,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u45 Z2310 45),Z6829,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u62 (R u45 Z3115 45) 62),Z7668,(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3239,(R Z7718 u104 104),(R u1 Z8 1)⟩,⟨(R (R Z749 u16 16) u31 31),(R (R Z4758 u14 14) u78 78),(R (R Z749 u16 16) u31 31),(R (R Z749 u16 16) u31 31)⟩,⟨Z1509,Z6054,Z1509,Z1509⟩,⟨(R u45 Z2331 45),(R Z6885 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z163,Z3491,Z163,Z163⟩,⟨Z998,(R (R Z5062 u14 14) u78 78),Z998,Z998⟩,⟨(R u107 Z1815 107),(R (R Z6289 u16 16) u64 64),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2549 113),(R Z7169 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z341,Z3684,Z341,Z341⟩,⟨(R u87 Z1197 87),(R (R Z5153 u14 14) u78 78),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R Z1993 u104 104),(R Z6490 u64 64),(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨Z2776,(R Z7340 u16 16),Z2776,Z2776⟩⟩,⟨⟨Z505,Z3976,Z505,Z505⟩,⟨Z1347,Z5701,Z1347,Z1347⟩,⟨(R u43 Z2222 43),Z6736,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u49 Z2902 49),Z7483,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3317,Z7763,(R u65 Z31 65)⟩,⟨(R Z824 u78 78),Z4850,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u95 (R u87 Z1609 87) 95),Z6110,(R u95 (R u87 Z1609 87) 95),(R u95 (R u87 Z1609 87) 95)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z6931 u16 16) u64 64),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R Z192 u84 84),Z3522,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R (R Z1063 u22 22) u23 23),(R (R (R Z5081 u14 14) u78 78) u84 84),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z1859,Z6350,Z1859,Z1859⟩,⟨(R u113 Z2602 113),Z7238,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z369,Z3756,Z369,Z369⟩,⟨Z1241,(R (R Z5178 u14 14) u78 78),Z1241,Z1241⟩,⟨Z2050,(R Z6546 u104 104),Z2050,Z2050⟩,⟨(R Z2811 u23 23),(R (R Z7382 u16 16) u64 64),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R u107 Z548 107),(R (R (R Z4130 u14 14) u22 22) u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u95 Z1387 95),Z5763,(R u95 Z1387 95),(R u95 Z1387 95)⟩,⟨(R u107 Z2239 107),(R Z6775 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2992,(R Z7555 u104 104),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3355,(R (R Z7839 u64 64) u104 104),(R u65 Z64 65)⟩,⟨Z899,(R (R (R Z4905 u14 14) u78 78) u84 84),Z899,Z899⟩,⟨(R u95 Z1658 95),Z6180,(R u95 Z1658 95),(R u95 Z1658 95)⟩,⟨(R u49 Z2491 49),(R Z7000 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z247,Z3578,Z247,Z247⟩,⟨Z1128,(R (R Z5115 u14 14) u78 78),Z1128,Z1128⟩,⟨(R Z1889 u104 104),Z6394,(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨Z2660,(R Z7300 u16 16),Z2660,Z2660⟩⟩,⟨⟨(R Z401 u104 104),Z3816,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1290,(R Z5343 u84 84),Z1290,Z1290⟩,⟨Z2066,(R Z6652 u64 64),Z2066,Z2066⟩,⟨Z2840,Z7401,Z2840,Z2840⟩⟩,⟨⟨Z594,(R (R Z4164 u14 14) u78 78),Z594,Z594⟩,⟨Z1419,Z5962,Z1419,Z1419⟩,⟨(R u107 Z2272 107),(R Z6805 u64 64),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u107 Z3045 107),(R (R Z7622 u64 64) u104 104),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3418,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z958 u23 23),(R Z4942 u84 84),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1756,(R Z6236 u16 16),Z1756,Z1756⟩,⟨(R u113 Z2515 113),(R Z7058 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3639,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u95 (R u87 Z1179 87) 95),(R (R Z5133 u14 14) u78 78),(R u95 (R u87 Z1179 87) 95),(R u95 (R u87 Z1179 87) 95)⟩,⟨Z1961,(R Z6446 u64 64),Z1961,Z1961⟩,⟨(R u113 Z2714 113),(R Z7318 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z459,Z3862,Z459,Z459⟩,⟨Z1317,(R Z5473 u22 22),Z1317,Z1317⟩,⟨Z2178,(R Z6688 u64 64),Z2178,Z2178⟩,⟨Z2868,(R Z7447 u104 104),Z2868,Z2868⟩⟩,⟨⟨Z616,Z4516,Z616,Z616⟩,⟨Z1445,(R Z6005 u104 104),Z1445,Z1445⟩,⟨(R u109 Z2314 109),Z6843,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 Z3147 109),(R Z7674 u104 104),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u95 Z3246 95),(R Z7732 u64 64),(R u65 Z19 65)⟩,⟨(R u95 Z758 95),(R (R Z4763 u14 14) u78 78),(R u95 Z758 95),(R u95 Z758 95)⟩,⟨(R u62 (R u30 Z1523 30) 62),Z6064,(R u62 (R u30 Z1523 30) 62),(R u62 (R u30 Z1523 30) 62)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z6895 u104 104),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨Z167,Z3498,Z167,Z167⟩,⟨Z1002,(R (R Z5066 u14 14) u78 78),Z1002,Z1002⟩,⟨(R u107 Z1828 107),Z6298,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2553 113),(R (R Z7182 u16 16) u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u87 Z345 87),Z3707,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1220,(R (R Z5159 u14 14) u78 78),Z1220,Z1220⟩,⟨Z2006,Z6506,Z2006,Z2006⟩,⟨Z2783,(R (R Z7347 u16 16) u104 104),Z2783,Z2783⟩⟩,⟨⟨Z509,Z4020,Z509,Z509⟩,⟨(R Z1354 u94 94),Z5713,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u107 Z2226 107),(R Z6748 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u113 Z2930 113),Z7502,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3321,(R Z7818 u104 104),(R u1 Z36 1)⟩,⟨Z828,Z4859,Z828,Z828⟩,⟨(R u95 (R u87 Z1613 87) 95),Z6124,(R u95 (R u87 Z1613 87) 95),(R u95 (R u87 Z1613 87) 95)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6954,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u1 Z199 1),Z3546,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1068 u23 23),(R (R (R Z5087 u14 14) u78 78) u84 84),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1866,Z6358,Z1866,Z1866⟩,⟨(R u113 Z2612 113),Z7255,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3761,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R Z1253 u84 84),(R (R Z5186 u14 14) u78 78),(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨Z2054,Z6554,Z2054,Z2054⟩,⟨Z2819,(R (R Z7386 u16 16) u104 104),Z2819,Z2819⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4143 u14 14) u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u95 Z1391 95),Z5775,(R u95 Z1391 95),(R u95 Z1391 95)⟩,⟨(R u43 Z2243 43),Z6779,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z2996 u124 124),(R Z7560 u64 64),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3375,Z7843,(R u65 Z68 65)⟩,⟨Z907,(R (R Z4910 u14 14) u78 78),Z907,Z907⟩,⟨Z1669,Z6190,Z1669,Z1669⟩,⟨(R u49 Z2496 49),(R (R Z7026 u64 64) u104 104),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3601,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨Z1137,(R (R Z5119 u14 14) u78 78),Z1137,Z1137⟩,⟨(R u109 Z1924 109),Z6402,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2677 u84 84),(R Z7304 u16 16),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R Z405 u104 104),Z3825,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1301,(R Z5362 u84 84),Z1301,Z1301⟩,⟨Z2074,(R Z6658 u104 104),Z2074,Z2074⟩,⟨Z2846,(R Z7410 u64 64),Z2846,Z2846⟩⟩,⟨⟨Z602,(R (R Z4172 u14 14) u78 78),Z602,Z602⟩,⟨(R u60 Z1423 60),Z5972,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2299 45),Z6813,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7642 u64 64),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3434,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u87 Z979 87),Z4985,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1771,(R Z6244 u16 16),Z1771,Z1771⟩,⟨(R u113 Z2519 113),(R Z7076 u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z305,Z3652,Z305,Z305⟩,⟨(R u95 (R u87 Z1183 87) 95),(R (R Z5139 u14 14) u78 78),(R u95 (R u87 Z1183 87) 95),(R u95 (R u87 Z1183 87) 95)⟩,⟨Z1967,Z6456,Z1967,Z1967⟩,⟨(R u113 Z2726 113),(R Z7322 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z475,Z3868,Z475,Z475⟩,⟨Z1321,Z5593,Z1321,Z1321⟩,⟨Z2202,Z6702,Z2202,Z2202⟩,⟨Z2875,(R Z7452 u64 64),Z2875,Z2875⟩⟩,⟨⟨(R u45 Z633 45),Z4572,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R (R Z1463 u84 84) u124 124),Z6012,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u109 Z2319 109),(R Z6847 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u62 (R u30 Z3165 30) 62),Z7678,(R u62 (R u30 Z3165 30) 62),(R u62 (R u30 Z3165 30) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3299,(R Z7754 u104 104),(R u65 Z23 65)⟩,⟨Z810,(R Z4789 u84 84),Z810,Z810⟩,⟨(R u95 Z1599 95),Z6084,(R u95 Z1599 95),(R u95 Z1599 95)⟩,⟨(R (R Z2381 u78 78) u126 126),Z6912,(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩⟩,⟨⟨Z178,Z3506,Z178,Z178⟩,⟨Z1006,(R (R Z5072 u14 14) u78 78),Z1006,Z1006⟩,⟨Z1840,Z6322,Z1840,Z1840⟩,⟨(R u113 Z2557 113),Z7192,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z354,Z3716,Z354,Z354⟩,⟨(R (R Z1224 u22 22) u23 23),(R (R Z5165 u14 14) u78 78),(R (R Z1224 u22 22) u23 23),(R (R Z1224 u22 22) u23 23)⟩,⟨Z2018,Z6518,Z2018,Z2018⟩,⟨Z2787,(R Z7351 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R u43 Z516 43),(R Z4060 u84 84),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R Z1359 u94 94),Z5726,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u107 Z2230 107),(R Z6765 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2946,(R Z7511 u64 64),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3326,Z7823,(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4864,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u95 Z1617 95),Z6150,(R u95 Z1617 95),(R u95 Z1617 95)⟩,⟨Z2477,(R Z6976 u104 104),Z2477,Z2477⟩⟩,⟨⟨(R u65 Z225 65),Z3555,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1076,(R (R (R Z5092 u14 14) u22 22) u78 78),Z1076,Z1076⟩,⟨Z1878,Z6374,Z1878,Z1878⟩,⟨(R u113 Z2617 113),(R Z7286 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z384,Z3765,Z384,Z384⟩,⟨Z1276,(R Z5200 u84 84),Z1276,Z1276⟩,⟨Z2058,Z6562,Z2058,Z2058⟩,⟨(R u87 Z2823 87),(R Z7390 u16 16),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z579,(R (R Z4148 u14 14) u78 78),Z579,Z579⟩,⟨(R u95 Z1397 95),Z5798,(R u95 Z1397 95),(R u95 Z1397 95)⟩,⟨(R u43 Z2247 43),Z6788,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u60 (R u43 Z3007 43) 60),(R Z7577 u64 64),(R u60 (R u43 Z3007 43) 60),(R u60 (R u43 Z3007 43) 60)⟩⟩⟩,⟨⟨⟨Z87,Z3382,(R Z7848 u64 64),Z87⟩,⟨Z929,(R (R Z4914 u14 14) u78 78),Z929,Z929⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6210 u104 104),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2507 113),(R Z7030 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z283,Z3616,Z283,Z283⟩,⟨Z1144,(R (R Z5123 u14 14) u78 78),Z1144,Z1144⟩,⟨(R u109 Z1936 109),Z6412,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2681,(R Z7308 u16 16),Z2681,Z2681⟩⟩,⟨⟨(R u1 Z423 1),Z3830,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1306,(R Z5373 u84 84),Z1306,Z1306⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6670 u64 64) u104 104),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2853,Z7429,Z2853,Z2853⟩⟩,⟨⟨Z608,Z4216,Z608,Z608⟩,⟨(R u60 Z1429 60),Z5980,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2306 45),Z6824,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R u60 Z3078 60) u64 64),Z7649,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨Z141,Z3460,Z141,Z141⟩,⟨Z990,Z5012,Z990,Z990⟩,⟨Z1778,(R Z6253 u16 16),Z1778,Z1778⟩,⟨(R u49 Z2523 49),Z7108,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z324 u23 23),Z3660,(R Z324 u23 23),(R Z324 u23 23)⟩,⟨(R u87 Z1187 87),(R (R Z5143 u14 14) u78 78),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1979,Z6474,Z1979,Z1979⟩,⟨(R u62 Z2745 62),(R Z7329 u16 16),(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨(R Z484 u14 14),Z3878,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u30 Z1326 30),Z5642,(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2206,Z6713,Z2206,Z2206⟩,⟨Z2884,(R Z7475 u104 104),Z2884,Z2884⟩⟩,⟨⟨(R u109 Z660 109),(R Z4735 u84 84),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u30 Z1471 30),(R Z6026 u64 64),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u109 Z2323 109),(R Z6871 u104 104),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R u62 Z3179 62) u64 64),Z7682,(R (R u62 Z3179 62) u64 64),(R (R u62 Z3179 62) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z3236 u31 31) u64 64),(R Z7691 u104 104),(R u1 Z4 1)⟩,⟨(R Z746 u16 16),(R (R Z4755 u14 14) u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u95 Z1505 95),Z6046,(R u95 Z1505 95),(R u95 Z1505 95)⟩,⟨(R u109 Z2328 109),(R Z6877 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z160,Z3467,Z160,Z160⟩,⟨Z995,(R (R (R Z5058 u14 14) u22 22) u78 78),Z995,Z995⟩,⟨Z1784,(R Z6276 u16 16),Z1784,Z1784⟩,⟨(R u49 Z2530 49),(R Z7158 u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z335,Z3680,Z335,Z335⟩,⟨(R u95 (R u87 Z1192 87) 95),(R (R Z5150 u14 14) u78 78),(R u95 (R u87 Z1192 87) 95),(R u95 (R u87 Z1192 87) 95)⟩,⟨(R Z1990 u104 104),Z6486,(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨Z2770,(R (R Z7337 u16 16) u104 104),Z2770,Z2770⟩⟩,⟨⟨Z499,Z3884,Z499,Z499⟩,⟨Z1341,Z5668,Z1341,Z1341⟩,⟨(R u43 Z2216 43),Z6726,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R Z2891 u104 104),Z7480,(R Z2891 u104 104),(R Z2891 u104 104)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z3313 u124 124) u126 126),Z7760,(R u65 Z28 65)⟩,⟨Z821,(R Z4805 u22 22),Z821,Z821⟩,⟨(R u95 (R u87 Z1606 87) 95),(R Z6100 u64 64),(R u95 (R u87 Z1606 87) 95),(R u95 (R u87 Z1606 87) 95)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6922 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z189,Z3517,Z189,Z189⟩,⟨Z1013,(R (R (R Z5078 u14 14) u78 78) u84 84),Z1013,Z1013⟩,⟨Z1853,Z6338,Z1853,Z1853⟩,⟨(R u49 Z2578 49),(R Z7232 u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z363,Z3735,Z363,Z363⟩,⟨(R u87 Z1231 87),(R (R Z5172 u14 14) u78 78),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R Z2046 u104 104),Z6542,(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨Z2804,(R Z7360 u16 16),Z2804,Z2804⟩⟩,⟨⟨(R u107 Z542 107),(R (R (R Z4125 u14 14) u78 78) u84 84),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1383 u31 31),Z5756,(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R u107 Z2236 107),(R Z6772 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u60 Z2962 60),(R Z7552 u104 104),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3351,(R Z7835 u104 104),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4879,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R (R Z1650 u16 16) u31 31) u64 64),(R Z6170 u16 16),(R (R (R Z1650 u16 16) u31 31) u64 64),(R (R (R Z1650 u16 16) u31 31) u64 64)⟩,⟨(R Z2485 u104 104),(R Z6995 u104 104),(R Z2485 u104 104),(R Z2485 u104 104)⟩⟩,⟨⟨(R u65 Z237 65),Z3572,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1124,(R (R (R Z5097 u14 14) u22 22) u78 78),Z1124,Z1124⟩,⟨(R Z1886 u104 104),Z6386,(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨Z2647,(R Z7295 u16 16),Z2647,Z2647⟩⟩,⟨⟨Z393,Z3810,Z393,Z393⟩,⟨Z1284,(R Z5340 u84 84),Z1284,Z1284⟩,⟨Z2063,Z6634,Z2063,Z2063⟩,⟨(R u87 Z2832 87),(R (R Z7396 u16 16) u64 64),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4153 u14 14) u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1416,Z5954,Z1416,Z1416⟩,⟨(R u60 (R u43 Z2252 43) 60),(R Z6800 u104 104),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨(R u107 Z3041 107),(R Z7618 u104 104),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3412,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z934,(R Z4939 u84 84),Z934,Z934⟩,⟨Z1749,Z6226,Z1749,Z1749⟩,⟨(R u113 Z2512 113),(R Z7055 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3632,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u95 (R u87 Z1176 87) 95),(R (R Z5130 u14 14) u78 78),(R u95 (R u87 Z1176 87) 95),(R u95 (R u87 Z1176 87) 95)⟩,⟨Z1955,Z6434,Z1955,Z1955⟩,⟨(R u113 Z2708 113),(R Z7315 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3859,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u30 Z1313 30),(R Z5382 u84 84),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2175,Z6682,Z2175,Z2175⟩,⟨(R Z2865 u64 64),(R Z7438 u104 104),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z613,Z4445,Z613,Z613⟩,⟨Z1434,Z5990,Z1434,Z1434⟩,⟨(R u45 Z2311 45),(R Z6833 u104 104),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u45 Z3121 45),Z7669,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u95 Z3241 95),(R (R Z7722 u64 64) u104 104),(R u1 Z9 1)⟩,⟨Z752,(R (R Z4759 u14 14) u78 78),Z752,Z752⟩,⟨Z1510,Z6056,Z1510,Z1510⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6888,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨Z164,Z3493,Z164,Z164⟩,⟨Z999,(R (R Z5063 u14 14) u78 78),Z999,Z999⟩,⟨(R u107 Z1818 107),(R (R Z6292 u16 16) u64 64),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2550 113),(R Z7172 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u87 Z342 87),Z3686,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1201,(R (R Z5156 u14 14) u78 78),Z1201,Z1201⟩,⟨Z1994,(R Z6492 u64 64),Z1994,Z1994⟩,⟨Z2779,(R Z7341 u16 16),Z2779,Z2779⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z3978 u14 14) u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1348,Z5709,Z1348,Z1348⟩,⟨(R u43 Z2223 43),Z6738,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u113 Z2921 113),Z7484,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3318,(R Z7765 u64 64),(R u65 Z32 65)⟩,⟨(R Z825 u78 78),Z4851,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u95 Z1610 95),Z6114,(R u95 Z1610 95),(R u95 Z1610 95)⟩,⟨Z2435,(R Z6940 u104 104),Z2435,Z2435⟩⟩,⟨⟨(R Z193 u84 84),Z3524,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R (R Z1064 u22 22) u23 23),(R (R (R Z5082 u14 14) u78 78) u84 84),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨Z1861,Z6352,Z1861,Z1861⟩,⟨(R u113 Z2603 113),Z7246,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z372,Z3758,Z372,Z372⟩,⟨Z1242,(R (R Z5179 u14 14) u78 78),Z1242,Z1242⟩,⟨Z2051,(R Z6548 u104 104),Z2051,Z2051⟩,⟨(R Z2812 u23 23),(R (R Z7383 u16 16) u104 104),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4138 u14 14) u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1388,Z5764,Z1388,Z1388⟩,⟨(R u107 Z2240 107),(R Z6776 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R Z2993 u124 124) u126 126),(R (R Z7556 u64 64) u104 104),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3357,(R Z7840 u104 104),(R u65 Z65 65)⟩,⟨(R Z904 u22 22),(R (R (R Z4906 u14 14) u22 22) u78 78),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u95 Z1660 95),Z6182,(R u95 Z1660 95),(R u95 Z1660 95)⟩,⟨(R u49 Z2492 49),Z7017,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),Z3579,(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨Z1131,(R (R Z5116 u14 14) u78 78),Z1131,Z1131⟩,⟨Z1890,Z6396,Z1890,Z1890⟩,⟨Z2666,(R (R Z7301 u16 16) u104 104),Z2666,Z2666⟩⟩,⟨⟨(R Z402 u104 104),Z3817,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1293,(R Z5346 u84 84),Z1293,Z1293⟩,⟨Z2067,(R Z6653 u104 104),Z2067,Z2067⟩,⟨Z2841,(R Z7405 u104 104),Z2841,Z2841⟩⟩,⟨⟨Z596,(R (R Z4166 u14 14) u78 78),Z596,Z596⟩,⟨(R u60 Z1420 60),(R Z5966 u16 16),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u107 Z2273 107),Z6808,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z3047 u124 124),Z7625,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3420,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z959 u23 23),(R Z4960 u22 22),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1768,(R Z6238 u16 16),Z1768,Z1768⟩,⟨(R u113 Z2516 113),(R (R Z7062 u16 16) u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3641,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u87 Z1180 87),(R (R Z5134 u14 14) u78 78),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1962,Z6450,Z1962,Z1962⟩,⟨(R u113 Z2718 113),(R (R Z7319 u16 16) u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z463,Z3863,Z463,Z463⟩,⟨(R u30 Z1318 30),(R Z5482 u22 22),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2197,Z6690,Z2197,Z2197⟩,⟨Z2870,Z7448,Z2870,Z2870⟩⟩,⟨⟨Z617,Z4528,Z617,Z617⟩,⟨Z1451,(R Z6006 u104 104),Z1451,Z1451⟩,⟨(R u109 Z2315 109),Z6844,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 Z3150 109),(R Z7675 u104 104),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u95 Z3252 95),(R Z7748 u104 104),(R u65 Z20 65)⟩,⟨Z772,(R (R Z4764 u14 14) u78 78),Z772,Z772⟩,⟨(R u62 (R u30 Z1526 30) 62),Z6074,(R u62 (R u30 Z1526 30) 62),(R u62 (R u30 Z1526 30) 62)⟩,⟨(R u109 Z2356 109),Z6896,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z172,Z3500,Z172,Z172⟩,⟨Z1003,(R (R Z5067 u14 14) u78 78),Z1003,Z1003⟩,⟨Z1833,Z6304,Z1833,Z1833⟩,⟨(R u113 Z2554 113),(R Z7183 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u87 Z346 87),Z3708,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1221,(R (R Z5160 u14 14) u78 78),Z1221,Z1221⟩,⟨Z2008,(R Z6510 u104 104),Z2008,Z2008⟩,⟨(R Z2784 u126 126),(R Z7348 u16 16),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4050 u14 14) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1355 u94 94),Z5716,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u107 Z2227 107),Z6754,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u113 Z2934 113),(R Z7506 u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3322,(R Z7819 u104 104),(R u1 Z37 1)⟩,⟨(R Z829 u78 78),Z4860,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u95 Z1614 95),Z6126,(R u95 Z1614 95),(R u95 Z1614 95)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6965 u104 104),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u1 Z200 1),Z3547,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u87 Z1070 87),(R (R (R Z5089 u14 14) u22 22) u78 78),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1867,Z6360,Z1867,Z1867⟩,⟨(R u113 Z2613 113),(R Z7278 u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z380,Z3762,Z380,Z380⟩,⟨Z1254,(R (R Z5189 u14 14) u78 78),Z1254,Z1254⟩,⟨Z2055,Z6556,Z2055,Z2055⟩,⟨(R u87 Z2820 87),(R (R (R Z7387 u16 16) u64 64) u104 104),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z559,(R (R Z4144 u14 14) u78 78),Z559,Z559⟩,⟨(R u95 Z1392 95),Z5779,(R u95 Z1392 95),(R u95 Z1392 95)⟩,⟨(R u43 Z2244 43),Z6781,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R (R Z2998 u124 124) u126 126),(R Z7563 u64 64),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3376,Z7844,(R u65 Z69 65)⟩,⟨(R Z908 u22 22),(R (R Z4911 u14 14) u78 78),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R Z1677 u94 94),Z6194,(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨(R u49 Z2499 49),Z7027,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R (R Z273 u14 14) u22 22),Z3602,(R (R Z273 u14 14) u22 22),(R (R Z273 u14 14) u22 22)⟩,⟨Z1140,(R (R Z5120 u14 14) u78 78),Z1140,Z1140⟩,⟨(R u109 Z1925 109),Z6404,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z7305 u16 16),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z406,Z3827,Z406,Z406⟩,⟨Z1302,(R Z5363 u84 84),Z1302,Z1302⟩,⟨Z2075,(R Z6662 u104 104),Z2075,Z2075⟩,⟨Z2847,(R Z7417 u104 104),Z2847,Z2847⟩⟩,⟨⟨Z603,(R (R Z4176 u14 14) u78 78),Z603,Z603⟩,⟨Z1425,Z5974,Z1425,Z1425⟩,⟨(R u45 Z2300 45),Z6819,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7646 u104 104),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3436,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u87 Z980 87),Z4992,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1772,(R Z6246 u16 16),Z1772,Z1772⟩,⟨(R u113 Z2520 113),(R Z7089 u104 104),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z309,Z3653,Z309,Z309⟩,⟨(R u87 Z1184 87),(R (R Z5140 u14 14) u78 78),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1969,Z6466,Z1969,Z1969⟩,⟨Z2731,(R (R Z7326 u16 16) u104 104),Z2731,Z2731⟩⟩,⟨⟨(R Z480 u14 14),Z3874,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1322,Z5597,Z1322,Z1322⟩,⟨Z2203,(R Z6708 u64 64),Z2203,Z2203⟩,⟨Z2877,(R Z7468 u104 104),Z2877,Z2877⟩⟩,⟨⟨(R u45 Z634 45),Z4588,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R Z1464 u84 84) u124 124),Z6014,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u109 Z2320 109),(R Z6863 u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u62 (R u30 Z3176 30) 62),Z7679,(R u62 (R u30 Z3176 30) 62),(R u62 (R u30 Z3176 30) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3300,(R Z7755 u104 104),(R u65 Z24 65)⟩,⟨Z811,(R Z4790 u84 84),Z811,Z811⟩,⟨(R u95 (R u87 Z1600 87) 95),Z6086,(R u95 (R u87 Z1600 87) 95),(R u95 (R u87 Z1600 87) 95)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6918 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z180,Z3508,Z180,Z180⟩,⟨Z1007,(R (R (R (R Z5073 u14 14) u22 22) u78 78) u84 84),Z1007,Z1007⟩,⟨Z1841,(R Z6326 u104 104),Z1841,Z1841⟩,⟨(R u113 Z2558 113),(R Z7196 u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z356,Z3718,Z356,Z356⟩,⟨(R (R Z1225 u22 22) u23 23),(R (R Z5166 u14 14) u78 78),(R (R Z1225 u22 22) u23 23),(R (R Z1225 u22 22) u23 23)⟩,⟨Z2020,Z6522,Z2020,Z2020⟩,⟨Z2789,(R (R Z7352 u16 16) u64 64),Z2789,Z2789⟩⟩,⟨⟨(R u43 Z519 43),Z4088,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1360,Z5732,Z1360,Z1360⟩,⟨(R u107 Z2232 107),(R Z6766 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u62 (R u60 Z2947 60) 62),(R Z7525 u104 104),(R u62 (R u60 Z2947 60) 62),(R u62 (R u60 Z2947 60) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3328,Z7825,(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4868,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u95 (R u87 Z1618 87) 95),Z6152,(R u95 (R u87 Z1618 87) 95),(R u95 (R u87 Z1618 87) 95)⟩,⟨Z2480,Z6977,Z2480,Z2480⟩⟩,⟨⟨(R u65 Z226 65),Z3557,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1077,(R (R (R Z5093 u14 14) u22 22) u78 78),Z1077,Z1077⟩,⟨Z1879,Z6376,Z1879,Z1879⟩,⟨Z2626,(R Z7289 u64 64),Z2626,Z2626⟩⟩,⟨⟨Z385,Z3769,Z385,Z385⟩,⟨Z1278,(R Z5202 u84 84),Z1278,Z1278⟩,⟨Z2059,Z6564,Z2059,Z2059⟩,⟨Z2827,(R (R Z7391 u16 16) u64 64),Z2827,Z2827⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4149 u14 14) u78 78),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u95 Z1399 95),Z5819,(R u95 Z1399 95),(R u95 Z1399 95)⟩,⟨(R u60 (R u43 Z2248 43) 60),Z6790,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨(R u60 (R u43 Z3009 43) 60),Z7593,(R u60 (R u43 Z3009 43) 60),(R u60 (R u43 Z3009 43) 60)⟩⟩⟩,⟨⟨⟨Z88,Z3388,(R Z7851 u64 64),Z88⟩,⟨(R Z930 u84 84),(R (R Z4915 u14 14) u78 78),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6214,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2508 113),(R Z7033 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z285,Z3617,Z285,Z285⟩,⟨(R Z1145 u94 94),(R (R Z5126 u14 14) u78 78),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1939,Z6422,Z1939,Z1939⟩,⟨(R u49 Z2682 49),(R Z7309 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3831,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1307,(R Z5374 u84 84),Z1307,Z1307⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6672 u64 64) u104 104),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2856,Z7430,Z2856,Z2856⟩⟩,⟨⟨Z609,Z4224,Z609,Z609⟩,⟨Z1430,Z5982,Z1430,Z1430⟩,⟨(R u45 Z2307 45),Z6825,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3105,Z7650,Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z149,Z3462,Z149,Z149⟩,⟨Z991,Z5013,Z991,Z991⟩,⟨Z1779,(R Z6254 u16 16),Z1779,Z1779⟩,⟨(R u49 Z2525 49),(R Z7112 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u87 Z329 87),Z3671,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u95 (R u87 Z1188 87) 95),(R (R Z5144 u14 14) u78 78),(R u95 (R u87 Z1188 87) 95),(R u95 (R u87 Z1188 87) 95)⟩,⟨Z1986,Z6476,Z1986,Z1986⟩,⟨(R u62 Z2748 62),(R (R Z7331 u16 16) u64 64),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R Z485 u14 14),Z3880,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1327,Z5653,Z1327,Z1327⟩,⟨(R u43 Z2210 43),(R Z6715 u16 16),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R Z2887 u104 104),(R Z7476 u104 104),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u109 Z663 109),Z4741,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u30 Z1474 30),(R Z6028 u64 64),(R u30 Z1474 30),(R u30 Z1474 30)⟩,⟨(R u109 Z2324 109),(R Z6872 u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3211,Z7683,Z3211,Z3211⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3237 u31 31),Z7693,(R u1 Z5 1)⟩,⟨(R (R Z747 u16 16) u31 31),(R (R Z4756 u14 14) u78 78),(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨(R u95 Z1506 95),Z6048,(R u95 Z1506 95),(R u95 Z1506 95)⟩,⟨Z2329,(R Z6880 u64 64),Z2329,Z2329⟩⟩,⟨⟨Z161,Z3488,Z161,Z161⟩,⟨Z996,(R (R Z5060 u14 14) u78 78),Z996,Z996⟩,⟨(R u43 Z1789 43),(R Z6278 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2531 49),(R Z7160 u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u87 Z336 87),Z3682,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u87 Z1193 87),(R (R Z5151 u14 14) u78 78),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R Z1991 u104 104),Z6488,(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨Z2772,(R Z7338 u16 16),Z2772,Z2772⟩⟩,⟨⟨Z500,Z3885,Z500,Z500⟩,⟨Z1342,Z5671,Z1342,Z1342⟩,⟨(R u43 Z2218 43),(R Z6730 u64 64),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R Z2892 u104 104),Z7481,(R Z2892 u104 104),(R Z2892 u104 104)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3315 u124 124),Z7761,(R u65 Z29 65)⟩,⟨Z822,Z4830,Z822,Z822⟩,⟨(R u95 (R u87 Z1607 87) 95),Z6102,(R u95 (R u87 Z1607 87) 95),(R u95 (R u87 Z1607 87) 95)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6926 u16 16) u104 104),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R Z190 u84 84),Z3519,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1015,(R (R (R Z5079 u14 14) u78 78) u84 84),Z1015,Z1015⟩,⟨Z1856,(R Z6346 u64 64),Z1856,Z1856⟩,⟨(R u49 Z2579 49),Z7233,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z365,Z3738,Z365,Z365⟩,⟨(R u87 Z1236 87),(R (R Z5173 u14 14) u78 78),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R Z2047 u104 104),Z6544,(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨(R Z2809 u23 23),(R (R Z7361 u16 16) u64 64),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u107 Z545 107),(R (R (R Z4126 u14 14) u78 78) u84 84),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1384,Z5757,Z1384,Z1384⟩,⟨(R u107 Z2237 107),(R (R Z6773 u16 16) u104 104),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u62 Z2965 62),(R Z7553 u104 104),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3352,(R (R Z7836 u64 64) u104 104),(R u65 Z62 65)⟩,⟨Z883,Z4885,Z883,Z883⟩,⟨(R u95 Z1656 95),Z6174,(R u95 Z1656 95),(R u95 Z1656 95)⟩,⟨(R Z2486 u104 104),Z6996,(R Z2486 u104 104),(R Z2486 u104 104)⟩⟩,⟨⟨(R u65 Z239 65),Z3574,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1125,(R (R (R Z5098 u14 14) u22 22) u78 78),Z1125,Z1125⟩,⟨Z1887,Z6388,Z1887,Z1887⟩,⟨(R u60 Z2648 60),(R Z7296 u16 16),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z396,Z3811,Z396,Z396⟩,⟨Z1286,(R Z5341 u84 84),Z1286,Z1286⟩,⟨Z2064,Z6638,Z2064,Z2064⟩,⟨(R u87 Z2833 87),(R (R Z7397 u16 16) u64 64),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z592,(R (R Z4156 u14 14) u78 78),Z592,Z592⟩,⟨(R u60 Z1417 60),Z5956,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u107 Z2269 107),Z6801,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u107 Z3042 107),(R Z7619 u104 104),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3415,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z936,(R Z4940 u84 84),Z936,Z936⟩,⟨Z1754,(R Z6230 u64 64),Z1754,Z1754⟩,⟨(R u113 Z2513 113),(R Z7056 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3635,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u87 Z1177 87),(R (R Z5131 u14 14) u78 78),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1956,Z6438,Z1956,Z1956⟩,⟨(R u113 Z2712 113),(R Z7316 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3860,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u30 Z1314 30),(R Z5404 u84 84),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2176,Z6684,Z2176,Z2176⟩,⟨(R Z2866 u64 64),Z7442,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z614,Z4476,Z614,Z614⟩,⟨Z1440,Z5992,Z1440,Z1440⟩,⟨(R u45 Z2312 45),Z6841,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 Z3143 109),(R Z7672 u64 64),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3242,(R Z7726 u64 64),(R u1 Z12 1)⟩,⟨(R u95 Z753 95),(R (R Z4760 u14 14) u78 78),(R u95 Z753 95),(R u95 Z753 95)⟩,⟨(R Z1517 u94 94),Z6058,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2334 45),Z6889,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z165,Z3495,Z165,Z165⟩,⟨Z1000,(R (R Z5064 u14 14) u78 78),Z1000,Z1000⟩,⟨(R u107 Z1819 107),Z6294,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2551 113),(R Z7174 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u87 Z343 87),Z3688,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1218,(R (R Z5157 u14 14) u78 78),Z1218,Z1218⟩,⟨(R Z1995 u104 104),Z6494,(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨(R Z2781 u126 126),(R (R Z7342 u16 16) u64 64),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z3979 u14 14) u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1349,Z5711,Z1349,Z1349⟩,⟨(R u43 Z2224 43),(R Z6742 u104 104),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u113 Z2924 113),(R Z7485 u64 64),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3319,(R Z7767 u64 64),(R u65 Z34 65)⟩,⟨(R Z826 u78 78),Z4853,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u95 Z1611 95),Z6116,(R u95 Z1611 95),(R u95 Z1611 95)⟩,⟨(R Z2456 u64 64),Z6941,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z194,Z3525,Z194,Z194⟩,⟨(R (R Z1065 u22 22) u23 23),(R (R (R Z5083 u14 14) u78 78) u84 84),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1862,Z6354,Z1862,Z1862⟩,⟨(R u113 Z2604 113),(R Z7247 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3759,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1243,(R (R Z5182 u14 14) u78 78),Z1243,Z1243⟩,⟨Z2052,Z6550,Z2052,Z2052⟩,⟨Z2815,(R (R Z7384 u16 16) u104 104),Z2815,Z2815⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4141 u14 14) u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1389,Z5769,Z1389,Z1389⟩,⟨(R u107 Z2241 107),(R Z6777 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R Z2994 u124 124) u126 126),Z7557,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3372,(R (R Z7841 u64 64) u104 104),(R u65 Z66 65)⟩,⟨(R Z905 u22 22),(R (R Z4908 u14 14) u78 78),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R u95 Z1661 95),Z6186,(R u95 Z1661 95),(R u95 Z1661 95)⟩,⟨(R u49 Z2493 49),(R Z7022 u104 104),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R Z270 u22 22),Z3585,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1133,(R (R Z5117 u14 14) u78 78),Z1133,Z1133⟩,⟨(R u45 Z1892 45),(R Z6398 u64 64),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2675 u124 124),(R Z7302 u16 16),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z403 u104 104),Z3818,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨Z1296,(R Z5352 u84 84),Z1296,Z1296⟩,⟨Z2068,(R Z6654 u104 104),Z2068,Z2068⟩,⟨Z2843,Z7406,Z2843,Z2843⟩⟩,⟨⟨Z597,(R (R Z4168 u14 14) u78 78),Z597,Z597⟩,⟨Z1421,(R Z5968 u16 16),Z1421,Z1421⟩,⟨(R u107 Z2275 107),Z6811,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u60 Z3067 60),(R Z7626 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3432,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z960,(R Z4961 u22 22),Z960,Z960⟩,⟨Z1769,(R Z6240 u16 16),Z1769,Z1769⟩,⟨(R u113 Z2517 113),(R Z7063 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3644,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u87 Z1181 87),(R (R Z5137 u14 14) u78 78),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1965,Z6452,Z1965,Z1965⟩,⟨(R u113 Z2719 113),(R Z7320 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z469,Z3864,Z469,Z469⟩,⟨(R u30 Z1319 30),(R Z5484 u22 22),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2199,Z6694,Z2199,Z2199⟩,⟨Z2871,Z7449,Z2871,Z2871⟩⟩,⟨⟨Z618,Z4533,Z618,Z618⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z6007 u104 104),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u109 Z2316 109),Z6845,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 Z3151 109),(R Z7676 u104 104),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3258,Z7750,(R u65 Z21 65)⟩,⟨Z808,(R (R Z4767 u14 14) u78 78),Z808,Z808⟩,⟨(R u62 (R u30 Z1532 30) 62),(R Z6078 u104 104),(R u62 (R u30 Z1532 30) 62),(R u62 (R u30 Z1532 30) 62)⟩,⟨(R u109 Z2357 109),Z6898,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z174,Z3501,Z174,Z174⟩,⟨Z1004,(R (R Z5068 u14 14) u78 78),Z1004,Z1004⟩,⟨Z1837,Z6306,Z1837,Z1837⟩,⟨(R u113 Z2555 113),(R (R Z7187 u16 16) u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z348,Z3712,Z348,Z348⟩,⟨(R (R Z1222 u22 22) u23 23),(R (R Z5161 u14 14) u78 78),(R (R Z1222 u22 22) u23 23),(R (R Z1222 u22 22) u23 23)⟩,⟨Z2015,Z6514,Z2015,Z2015⟩,⟨(R Z2785 u126 126),(R Z7349 u16 16),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4052 u14 14) u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1356 u94 94),Z5719,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u107 Z2228 107),(R Z6758 u104 104),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u113 Z2937 113),Z7507,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3323,(R Z7821 u104 104),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4861,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u95 (R u87 Z1615 87) 95),Z6130,(R u95 (R u87 Z1615 87) 95),(R u95 (R u87 Z1615 87) 95)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6966,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u1 Z206 1),Z3550,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1071 87),(R (R (R Z5090 u14 14) u22 22) u78 78),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1873,Z6362,Z1873,Z1873⟩,⟨(R u113 Z2614 113),(R (R Z7282 u64 64) u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z381,Z3763,Z381,Z381⟩,⟨Z1255,(R Z5195 u84 84),Z1255,Z1255⟩,⟨Z2056,Z6558,Z2056,Z2056⟩,⟨Z2821,(R Z7388 u16 16),Z2821,Z2821⟩⟩,⟨⟨Z565,(R (R Z4145 u14 14) u78 78),Z565,Z565⟩,⟨(R u95 Z1393 95),Z5789,(R u95 Z1393 95),(R u95 Z1393 95)⟩,⟨(R u60 (R u43 Z2245 43) 60),Z6783,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨Z2999,Z7568,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3378,(R Z7845 u64 64),(R u65 Z70 65)⟩,⟨Z926,(R (R Z4912 u14 14) u78 78),Z926,Z926⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6196,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2505 49),Z7028,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z276,Z3613,Z276,Z276⟩,⟨(R Z1142 u94 94),(R (R Z5121 u14 14) u78 78),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u109 Z1930 109),Z6406,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R (R Z2679 u84 84) u124 124),(R (R Z7306 u16 16) u64 64),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R u1 Z411 1),Z3828,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1304,(R Z5364 u84 84),Z1304,Z1304⟩,⟨Z2102,(R Z6666 u104 104),Z2102,Z2102⟩,⟨Z2850,Z7424,Z2850,Z2850⟩⟩,⟨⟨Z605,(R (R Z4188 u14 14) u78 78),Z605,Z605⟩,⟨(R u60 Z1426 60),Z5976,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2301 45),Z6822,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u60 Z3076 60),Z7647,(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3437,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u87 Z981 87),Z5002,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1774,(R Z6248 u16 16),Z1774,Z1774⟩,⟨(R u113 Z2521 113),(R Z7094 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z321 u23 23),Z3654,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u95 (R u87 Z1185 87) 95),(R (R Z5141 u14 14) u78 78),(R u95 (R u87 Z1185 87) 95),(R u95 (R u87 Z1185 87) 95)⟩,⟨Z1975,Z6468,Z1975,Z1975⟩,⟨Z2734,(R Z7327 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R Z482 u14 14),Z3875,(R Z482 u14 14),(R Z482 u14 14)⟩,⟨(R u30 Z1324 30),Z5611,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2204,(R Z6710 u64 64),Z2204,Z2204⟩,⟨Z2879,Z7469,Z2879,Z2879⟩⟩,⟨⟨(R u109 Z657 109),Z4592,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R Z1465 u84 84) u124 124),Z6018,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u109 Z2321 109),(R Z6869 u104 104),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u62 (R u30 Z3177 30) 62),Z7680,(R u62 (R u30 Z3177 30) 62),(R u62 (R u30 Z3177 30) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3310,(R Z7756 u104 104),(R u65 Z25 65)⟩,⟨Z812,(R Z4792 u84 84),Z812,Z812⟩,⟨(R u95 Z1602 95),Z6090,(R u95 Z1602 95),(R u95 Z1602 95)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6919 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z182,Z3510,Z182,Z182⟩,⟨Z1008,(R (R (R Z5075 u14 14) u78 78) u84 84),Z1008,Z1008⟩,⟨Z1847,Z6330,Z1847,Z1847⟩,⟨Z2575,Z7197,Z2575,Z2575⟩⟩,⟨⟨Z357,Z3719,Z357,Z357⟩,⟨(R Z1227 u22 22),(R (R Z5167 u14 14) u78 78),(R Z1227 u22 22),(R Z1227 u22 22)⟩,⟨Z2022,Z6526,Z2022,Z2022⟩,⟨Z2792,(R (R Z7356 u16 16) u104 104),Z2792,Z2792⟩⟩,⟨⟨(R u43 Z521 43),Z4096,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1362,Z5734,Z1362,Z1362⟩,⟨(R u107 Z2233 107),(R Z6767 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u62 (R u60 Z2957 60) 62),Z7526,(R u62 (R u60 Z2957 60) 62),(R u62 (R u60 Z2957 60) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3331,(R Z7832 u64 64),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4869,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u95 Z1621 95),Z6154,(R u95 Z1621 95),(R u95 Z1621 95)⟩,⟨(R Z2482 u104 104),(R Z6981 u64 64),(R Z2482 u104 104),(R Z2482 u104 104)⟩⟩,⟨⟨(R u65 Z227 65),Z3559,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1083 87),(R (R (R Z5094 u14 14) u22 22) u78 78),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1883,(R Z6378 u104 104),Z1883,Z1883⟩,⟨Z2628,(R Z7292 u64 64),Z2628,Z2628⟩⟩,⟨⟨Z387,Z3774,Z387,Z387⟩,⟨Z1279,(R (R Z5316 u22 22) u84 84),Z1279,Z1279⟩,⟨Z2060,(R Z6566 u64 64),Z2060,Z2060⟩,⟨(R u87 Z2828 87),(R Z7392 u16 16),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4150 u14 14) u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u95 Z1403 95),Z5838,(R u95 Z1403 95),(R u95 Z1403 95)⟩,⟨(R u43 Z2249 43),(R Z6792 u64 64),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u43 Z3016 43),(R Z7596 u64 64),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3390,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z931 u84 84),(R (R Z4916 u14 14) u78 78),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6216,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2509 113),(R Z7036 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z286,Z3618,Z286,Z286⟩,⟨(R Z1146 u94 94),(R (R Z5127 u14 14) u78 78),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1943,(R Z6426 u104 104),Z1943,Z1943⟩,⟨(R u49 Z2688 49),(R Z7310 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3832,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u30 Z1308 30),(R Z5376 u84 84),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6674,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2859,Z7432,Z2859,Z2859⟩⟩,⟨⟨Z610,Z4232,Z610,Z610⟩,⟨(R u60 Z1431 60),Z5984,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2308 45),Z6827,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u62 (R u45 Z3108 45) 62),(R Z7651 u64 64),(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩⟩,⟨⟨⟨Z157,Z3463,Z157,Z157⟩,⟨Z992,Z5023,Z992,Z992⟩,⟨Z1780,(R Z6256 u16 16),Z1780,Z1780⟩,⟨(R u49 Z2526 49),(R Z7117 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u87 Z332 87),Z3672,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u95 (R u87 Z1189 87) 95),(R (R Z5147 u14 14) u78 78),(R u95 (R u87 Z1189 87) 95),(R u95 (R u87 Z1189 87) 95)⟩,⟨Z1987,Z6478,Z1987,Z1987⟩,⟨(R u62 Z2751 62),(R Z7332 u16 16),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z488,Z3881,Z488,Z488⟩,⟨Z1335,Z5655,Z1335,Z1335⟩,⟨(R u43 Z2212 43),Z6719,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2888,(R Z7477 u104 104),Z2888,Z2888⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4751 u14 14) u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u30 Z1475 30),Z6034,(R u30 Z1475 30),(R u30 Z1475 30)⟩,⟨(R u109 Z2325 109),(R (R Z6873 u64 64) u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3232 u64 64),(R Z7684 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3238,Z7695,(R u1 Z7 1)⟩,⟨(R (R Z748 u16 16) u31 31),(R (R Z4757 u14 14) u78 78),(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨(R u95 Z1507 95),Z6050,(R u95 Z1507 95),(R u95 Z1507 95)⟩,⟨(R u45 Z2330 45),(R Z6883 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z162,Z3489,Z162,Z162⟩,⟨Z997,(R (R Z5061 u14 14) u78 78),Z997,Z997⟩,⟨Z1807,(R Z6282 u16 16),Z1807,Z1807⟩,⟨(R u49 Z2532 49),(R (R Z7162 u64 64) u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u87 Z340 87),Z3683,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u95 (R u87 Z1194 87) 95),(R (R Z5152 u14 14) u78 78),(R u95 (R u87 Z1194 87) 95),(R u95 (R u87 Z1194 87) 95)⟩,⟨(R Z1992 u104 104),(R Z6489 u64 64),(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨Z2773,(R Z7339 u16 16),Z2773,Z2773⟩⟩,⟨⟨Z501,Z3886,Z501,Z501⟩,⟨Z1343,Z5697,Z1343,Z1343⟩,⟨(R u43 Z2219 43),(R Z6732 u16 16),(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨Z2893,(R Z7482 u64 64),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3316 u124 124) u126 126),(R Z7762 u64 64),(R u65 Z30 65)⟩,⟨Z823,Z4849,Z823,Z823⟩,⟨(R u95 Z1608 95),(R Z6106 u16 16),(R u95 Z1608 95),(R u95 Z1608 95)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6927 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R Z191 u84 84),Z3521,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1042,(R (R (R Z5080 u14 14) u78 78) u84 84),Z1042,Z1042⟩,⟨Z1858,(R Z6348 u64 64),Z1858,Z1858⟩,⟨(R u49 Z2588 49),Z7234,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z366,Z3739,Z366,Z366⟩,⟨(R u87 Z1237 87),(R (R Z5177 u14 14) u78 78),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨Z2048,(R Z6545 u104 104),Z2048,Z2048⟩,⟨(R Z2810 u23 23),(R (R Z7377 u16 16) u104 104),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u107 Z547 107),(R (R (R Z4128 u14 14) u78 78) u84 84),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1385 u31 31),Z5761,(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨(R u107 Z2238 107),(R Z6774 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2982,(R Z7554 u104 104),Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3353,(R Z7837 u104 104),(R u65 Z63 65)⟩,⟨Z898,(R (R Z4904 u14 14) u78 78),Z898,Z898⟩,⟨(R u95 Z1657 95),Z6178,(R u95 Z1657 95),(R u95 Z1657 95)⟩,⟨(R u49 Z2490 49),Z6997,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z244,Z3575,Z244,Z244⟩,⟨Z1127,(R (R (R Z5101 u14 14) u22 22) u78 78),Z1127,Z1127⟩,⟨(R Z1888 u104 104),Z6390,(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨Z2651,(R Z7297 u16 16),Z2651,Z2651⟩⟩,⟨⟨Z400,Z3813,Z400,Z400⟩,⟨Z1287,(R Z5342 u84 84),Z1287,Z1287⟩,⟨Z2065,Z6646,Z2065,Z2065⟩,⟨Z2834,Z7399,Z2834,Z2834⟩⟩,⟨⟨Z593,(R (R Z4160 u14 14) u78 78),Z593,Z593⟩,⟨Z1418,Z5958,Z1418,Z1418⟩,⟨(R u107 Z2270 107),Z6803,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u107 Z3044 107),(R Z7621 u104 104),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3417,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z957 u23 23),(R Z4941 u84 84),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1755,(R Z6232 u64 64),Z1755,Z1755⟩,⟨(R u113 Z2514 113),(R Z7057 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z296,Z3637,Z296,Z296⟩,⟨(R u87 Z1178 87),(R (R Z5132 u14 14) u78 78),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1959,Z6442,Z1959,Z1959⟩,⟨(R u113 Z2713 113),(R Z7317 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z455,Z3861,Z455,Z455⟩,⟨Z1316,(R Z5435 u22 22),Z1316,Z1316⟩,⟨Z2177,(R Z6686 u64 64),Z2177,Z2177⟩,⟨Z2867,(R Z7443 u64 64),Z2867,Z2867⟩⟩,⟨⟨Z615,Z4493,Z615,Z615⟩,⟨Z1442,Z6002,Z1442,Z1442⟩,⟨(R u109 Z2313 109),(R Z6842 u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 Z3145 109),(R Z7673 u104 104),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u95 Z3244 95),Z7728,(R u1 Z18 1)⟩,⟨(R u95 Z756 95),(R (R Z4762 u14 14) u78 78),(R u95 Z756 95),(R u95 Z756 95)⟩,⟨(R u30 Z1520 30),Z6062,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6891,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨Z166,Z3496,Z166,Z166⟩,⟨Z1001,(R (R Z5065 u14 14) u78 78),Z1001,Z1001⟩,⟨(R u107 Z1827 107),Z6296,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2552 113),(R Z7176 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z344,Z3694,Z344,Z344⟩,⟨Z1219,(R (R Z5158 u14 14) u78 78),Z1219,Z1219⟩,⟨Z1996,Z6496,Z1996,Z1996⟩,⟨(R Z2782 u126 126),(R Z7343 u16 16),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z3980 u14 14) u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1353,Z5712,Z1353,Z1353⟩,⟨(R u43 Z2225 43),(R Z6747 u64 64),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u113 Z2928 113),(R Z7488 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨Z35,Z3320,(R Z7768 u64 64),Z35⟩,⟨(R Z827 u78 78),Z4855,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u95 (R u87 Z1612 87) 95),Z6118,(R u95 (R u87 Z1612 87) 95),(R u95 (R u87 Z1612 87) 95)⟩,⟨(R Z2457 u16 16),(R Z6953 u104 104),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u1 Z195 1),Z3545,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1067 u22 22),(R (R (R Z5084 u14 14) u78 78) u84 84),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1863,Z6356,Z1863,Z1863⟩,⟨(R u113 Z2605 113),(R Z7251 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3760,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1247,(R (R Z5183 u14 14) u78 78),Z1247,Z1247⟩,⟨Z2053,Z6552,Z2053,Z2053⟩,⟨(R u87 Z2817 87),(R (R Z7385 u16 16) u104 104),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4142 u14 14) u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1390,Z5770,Z1390,Z1390⟩,⟨Z2242,(R (R Z6778 u16 16) u64 64),Z2242,Z2242⟩,⟨(R (R Z2995 u124 124) u126 126),Z7558,(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3373,(R (R Z7842 u64 64) u104 104),(R u65 Z67 65)⟩,⟨(R Z906 u22 22),(R (R Z4909 u14 14) u78 78),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1668,Z6188,Z1668,Z1668⟩,⟨(R u49 Z2495 49),(R Z7024 u104 104),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R (R Z271 u14 14) u22 22),Z3598,(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨Z1134,(R (R Z5118 u14 14) u78 78),Z1134,Z1134⟩,⟨(R u109 Z1918 109),(R Z6400 u64 64),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z7303 u16 16),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R Z404 u104 104),Z3823,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨Z1299,(R Z5353 u84 84),Z1299,Z1299⟩,⟨Z2069,(R Z6655 u104 104),Z2069,Z2069⟩,⟨Z2844,Z7408,Z2844,Z2844⟩⟩,⟨⟨Z599,(R (R Z4170 u14 14) u78 78),Z599,Z599⟩,⟨(R u60 Z1422 60),Z5970,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u107 Z2277 107),(R Z6812 u104 104),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7637 u104 104),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3433,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z962 u23 23),Z4981,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1770,(R Z6242 u16 16),Z1770,Z1770⟩,⟨(R u113 Z2518 113),(R (R Z7067 u16 16) u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z300,Z3649,Z300,Z300⟩,⟨(R u95 (R u87 Z1182 87) 95),(R (R Z5138 u14 14) u78 78),(R u95 (R u87 Z1182 87) 95),(R u95 (R u87 Z1182 87) 95)⟩,⟨Z1966,Z6454,Z1966,Z1966⟩,⟨(R u113 Z2720 113),(R Z7321 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z474,Z3866,Z474,Z474⟩,⟨(R u30 Z1320 30),(R Z5494 u22 22),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨Z2201,(R Z6700 u64 64),Z2201,Z2201⟩,⟨Z2873,Z7451,Z2873,Z2873⟩⟩,⟨⟨(R u45 Z631 45),Z4568,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R Z1462 u124 124),(R Z6008 u104 104),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2317 109),Z6846,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3153 u126 126),(R (R Z7677 u64 64) u104 104),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3298,(R Z7753 u64 64),(R u65 Z22 65)⟩,⟨Z809,(R Z4787 u84 84),Z809,Z809⟩,⟨(R u30 (R (R Z1540 u14 14) u22 22) 30),Z6082,(R u30 (R (R Z1540 u14 14) u22 22) 30),(R u30 (R (R Z1540 u14 14) u22 22) 30)⟩,⟨(R u109 Z2360 109),(R Z6900 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z176,Z3505,Z176,Z176⟩,⟨Z1005,(R (R Z5069 u14 14) u78 78),Z1005,Z1005⟩,⟨Z1838,Z6312,Z1838,Z1838⟩,⟨(R u113 Z2556 113),Z7191,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z353,Z3713,Z353,Z353⟩,⟨(R (R Z1223 u22 22) u23 23),(R (R Z5164 u14 14) u78 78),(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨Z2017,Z6516,Z2017,Z2017⟩,⟨(R Z2786 u126 126),(R Z7350 u16 16),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z512,Z4056,Z512,Z512⟩,⟨(R Z1358 u94 94),Z5721,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u107 Z2229 107),(R Z6764 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2942,Z7510,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3324,(R (R Z7822 u64 64) u104 104),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4863,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u95 (R u87 Z1616 87) 95),Z6132,(R u95 (R u87 Z1616 87) 95),(R u95 (R u87 Z1616 87) 95)⟩,⟨Z2474,Z6972,Z2474,Z2474⟩⟩,⟨⟨(R u65 Z221 65),Z3553,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1072 87),(R (R (R Z5091 u14 14) u22 22) u78 78),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1877,Z6364,Z1877,Z1877⟩,⟨(R u113 Z2616 113),Z7285,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z382,Z3764,Z382,Z382⟩,⟨Z1275,(R Z5198 u84 84),Z1275,Z1275⟩,⟨Z2057,Z6560,Z2057,Z2057⟩,⟨(R u87 Z2822 87),(R Z7389 u16 16),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z568,(R (R Z4146 u14 14) u78 78),Z568,Z568⟩,⟨Z1394,Z5792,Z1394,Z1394⟩,⟨(R u43 Z2246 43),(R Z6787 u104 104),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u60 (R u43 Z3005 43) 60),(R Z7572 u104 104),(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3380,(R Z7847 u64 64),(R u65 Z71 65)⟩,⟨Z927,(R (R Z4913 u14 14) u78 78),Z927,Z927⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6206,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2506 113),Z7029,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z277,Z3614,Z277,Z277⟩,⟨(R Z1143 u94 94),(R (R Z5122 u14 14) u78 78),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u109 Z1931 109),Z6410,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R (R Z2680 u84 84) u124 124),(R Z7307 u16 16),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R u1 Z414 1),Z3829,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1305,(R Z5367 u84 84),Z1305,Z1305⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6669 u64 64) u104 104),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2852,(R Z7428 u104 104),Z2852,Z2852⟩⟩,⟨⟨Z607,Z4214,Z607,Z607⟩,⟨(R u60 Z1428 60),Z5978,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2304 45),(R Z6823 u104 104),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R (R u60 Z3077 60) u64 64),Z7648,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨Z139,Z3439,Z139,Z139⟩,⟨(R Z986 u84 84),Z5007,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1775,(R Z6250 u16 16),Z1775,Z1775⟩,⟨Z2522,(R Z7101 u104 104),Z2522,Z2522⟩⟩,⟨⟨(R Z323 u23 23),Z3656,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u87 Z1186 87),(R (R Z5142 u14 14) u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1976,(R Z6470 u104 104),Z1976,Z1976⟩,⟨(R u62 Z2736 62),(R Z7328 u16 16),(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨Z483,Z3876,Z483,Z483⟩,⟨(R u30 Z1325 30),Z5638,(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2205,(R Z6712 u64 64),Z2205,Z2205⟩,⟨Z2881,(R Z7474 u104 104),Z2881,Z2881⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4733 u14 14) u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1466,Z6022,Z1466,Z1466⟩,⟨(R u109 Z2322 109),(R Z6870 u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u62 (R u30 Z3178 30) 62),(R Z7681 u64 64),(R u62 (R u30 Z3178 30) 62),(R u62 (R u30 Z3178 30) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3311 u124 124) u126 126),(R Z7757 u104 104),(R u65 Z26 65)⟩,⟨Z813,(R Z4794 u84 84),Z813,Z813⟩,⟨(R u95 (R u87 Z1603 87) 95),Z6094,(R u95 (R u87 Z1603 87) 95),(R u95 (R u87 Z1603 87) 95)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6920 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z185,Z3512,Z185,Z185⟩,⟨Z1009,(R (R (R Z5076 u14 14) u78 78) u84 84),Z1009,Z1009⟩,⟨Z1849,Z6332,Z1849,Z1849⟩,⟨(R u49 Z2576 49),Z7200,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z359,Z3722,Z359,Z359⟩,⟨(R u87 Z1229 87),(R (R Z5168 u14 14) u78 78),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R Z2043 u104 104),(R Z6530 u64 64),(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨Z2795,(R Z7357 u16 16),Z2795,Z2795⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4122 u14 14) u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1381 u31 31),Z5738,(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨(R u107 Z2234 107),(R Z6768 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u62 (R u60 Z2958 60) 62),(R Z7530 u64 64),(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3337,(R Z7833 u104 104),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4872,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1625,Z6158,Z1625,Z1625⟩,⟨(R Z2483 u104 104),Z6987,(R Z2483 u104 104),(R Z2483 u104 104)⟩⟩,⟨⟨(R u65 Z232 65),Z3560,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1093,(R (R (R Z5095 u14 14) u22 22) u78 78),Z1093,Z1093⟩,⟨(R Z1884 u104 104),Z6382,(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨(R u60 Z2645 60),(R Z7293 u16 16),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z390,Z3799,Z390,Z390⟩,⟨Z1281,(R (R Z5317 u22 22) u84 84),Z1281,Z1281⟩,⟨Z2061,(R Z6568 u64 64),Z2061,Z2061⟩,⟨Z2830,(R (R Z7394 u16 16) u64 64),Z2830,Z2830⟩⟩,⟨⟨Z589,(R (R Z4151 u14 14) u78 78),Z589,Z589⟩,⟨Z1410,Z5903,Z1410,Z1410⟩,⟨(R u60 (R u43 Z2250 43) 60),Z6794,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨(R u43 Z3018 43),(R Z7612 u104 104),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3394,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z932 u84 84),(R (R Z4917 u14 14) u78 78),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1731,Z6218,Z1731,Z1731⟩,⟨(R u113 Z2510 113),(R Z7053 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z289,Z3619,Z289,Z289⟩,⟨(R Z1147 u94 94),(R (R Z5128 u14 14) u78 78),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1949,Z6430,Z1949,Z1949⟩,⟨(R u49 Z2694 49),(R Z7313 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3854,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1310,(R Z5378 u84 84),Z1310,Z1310⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6676,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2861 u64 64),(R Z7433 u64 64),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z611,(R Z4270 u84 84),Z611,Z611⟩,⟨(R u60 Z1432 60),Z5986,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2309 45),(R Z6828 u64 64),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u62 (R u45 Z3111 45) 62),(R Z7667 u104 104),(R u62 (R u45 Z3111 45) 62),(R u62 (R u45 Z3111 45) 62)⟩⟩⟩,⟨⟨⟨Z158,Z3464,Z158,Z158⟩,⟨Z993,Z5042,Z993,Z993⟩,⟨Z1781,(R (R Z6270 u16 16) u104 104),Z1781,Z1781⟩,⟨(R u49 Z2528 49),(R Z7131 u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z333,Z3674,Z333,Z333⟩,⟨(R u87 Z1190 87),(R (R Z5148 u14 14) u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1988,Z6482,Z1988,Z1988⟩,⟨(R Z2757 u22 22),(R Z7333 u16 16),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨Z489,Z3882,Z489,Z489⟩,⟨Z1336,Z5658,Z1336,Z1336⟩,⟨(R u43 Z2213 43),Z6721,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2889 u104 104),(R (R Z7478 u64 64) u104 104),(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨(R Z665 u78 78),(R (R (R Z4752 u14 14) u78 78) u84 84),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u95 Z1503 95),(R Z6038 u16 16),(R u95 Z1503 95),(R u95 Z1503 95)⟩,⟨(R u109 Z2326 109),Z6874,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3234 u31 31) u64 64),(R Z7686 u64 64),(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38020 ok38020)
