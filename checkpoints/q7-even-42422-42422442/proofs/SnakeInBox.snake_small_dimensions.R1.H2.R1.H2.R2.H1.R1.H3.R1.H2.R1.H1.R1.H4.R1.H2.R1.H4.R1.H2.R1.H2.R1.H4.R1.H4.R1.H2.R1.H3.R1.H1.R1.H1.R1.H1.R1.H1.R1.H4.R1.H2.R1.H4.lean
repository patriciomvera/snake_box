import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s22566 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7600878297068635340824) (lf 57349) (lf 57349)) (node (lf 1107989974220161190) (lf 9150593972437638709312) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1810645) (lf 1044931877552980016) (lf 1810645) (lf 1810645)) (lf 3293449)) (node (node (lf 14027202721) (lf 1116998268757737500) (lf 14027202721) (lf 14027202721)) (node (lf 106115691421873) (lf 14161526846) (lf 106115691421873) (lf 106115691421873)) (lf 16040911047) (lf 3359067)) (node (node (lf 105014166282395) (lf 11274649640) (lf 105014166282395) (lf 105014166282395)) (node (lf 100948774286038799349235726) (lf 8707655917696434176020) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 1144046262788374758) (lf 116553870237724)) (node (node (lf 92919941079177) (lf 123157516910646) (lf 92919941079177) (lf 92919941079177)) (node (lf 1777875) (lf 765702100364902436) (lf 1777875) (lf 1777875)) (lf 17114783987) (lf 1144021520621748288))) (node (node (node (lf 1006706695) (lf 9371900836136794882072) (lf 1006706695) (lf 1006706695)) (node (lf 3825541145) (lf 9371954912317672259668) (lf 3825541145) (lf 3825541145)) (node (lf 1585320401457315920) (lf 8707908134668730171440) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3490079)) (node (node (lf 1237015) (lf 1144052852273938460) (lf 1237015) (lf 1237015)) (node (lf 125908377215173) (lf 936836692550746120) (lf 125908377215173) (lf 125908377215173)) (lf 136904835915977) (lf 3244397)) (node (node (lf 303139) (lf 7379562412976084877352) (lf 303139) (lf 303139)) (node (lf 1513271053890756680) (lf 747687708834709540) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 13577312605488242360368) (lf 1134996726899245086)) (node (node (lf 1342130966025822242) (lf 138551887888456) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 8120901717) (lf 97867541135396) (lf 8120901717) (lf 8120901717)) (lf 136905708437736) (lf 1144037461594194016))) (node (node (node (lf 10268778631) (lf 954849988058529820) (lf 10268778631) (lf 10268778631)) (node (lf 12819259563) (lf 1004399483054063624) (lf 12819259563) (lf 12819259563)) (node (lf 1925351) (lf 13959299128) (lf 1925351) (lf 1925351)) (lf 3178801)) (node (node (lf 10330428896601853558792) (lf 116558836432926) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 44535120437257) (lf 1044909887320424456) (lf 44535120437257) (lf 44535120437257)) (lf 9150666052578913616040) (lf 3219847)) (node (node (lf 10847144912192706764834) (lf 9298275998224501112872) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 15101206729) (lf 1044928582776586282) (lf 15101206729) (lf 15101206729)) (lf 16846332147) (lf 14228676692)) (node (node (lf 1369155863667154984) (lf 138554572243056) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 14564270233) (lf 127554355527716) (lf 14564270233) (lf 14564270233)) (lf 2072701) (lf 711652306961285144))) (node (node (node (lf 1319055) (lf 12214255644) (lf 1319055) (lf 1319055)) (node (lf 12953575583) (lf 1044957720103157796) (lf 12953575583) (lf 12953575583)) (node (lf 16443580645) (lf 130854635290686) (lf 16443580645) (lf 16443580645)) (lf 3195205)) (node (node (lf 2080595987) (lf 9298023791147809767454) (lf 2080595987) (lf 2080595987)) (node (lf 1695947) (lf 103364831641620) (lf 1695947) (lf 1695947)) (lf 139104396091627) (lf 878307490654584856)) (node (node (lf 26940786663433) (lf 1144014369366392876) (lf 26940786663433) (lf 26940786663433)) (node (lf 134704470204565) (lf 1540256) (lf 134704470204565) (lf 134704470204565)) (lf 139104664461525) (lf 1008913531129298998)) (node (node (lf 3825508373) (lf 9371954895824997842998) (lf 3825508373) (lf 3825508373)) (node (lf 1826971) (lf 9002803834970951778346) (lf 1826971) (lf 1826971)) (lf 14093884496544902398014) (lf 927825091356885016)))) (node (node (node (node (lf 1204359) (lf 9371765728147973521432) (lf 1204359) (lf 1204359)) (node (lf 9076653868811560468630) (lf 9298239982621621616704) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778319) (lf 936852088397889584) (lf 778319) (lf 778319)) (lf 3408153)) (node (node (lf 10403094675) (lf 1144024264971190300) (lf 10403094675) (lf 10403094675)) (node (lf 869299194305052832) (lf 14966980688) (lf 869299194305052832) (lf 869299194305052832)) (lf 1908841) (lf 3440993)) (node (node (lf 8191210140627843072142) (lf 123156577386536) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 131405666967695) (lf 9002812830075578630164) (lf 131405666967695) (lf 131405666967695)) (lf 1144045712696983758) (lf 138551552344092)) (node (node (lf 128104447402121) (lf 139650191573046) (lf 128104447402121) (lf 128104447402121)) (node (lf 1777815) (lf 93469494558756) (lf 1777815) (lf 1777815)) (lf 16577781943) (lf 1144024267454660680))) (node (node (node (lf 10134560903) (lf 9371954879332323426328) (lf 10134560903) (lf 10134560903)) (node (lf 66524816023593) (lf 9298276022413756923988) (lf 66524816023593) (lf 66524816023593)) (node (lf 1013431976714764448) (lf 9003074054247129382960) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3227941)) (node (node (lf 10268893331) (lf 7822176178857304195102) (lf 10268893331) (lf 10268893331)) (node (lf 5302198343) (lf 8781388844198808289288) (lf 5302198343) (lf 5302198343)) (lf 132506789388457) (lf 3342703)) (node (node (lf 1368227) (lf 9150485872852442087464) (lf 1368227) (lf 1368227)) (node (lf 1712335) (lf 103365100175396) (lf 1712335) (lf 1712335)) (lf 132507192074417) (lf 11275624488)) (node (node (lf 26941055131685) (lf 136353267253326) (lf 26941055131685) (lf 26941055131685)) (node (lf 6510288921) (lf 1062939679261130788) (lf 6510288921) (lf 6510288921)) (lf 136905574121688) (lf 1135043458626453624))) (node (node (node (lf 13490135177) (lf 1144001175226662940) (lf 13490135177) (lf 13490135177)) (node (lf 1126004373065187498) (lf 14161182740) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1925315) (lf 16375513144) (lf 1925315) (lf 1925315)) (lf 3391797)) (node (node (lf 10330573028832560988168) (lf 138549069316126) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 99135164195684672269221896) (lf 1044938476770623496) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 16040960235) (lf 3441021)) (node (node (lf 127005875298439) (lf 12885426220) (lf 127005875298439) (lf 127005875298439)) (node (lf 1745107) (lf 96767761121328) (lf 1745107) (lf 1745107)) (lf 8389566579) (lf 16644333688)) (node (node (lf 16174817457) (lf 139654889193596) (lf 16174817457) (lf 16174817457)) (node (lf 1007709) (lf 792724797640802342) (lf 1007709) (lf 1007709)) (lf 1711436586065690716) (lf 8855148807692109463576))) (node (node (node (lf 11879440521) (lf 14227767324) (lf 11879440521) (lf 11879440521)) (node (lf 140200686117023) (lf 122606687027238) (lf 140200686117023) (lf 140200686117023)) (node (lf 15906676933) (lf 130855843250256) (lf 15906676933) (lf 15906676933)) (lf 3457353)) (node (node (lf 1269907) (lf 9150485867354883948574) (lf 1269907) (lf 1269907)) (node (lf 1941707) (lf 6272631656766815633428) (lf 1941707) (lf 1941707)) (lf 16175177957) (lf 1135014318682636312)) (node (node (lf 57727112241161) (lf 1144024264971190316) (lf 57727112241161) (lf 57727112241161)) (node (lf 9002984002601856041108) (lf 13959954512) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1117027414004498644) (lf 1135014320695902262)) (node (node (lf 1387139474911428628) (lf 8855337980866691924032) (lf 1387139474911428628) (lf 1387139474911428628)) (node (lf 2056347) (lf 11408965674) (lf 2056347) (lf 2056347)) (lf 1148555360443678942) (lf 1143997876691894296)))) (node (node (node (node (lf 1597587) (lf 7600959361861928157208) (lf 1597587) (lf 1597587)) (node (lf 8120639543) (lf 9150539933640156676168) (lf 8120639543) (lf 8120639543)) (node (lf 1827023) (lf 12617908272) (lf 1827023) (lf 1827023)) (lf 3375389)) (node (node (lf 46731190542357) (lf 1135023662652096540) (lf 46731190542357) (lf 46731190542357)) (node (lf 106115489988768) (lf 16376291444) (lf 106115489988768) (lf 106115489988768)) (lf 66527500509225) (lf 3539297)) (node (node (lf 123705863954585) (lf 139649252048936) (lf 123705863954585) (lf 123705863954585)) (node (lf 8781650092566125297806) (lf 1098959680723943444) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 62129856946225) (lf 819744752982736926)) (node (node (lf 128104984289417) (lf 123158187999296) (lf 128104984289417) (lf 128104984289417)) (node (lf 2023647) (lf 7010555471708161441828) (lf 2023647) (lf 2023647)) (lf 13872496543863466164312) (lf 1117009268907638868))) (node (node (node (lf 11208417415) (lf 9372062965723380514840) (lf 11208417415) (lf 11208417415)) (node (lf 12819341483) (lf 9298240000213807661152) (lf 12819341483) (lf 12819341483)) (node (lf 876645) (lf 936846584397103154) (lf 876645) (lf 876645)) (lf 3211559)) (node (node (lf 10671546515) (lf 9297915704756752678942) (lf 10671546515) (lf 10671546515)) (node (lf 15503843527) (lf 8560036922513145774088) (lf 15503843527) (lf 15503843527)) (lf 136905372803241) (lf 3375481)) (node (node (lf 3020234789) (lf 8855364989270316662824) (lf 3020234789) (lf 3020234789)) (node (lf 16174948559) (lf 792724804620124198) (lf 16174948559) (lf 16174948559)) (lf 132506789224625) (lf 1134999476013858856)) (node (node (lf 1450033) (lf 136353669906516) (lf 1450033) (lf 1450033)) (node (lf 15101272277) (lf 936852087592583204) (lf 15101272277) (lf 15101272277)) (lf 16980599027) (lf 756688302966538264))) (node (node (node (lf 2885804043) (lf 900812289282998300) (lf 2885804043) (lf 2885804043)) (node (lf 16980123837) (lf 116012436684880) (lf 16980123837) (lf 16980123837)) (node (lf 8929278100447367282850) (lf 13154877508) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3350935)) (node (node (lf 720660063086346376) (lf 7822239229252087496734) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 128106595131529) (lf 747685508603494414) (lf 128106595131529) (lf 128106595131529)) (lf 16846282987) (lf 3383707)) (node (node (lf 8486322021408760414342) (lf 15033172012) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1744981) (lf 11812470832) (lf 1744981) (lf 1744981)) (lf 8389566565) (lf 17046986878)) (node (node (lf 16308953267) (lf 8855301946572114755638) (lf 16308953267) (lf 16308953267)) (node (lf 614427) (lf 11140530214) (lf 614427) (lf 614427)) (lf 1139548161054703836) (lf 92369177608216))) (node (node (node (lf 1319049) (lf 16912449564) (lf 1319049) (lf 1319049)) (node (lf 140200551833759) (lf 1044957720908464176) (lf 140200551833759) (lf 140200551833759)) (node (lf 15369543845) (lf 134155988795496) (lf 15369543845) (lf 15369543845)) (lf 3375445)) (node (node (lf 1279072873654468628) (lf 9150593953745941037086) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 15906611397) (lf 7674584206371291693076) (lf 15906611397) (lf 15906611397)) (lf 1957999) (lf 1597468)) (node (node (lf 31338833158153) (lf 1144030862041055276) (lf 31338833158153) (lf 31338833158153)) (node (lf 729159) (lf 15973220462) (lf 729159) (lf 729159)) (lf 8523817079) (lf 927847087293972544)) (node (node (lf 31339772796967) (lf 9298086860234290741312) (lf 31339772796967) (lf 31339772796967)) (node (lf 8389402717) (lf 12617859114) (lf 8389402717) (lf 8389402717)) (lf 3162371) (lf 113259898847256)))) (node (node (node (node (lf 4630585349) (lf 8855364980474223640600) (lf 4630585349) (lf 4630585349)) (node (lf 66524279136281) (lf 9150539936938691559502) (lf 66524279136281) (lf 66524279136281)) (node (lf 12986944728738600517712) (lf 8560226095687728234544) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3522845)) (node (node (lf 10201768082) (lf 1135030259721961500) (lf 10201768082) (lf 10201768082)) (node (lf 1663171) (lf 747685508200841224) (lf 1663171) (lf 1663171)) (lf 108807751488355205487591464) (lf 3309929)) (node (node (lf 15100813465) (lf 8264961092519480180776) (lf 15100813465) (lf 15100813465)) (node (lf 53331750412361) (lf 8560226080294565445652) (lf 53331750412361) (lf 53331750412361)) (lf 62129722695761) (lf 954852741804097566)) (node (node (lf 1044928033423917192) (lf 139650862661696) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 9076798002143725928598) (lf 801730897383931940) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 13872496543862660726840) (lf 1080987068958376032))) (node (node (node (lf 40134926082057) (lf 819741997224149020) (lf 40134926082057) (lf 40134926082057)) (node (lf 12685041819) (lf 9372081019704308629600) (lf 12685041819) (lf 12685041819)) (node (lf 1925349) (lf 129754318340146) (lf 1925349) (lf 1925349)) (lf 3162411)) (node (node (lf 12282159239) (lf 1144001175226777630) (lf 12282159239) (lf 12282159239)) (node (lf 57729259987013) (lf 792708304966385672) (lf 57729259987013) (lf 57729259987013)) (lf 9150666052579048063144) (lf 3473785)) (node (node (lf 125355601207458) (lf 9150593959243499175976) (lf 125355601207458) (lf 125355601207458)) (node (lf 16175079633) (lf 11141382182) (lf 16175079633) (lf 16175079633)) (lf 1085498367919390896) (lf 12886237248)) (node (node (lf 62126769446953) (lf 136354475212896) (lf 62126769446953) (lf 62126769446953)) (node (lf 15101272265) (lf 104464611000356) (lf 15101272265) (lf 15101272265)) (lf 17114816747) (lf 954846689523630104))) (node (node (node (lf 13892706439) (lf 1134999473395925020) (lf 13892706439) (lf 13892706439)) (node (lf 69823350956087) (lf 1004399484933111844) (lf 69823350956087) (lf 69823350956087)) (node (lf 7315693637) (lf 15839232108) (lf 7315693637) (lf 7315693637)) (lf 3506497)) (node (node (lf 972865490711134344) (lf 9371765731446508404766) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 8560262138234951729288) (lf 738678309751390228) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 9224444023324234301610) (lf 107212584484888)) (node (node (lf 31338833174565) (lf 17046683692) (lf 31338833174565) (lf 31338833174565)) (node (lf 102762974708232082422267924) (lf 12617777208) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 139104664576213) (lf 900827140072210486)) (node (node (lf 7852204083) (lf 9371873831031705026614) (lf 7852204083) (lf 7852204083)) (node (lf 1810635) (lf 6567833617236861780010) (lf 1810635) (lf 1810635)) (lf 9335178535360133824700) (lf 9371702677753190219800))) (node (node (node (lf 1712289) (lf 927847081589604380) (lf 1712289) (lf 1712289)) (node (lf 175926223028280) (lf 127558314950712) (lf 175926223028280) (lf 175926223028280)) (lf 16040927463) (lf 3539285)) (node (node (lf 10551960982613777399830) (lf 9298239963929923944478) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1695823) (lf 9002758786880050085908) (lf 1695823) (lf 1695823)) (lf 140203907735783) (lf 107215269134364)) (node (node (lf 57728186064937) (lf 105565330604086) (lf 57728186064937) (lf 57728186064937)) (node (lf 974919) (lf 8560036937906308562980) (lf 974919) (lf 974919)) (lf 16712130803) (lf 1080969474624847936)) (node (node (lf 93696104703966975552176150) (lf 9150539929242110165056) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 8389369885) (lf 129753781469226) (lf 8389369885) (lf 8389369885)) (lf 3547567) (lf 136349643374616))))) (node (node (node (node (node (lf 90117) (lf 8264961083723387158552) (lf 90117) (lf 90117)) (node (lf 1107989974220161174) (lf 9298167925027583557696) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16980353237) (lf 1062946276330897456) (lf 16980353237) (lf 16980353237)) (lf 3326217)) (node (node (lf 936845490254889096) (lf 1144019866924613660) (lf 936845490254889096) (lf 936845490254889096)) (node (lf 106115691421857) (lf 14966833214) (lf 106115691421857) (lf 106115691421857)) (lf 16040911015) (lf 3318163)) (node (node (lf 8191075032088930599054) (lf 100066832859176) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 100949364644900102929465358) (lf 96766955749396) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1080995317913796814) (lf 116561319460892)) (node (node (lf 128104447402149) (lf 131953610063926) (lf 128104447402149) (lf 128104447402149)) (node (lf 1827033) (lf 846770199440212004) (lf 1827033) (lf 1827033)) (lf 16577880247) (lf 954873085252239432))) (node (node (node (lf 2617319431) (lf 8855446045267516456984) (lf 2617319431) (lf 2617319431)) (node (lf 8120639529) (lf 9150666041026793046100) (lf 8120639529) (lf 8120639529)) (node (lf 123709622460577) (lf 8781695110963702595632) (lf 123709622460577) (lf 123709622460577)) (lf 3522847)) (node (node (lf 2080579607) (lf 92369580261406) (lf 2080579607) (lf 2080579607)) (node (lf 15369674949) (lf 1044923083607834632) (lf 15369674949) (lf 15369674949)) (lf 136904835915945) (lf 3342701)) (node (node (lf 319523) (lf 8265006128515753967656) (lf 319523) (lf 319523)) (node (lf 14027448521) (lf 765702107344224292) (lf 14027448521) (lf 14027448521)) (lf 132507192107241) (lf 1135014319085289502)) (node (node (lf 10994736873683535806474) (lf 139651399532616) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 5973385241) (lf 855774093315080228) (lf 5973385241) (lf 5973385241)) (lf 136905708437720) (lf 1144037463741677664))) (node (node (node (lf 11342520455) (lf 1080950779503951900) (lf 11342520455) (lf 11342520455)) (node (lf 12013887643) (lf 122604673761288) (lf 12013887643) (lf 12013887643)) (node (lf 1990887) (lf 15570108472) (lf 1990887) (lf 1990887)) (lf 3211569)) (node (node (lf 10330573011789929414664) (lf 123155906297886) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 57729259970569) (lf 9127264264) (lf 57729259970569) (lf 57729259970569)) (lf 7449976939) (lf 3375485)) (node (node (lf 10847144904496058220550) (lf 9372062974519473537064) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 16174948553) (lf 1098971778305130538) (lf 16174948553) (lf 16174948553)) (lf 16443662515) (lf 15033720928)) (node (node (lf 12953460905) (lf 139654083887216) (lf 12953460905) (lf 12953460905)) (node (lf 16711884953) (lf 9003074047650059616292) (lf 16711884953) (lf 16711884953)) (lf 14020088513050675347548) (lf 86871619387416))) (node (node (node (lf 1450127) (lf 12885426204) (lf 1450127) (lf 1450127)) (node (lf 17114341567) (lf 14161313828) (lf 17114341567) (lf 17114341567)) (node (lf 15638241477) (lf 8707908152260916215888) (lf 15638241477) (lf 15638241477)) (lf 3293509)) (node (node (lf 2080595979) (lf 9371810767442782191646) (lf 2080595979) (lf 2080595979)) (node (lf 1925323) (lf 1044923084413141012) (lf 1925323) (lf 1925323)) (lf 16175177963) (lf 900827138058944536)) (node (node (lf 57727649128487) (lf 1008916274136809516) (lf 57727649128487) (lf 57727649128487)) (node (lf 9003002018649834406084) (lf 12751994942) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 9298276040563618513108) (lf 1080971125167358006)) (node (node (lf 7852204069) (lf 9298276005921082507318) (lf 7852204069) (lf 7852204069)) (node (lf 1728667) (lf 96768432144426) (lf 1728667) (lf 1728667)) (lf 14093884496544365527102) (lf 954846689523761176)))) (node (node (node (node (lf 1335431) (lf 7822284261949826400280) (lf 1335431) (lf 1335431)) (node (lf 4362543159) (lf 9372026958916594040896) (lf 4362543159) (lf 4362543159)) (node (lf 1040479) (lf 1044938479454978096) (lf 1040479) (lf 1040479)) (lf 3424537)) (node (node (lf 12013707411) (lf 954876376337989660) (lf 12013707411) (lf 12013707411)) (node (lf 106115624304816) (lf 15839518828) (lf 106115624304816) (lf 106115624304816)) (lf 66528037642313) (lf 3473761)) (node (node (lf 8191210140077751713934) (lf 131952670539816) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 131405532684431) (lf 97866467393556) (lf 131405532684431) (lf 131405532684431)) (lf 1974385) (lf 139651063988252)) (node (node (lf 97318121808009) (lf 109964048269376) (lf 97318121808009) (lf 97318121808009)) (node (lf 1728711) (lf 6567833613938326896676) (lf 1728711) (lf 1728711)) (lf 9372063017957968363702) (lf 1144024269602144328))) (node (node (node (lf 11208302727) (lf 9298239960631389061144) (lf 11208302727) (lf 11208302727)) (node (lf 66524816023577) (lf 9372062998708729348180) (lf 66524816023577) (lf 66524816023577)) (node (lf 1013431976714698912) (lf 129754184122416) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3309861)) (node (node (lf 10671562903) (lf 8264898036627138740254) (lf 10671562903) (lf 10671562903)) (node (lf 13893181639) (lf 90169080578056) (lf 13893181639) (lf 13893181639)) (lf 136904835899561) (lf 3457393)) (node (node (lf 1400995) (lf 9298059825442386935848) (lf 1400995) (lf 1400995)) (node (lf 14027448521) (lf 936838893184614436) (lf 14027448521) (lf 14027448521)) (lf 132507191877809) (lf 13087604776)) (node (node (lf 59926672416811) (lf 139651802185806) (lf 59926672416811) (lf 59926672416811)) (node (lf 8120901705) (lf 1098968476816965668) (lf 8120901705) (lf 8120901705)) (lf 2056315) (lf 1144050655733727352))) (node (node (node (lf 13490266249) (lf 11274616860) (lf 13490266249) (lf 13490266249)) (node (lf 1126004373065121946) (lf 14966489108) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 1925283) (lf 12752224318) (lf 1925283) (lf 1925283)) (lf 3522869)) (node (node (lf 10330573028832560971784) (lf 139648580960286) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 99135754527523827993837576) (lf 12617580552) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 16846266603) (lf 3506557)) (node (node (lf 819747502366670982) (lf 13422362668) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1728707) (lf 936845490254381104) (lf 1728707) (lf 1728707)) (lf 68727597867093) (lf 16644595832)) (node (node (lf 131954281685160) (lf 7379562420672666271798) (lf 131954281685160) (lf 131954281685160)) (node (lf 761883) (lf 8560081975002093977638) (lf 761883) (lf 761883)) (lf 1711436585663037532) (lf 9150296712871999160344))) (node (node (node (lf 14026924169) (lf 15033171996) (lf 14026924169) (lf 14026924169)) (node (lf 12819292319) (lf 14161330214) (lf 12819292319) (lf 12819292319)) (node (lf 15906676901) (lf 134154378182736) (lf 15906676901) (lf 15906676901)) (lf 3359055)) (node (node (lf 156132597514260) (lf 9298059819944828796958) (lf 156132597514260) (lf 156132597514260)) (node (lf 15906513093) (lf 6493992585651732906004) (lf 15906513093) (lf 15906513093)) (lf 16980517101) (lf 1144021517937393688)) (node (node (lf 31339370061861) (lf 1008922871206674476) (lf 31339370061861) (lf 31339370061861)) (node (lf 9003002017000365523092) (lf 1099005863165591656) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1135041812513980628) (lf 1144014371850010678)) (node (node (lf 1387172460663029780) (lf 9371846814931498893376) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 9224371956932425629850) (lf 882808892466692138) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 1148555360443547838) (lf 100065759117336)))) (node (node (node (node (lf 106663500726406) (lf 7822320290746845429784) (lf 106663500726406) (lf 106663500726406)) (node (lf 35737953558569) (lf 9371954905720602493000) (lf 35737953558569) (lf 35737953558569)) (node (lf 2089183) (lf 8707718983484380266544) (lf 2089183) (lf 2089183)) (lf 3391773)) (node (node (lf 5704458261) (lf 1144030862041055260) (lf 5704458261) (lf 5704458261)) (node (lf 565315) (lf 16376389748) (lf 565315) (lf 565315)) (lf 108807751488355205487820840) (lf 3309923)) (node (node (lf 12953329823) (lf 7084369471799921393704) (lf 12953329823) (lf 12953329823)) (node (lf 8781650092566125265038) (lf 9932570644) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 62129856913489) (lf 878301993499017246)) (node (node (lf 792726454291169416) (lf 131954281152576) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 2023623) (lf 8560081973902582349860) (lf 2023623) (lf 2023623)) (lf 13872496543863466164280) (lf 1135023667417153620))) (node (node (node (lf 13356032135) (lf 9372080980121890029592) (lf 13356032135) (lf 13356032135)) (node (lf 12819341467) (lf 9372026976508780085344) (lf 12819341467) (lf 12819341467)) (node (lf 876647) (lf 1098976173398360114) (lf 876647) (lf 876647)) (lf 3227943)) (node (node (lf 12282159251) (lf 9371702681051725103134) (lf 12282159251) (lf 12282159251)) (node (lf 13893165191) (lf 8781397851398063046664) (lf 13893165191) (lf 13893165191)) (lf 132506789159081) (lf 3408249)) (node (node (lf 6778363941) (lf 9298086847040151207976) (lf 6778363941) (lf 6778363941)) (node (lf 15101206729) (lf 801732003874881574) (lf 15101206729) (lf 15101206729)) (lf 1085498367919587536) (lf 1335340)) (node (node (lf 35737416605737) (lf 138552693194836) (lf 35737416605737) (lf 35737416605737)) (node (lf 14564368585) (lf 1062952877159186468) (lf 14564368585) (lf 14564368585)) (lf 16980599019) (lf 10200776728))) (node (node (node (lf 1171471) (lf 1008898681950502940) (lf 1171471) (lf 1171471)) (node (lf 16913006781) (lf 122609506451536) (lf 16913006781) (lf 16913006781)) (node (lf 7315726437) (lf 1044949475376562256) (lf 7315726437) (lf 7315726437)) (lf 3375425)) (node (node (lf 7969714099905612644488) (lf 8264961087021922041886) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 8560262142083443769540) (lf 765699907113009166) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16040943819) (lf 3408255)) (node (node (lf 1035927981061849222) (lf 16107044908) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 64327135043605) (lf 103366039699506) (lf 64327135043605) (lf 64327135043605)) (lf 8389566549) (lf 17047249022)) (node (node (lf 1089971177395601554) (lf 9150449851752004452406) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1007643) (lf 12617826342) (lf 1007643) (lf 1007643)) (lf 1139548161054703804) (lf 7379454317788934766616))) (node (node (node (lf 1450121) (lf 17046683676) (lf 1450121) (lf 1450121)) (node (lf 1581121) (lf 14966718512) (lf 1581121) (lf 1581121)) (node (lf 7449944167) (lf 134156257230956) (lf 7449944167) (lf 7449944167)) (lf 3391829)) (node (node (lf 156136825397268) (lf 9298167906335885885470) (lf 156136825397268) (lf 156136825397268)) (node (lf 1941701) (lf 8707601874500905631764) (lf 1941701) (lf 1941701)) (lf 69826572574799) (lf 100066497314844)) (node (node (lf 57728185999397) (lf 1144037459110920236) (lf 57728185999397) (lf 57728185999397)) (node (lf 974937) (lf 16375873652) (lf 974937) (lf 974937)) (lf 8121147447) (lf 954870336271843392)) (node (node (lf 34638441930791) (lf 9371873836529263165504) (lf 34638441930791) (lf 34638441930791)) (node (lf 6510321693) (lf 8707718980185845383210) (lf 6510321693) (lf 6510321693)) (lf 3252619) (lf 116558433779736)))) (node (node (node (node (lf 2483200005) (lf 8265096191712208519192) (lf 2483200005) (lf 2483200005)) (node (lf 4362543145) (lf 9371954909019137376334) (lf 4362543145) (lf 4362543145)) (node (lf 12986944728738600517712) (lf 8707800048277673082928) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3359007)) (node (node (lf 116558434312338) (lf 1144037459110920220) (lf 116558434312338) (lf 116558434312338)) (node (lf 1613893) (lf 765699906710355976) (lf 1613893) (lf 1613893)) (lf 108807751488355205353373736) (lf 3342697)) (node (node (lf 123708011454617) (lf 9150404808059149271080) (lf 123708011454617) (lf 123708011454617)) (node (lf 62127843434569) (lf 127553281785876) (lf 62127843434569) (lf 62127843434569)) (lf 62129722695729) (lf 954870333990141982)) (node (node (lf 1044931881915957384) (lf 123158724870216) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1777753) (lf 7674647265562168016932) (lf 1777753) (lf 1777753)) (lf 13872496542763149099064) (lf 1117015863829921888))) (node (node (node (lf 9740061028098481635332) (lf 864777994168942620) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 16845873331) (lf 9298276037806919712880) (lf 16845873331) (lf 16845873331)) (node (lf 1990885) (lf 134152364916786) (lf 1990885) (lf 1990885)) (lf 3195179)) (node (node (lf 6715326495144419672198) (lf 100066161770526) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 40136939708425) (lf 846773496096096264) (lf 40136939708425) (lf 40136939708425)) (lf 8855486620552901755048) (lf 3506553)) (node (node (lf 125355601207458) (lf 9298167911833444024360) (lf 125355601207458) (lf 125355601207458)) (node (lf 1843409) (lf 792727003643379754) (lf 1843409) (lf 1843409)) (lf 1085498367650955440) (lf 13087801408)) (node (node (lf 1369129474381414440) (lf 138553498501216) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 16711950553) (lf 107763145932836) (lf 16711950553) (lf 16711950553)) (lf 2089211) (lf 1008889885857382424))) (node (node (node (lf 13892837519) (lf 1144006672784883740) (lf 13892837519) (lf 13892837519)) (node (lf 69823350956063) (lf 116009483042852) (lf 69823350956063) (lf 69823350956063)) (node (lf 7315693605) (lf 15973449838) (lf 7315693605) (lf 7315693605)) (lf 3522881)) (node (node (lf 972865490711117960) (lf 7379562407478526738462) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 8560262142083443769480) (lf 747685509006147604) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 1941613) (lf 878288798956634136)) (node (node (lf 22542605918217) (lf 900819985864507436) (lf 22542605918217) (lf 22542605918217)) (node (lf 102762974726246480931749908) (lf 127554087092280) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 139104933028069) (lf 927841589735833654)) (node (node (lf 3422855189) (lf 9371900852629469298742) (lf 3422855189) (lf 3422855189)) (node (lf 2056413) (lf 792726996664057898) (lf 2056413) (lf 2056413)) (lf 1139544861982818492) (lf 10200907800))) (node (node (node (lf 1712305) (lf 954868679756480540) (lf 1712305) (lf 1712305)) (node (lf 175926223028272) (lf 1826872) (lf 175926223028272) (lf 175926223028272)) (lf 16577798375) (lf 3359063)) (node (node (lf 10551960982613777399822) (lf 9372026940224896368670) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 61028331806735) (lf 6494019607249497178132) (lf 61028331806735) (lf 61028331806735)) (lf 132507192058063) (lf 109964249595932)) (node (node (lf 57727649128457) (lf 109963377180726) (lf 57727649128457) (lf 57727649128457)) (node (lf 581655) (lf 8781397866791225835556) (lf 581655) (lf 581655)) (lf 17114800375) (lf 1080971125838446656)) (node (node (lf 93696104730989123407757334) (lf 9298113881832055013440) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101305045) (lf 134151828045866) (lf 15101305045) (lf 15101305045)) (lf 3178761) (lf 138548666662936))))) (node (node (node (node (node (lf 90119) (lf 9150404799263056248856) (lf 90119) (lf 90119)) (node (lf 1107986125593821334) (lf 9371954901322555981888) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 2072797) (lf 11811618864) (lf 2072797) (lf 2072797)) (lf 3162383)) (node (node (lf 1204243) (lf 927851479636181020) (lf 1204243) (lf 1204243)) (node (lf 106115691323553) (lf 1071972723750453328) (lf 106115691323553) (lf 106115691323553)) (lf 16577781927) (lf 3375457)) (node (node (lf 8191210140627843104918) (lf 105564391079976) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 100949364644900102929432590) (lf 801722101290909716) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1144046262788374734) (lf 123158389325852)) (node (node (lf 97318121824393) (lf 136351656640566) (lf 97318121824393) (lf 97318121824393)) (node (lf 1777863) (lf 7010528450110397169700) (lf 1777863) (lf 1777863)) (lf 17114783975) (lf 1080973874818842696))) (node (node (node (lf 2617368583) (lf 9150593950447406153752) (lf 2617368583) (lf 2617368583)) (node (lf 8120639513) (lf 9298239993616737894484) (lf 8120639513) (lf 8120639513)) (node (lf 1013431976714764496) (lf 127555160834096) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3178789)) (node (node (lf 3691192343) (lf 6715371534432717832222) (lf 3691192343) (lf 3691192343)) (node (lf 1026937276696404162) (lf 1098966279136378888) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 128108608430249) (lf 3162479)) (node (node (lf 352291) (lf 8855301938875533361192) (lf 352291) (lf 352291)) (node (lf 15101206735) (lf 792723705108496420) (lf 15101206735) (lf 15101206735)) (lf 132507192107217) (lf 1144003926154002462)) (node (node (lf 10994736873683535806474) (lf 123159127523406) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 6510288969) (lf 936838887815708708) (lf 6510288969) (lf 6510288969)) (lf 1121531563521933528) (lf 1135039060579942512))) (node (node (node (lf 92919001325703) (lf 1116979577059786780) (lf 92919001325703) (lf 92919001325703)) (node (lf 16845791403) (lf 14161084424) (lf 16845791403) (lf 16845791403)) (node (lf 1892547) (lf 15838576696) (lf 1892547) (lf 1892547)) (lf 3244337)) (node (node (lf 10330573028832560988180) (lf 131951999451166) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 57729796874249) (lf 882808890184990728) (lf 57729796874249) (lf 57729796874249)) (lf 7315742763) (lf 3391869)) (node (node (lf 88859811120682653817520134) (lf 9372080988917983051816) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 16175079633) (lf 11409817642) (lf 16175079633) (lf 16175079633)) (lf 9224480056519836713138) (lf 15033983072)) (node (node (lf 132504104607913) (lf 138555109113976) (lf 132504104607913) (lf 132504104607913)) (node (lf 778333) (lf 129753378816036) (lf 778333) (lf 778333)) (lf 1711436586065756268) (lf 6715326495137909162008))) (node (node (node (lf 1712271) (lf 13422362652) (lf 1712271) (lf 1712271)) (node (lf 106115691372703) (lf 14966620196) (lf 106115691372703) (lf 106115691372703)) (node (lf 15638241445) (lf 8781695128555888640080) (lf 15638241445) (lf 15638241445)) (lf 3342661)) (node (node (lf 10671579283) (lf 8265042151815214858270) (lf 10671579283) (lf 10671579283)) (node (lf 15906463941) (lf 1071944682177413140) (lf 15906463941) (lf 15906463941)) (lf 16980484331) (lf 954870333587488792)) (node (node (lf 31338833174537) (lf 1080973869248479276) (lf 31338833174537) (lf 31338833174537)) (node (lf 8117540287063797563540) (lf 13154648132) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1135043461982863588) (lf 1116992774085738550)) (node (node (lf 7852204053) (lf 9372080996614564446262) (lf 7852204053) (lf 7852204053)) (node (lf 2056395) (lf 8707664936990316838954) (lf 2056395) (lf 2056395)) (lf 14093884494345342271550) (lf 1008889885857513496)))) (node (node (node (node (lf 1597575) (lf 8265006119719660945432) (lf 1597575) (lf 1597575)) (node (lf 3825655849) (lf 9298276011418640646208) (lf 3825655849) (lf 3825655849)) (node (lf 778271) (lf 1062952877964492848) (lf 778271) (lf 778271)) (lf 3490073)) (node (node (lf 1220629) (lf 1080977167783411740) (lf 1220629) (lf 1220629)) (node (lf 106115624304800) (lf 15972810835) (lf 106115624304800) (lf 106115624304800)) (lf 66528037642281) (lf 3490145)) (node (node (lf 10805829785) (lf 136350717116456) (lf 10805829785) (lf 10805829785)) (node (lf 8781650092566125297862) (lf 936830091722686484) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 62129856946281) (lf 10940039198)) (node (node (lf 128104984289445) (lf 113262583201856) (lf 128104984289445) (lf 128104984289445)) (node (lf 2023635) (lf 792723698129174564) (lf 2023635) (lf 2023635)) (lf 2039929) (lf 1008922875703066708))) (node (node (node (lf 11208351879) (lf 9372026936926361485336) (lf 11208351879) (lf 11208351879)) (node (lf 66524279021593) (lf 9372081013107238862932) (lf 66524279021593) (lf 66524279021593)) (node (lf 1013431976446263456) (lf 130853695766576) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3326245)) (node (node (lf 10268893319) (lf 8855193846986918133790) (lf 10268893319) (lf 10268893319)) (node (lf 15503794375) (lf 6494001586253917896712) (lf 15503794375) (lf 15503794375)) (lf 128108474212521) (lf 3482023)) (node (node (lf 1466531) (lf 9371846801737359360040) (lf 1466531) (lf 1466531)) (node (lf 132506252353743) (lf 11007164452) (lf 132506252353743) (lf 132506252353743)) (lf 132507057856721) (lf 819747502097350696)) (node (node (lf 59926403964965) (lf 123159530176596) (lf 59926403964965) (lf 59926403964965)) (node (lf 5973286937) (lf 11006312484) (lf 5973286937) (lf 5973286937)) (lf 8523849851) (lf 1144052856904466556))) (node (node (node (lf 110512261243017) (lf 819747494782369820) (lf 110512261243017) (lf 110512261243017)) (node (lf 1126003272882405530) (lf 122606553661476) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 1990851) (lf 936856487249707076) (lf 1990851) (lf 1990851)) (lf 3359031)) (node (node (lf 84122774184073) (lf 7084369466302363254814) (lf 84122774184073) (lf 84122774184073)) (node (lf 128106595147973) (lf 8781695088973470040072) (lf 128106595147973) (lf 128106595147973)) (lf 15906726091) (lf 3539325)) (node (node (lf 1035927981128999074) (lf 13825065004) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1990867) (lf 1044931881311469616) (lf 1990867) (lf 1990867)) (lf 8389599349) (lf 16912769148)) (node (node (lf 1466419) (lf 7600923349557583544374) (lf 1466419) (lf 1466419)) (node (lf 1007699) (lf 96768163708966) (lf 1007699) (lf 1007699)) (lf 139104664527037) (lf 9297870665461944008728))) (node (node (node (lf 11879587983) (lf 16107044892) (lf 11879587983) (lf 11879587983)) (node (lf 17114325175) (lf 14966669354) (lf 17114325175) (lf 17114325175)) (node (lf 16443547845) (lf 8781713156148537688168) (lf 16443547845) (lf 16443547845)) (lf 3457359)) (node (node (lf 1279072873654468628) (lf 9371846796239801221150) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 1712325) (lf 6567779561946705330196) (lf 1712325) (lf 1712325)) (lf 16980484325) (lf 107212987154460)) (node (node (lf 26940786647049) (lf 1080980466318344236) (lf 26940786647049) (lf 26940786647049)) (node (lf 729171) (lf 15570567272) (lf 729171) (lf 729171)) (lf 1135043461982748884) (lf 900825489529700416)) (node (node (lf 1387172460662915092) (lf 8265069192104676802624) (lf 1387172460662915092) (lf 1387172460662915092)) (node (lf 1810525) (lf 936852087995236394) (lf 1810525) (lf 1810525)) (lf 1148555359906676926) (lf 105563317338136)))) (node (node (node (node (lf 1409359877) (lf 8855337958876459368472) (lf 1409359877) (lf 1409359877)) (node (lf 35737953558553) (lf 9150666034429723279432) (lf 35737953558553) (lf 35737953558553)) (node (lf 1826975) (lf 104465416306736) (lf 1826975) (lf 1826975)) (lf 3440925)) (node (node (lf 5704491029) (lf 1080987063388209180) (lf 5704491029) (lf 5704491029)) (node (lf 1614019) (lf 720654014831771656) (lf 1614019) (lf 1614019)) (lf 108807456308923179341512744) (lf 3178857)) (node (node (lf 15100813471) (lf 7379517376979811090472) (lf 15100813471) (lf 15100813471)) (node (lf 8781650092016033906830) (lf 12617678868) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 62129856913457) (lf 878307491057238046)) (node (node (lf 1044931881915957412) (lf 136352327729216) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1630359) (lf 9002803831672416895012) (lf 1630359) (lf 1630359)) (lf 13872496543863466033208) (lf 1144030864524427348))) (node (node (node (lf 7305658333200028598407) (lf 756691601501437980) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16845889725) (lf 9298276029010826690656) (lf 16845889725) (lf 16845889725)) (node (lf 106994141370981130044981282) (lf 11945836594) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3309863)) (node (node (lf 10671546503) (lf 10603560990) (lf 10671546503) (lf 10671546503)) (node (lf 8486430125394151096454) (lf 91268592222216) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 136904835670185) (lf 3424633)) (node (node (lf 88255274378863047984037892) (lf 9371900844932887904296) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 16174948553) (lf 91270202982438) (lf 16174948553) (lf 16174948553)) (lf 1085498367919587504) (lf 12215148598)) (node (node (lf 62125695672361) (lf 139652204838996) (lf 62125695672361) (lf 62125695672361)) (node (lf 16711885013) (lf 12617809956) (lf 16711885013) (lf 16711885013)) (lf 2072827) (lf 864774695634042904))) (node (node (node (lf 1216014781350232070) (lf 1080956277062172700) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 1564735) (lf 1826976) (lf 1564735) (lf 1564735)) (node (lf 7047258181) (lf 13960183888) (lf 7047258181) (lf 7047258181)) (lf 3408193)) (node (node (lf 972865490711134356) (lf 9150404802561591132190) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 7969930299079227113608) (lf 792721504877281294) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16040943787) (lf 3473791)) (node (node (lf 1384489) (lf 16643981356) (lf 1384489) (lf 1384489)) (node (lf 102762974726248130400632900) (lf 1044932980823097394) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 139104933028083) (lf 864791194952532022)) (node (node (lf 3825623077) (lf 9150485880549023481910) (lf 3825623077) (lf 3825623077)) (node (lf 104576584825608356753915930) (lf 104464745218086) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1139548161054572732) (lf 8855193843688383250456))) (node (node (node (lf 1712265) (lf 864791188308672540) (lf 1712265) (lf 1712265)) (node (lf 35738356228145) (lf 14966734898) (lf 35738356228145) (lf 35738356228145)) (node (lf 7047274535) (lf 134156391448686) (lf 7047274535) (lf 7047274535)) (lf 3424597)) (node (node (lf 1302559) (lf 9371954882630858309662) (lf 1302559) (lf 1302559)) (node (lf 1941725) (lf 9002749779680795328532) (lf 1941725) (lf 1941725)) (lf 13503521126143666995278) (lf 107214597963804)) (node (node (lf 57727112224777) (lf 1117024657037197356) (lf 57727112224777) (lf 57727112224777)) (node (lf 729111) (lf 6494001601647080685604) (lf 729111) (lf 729111)) (lf 8523800679) (lf 1008911880586788928)) (node (node (lf 34638307680295) (lf 8265096213702441074752) (lf 34638307680295) (lf 34638307680295)) (node (lf 8389369941) (lf 104465013653546) (lf 8389369941) (lf 8389369941)) (lf 3293443) (lf 123155503644696)))) (node (node (node (node (lf 4630814725) (lf 9150539907251877609496) (lf 4630814725) (lf 4630814725)) (node (lf 4362543129) (lf 9150593983432754987092) (lf 4362543129) (lf 4362543129)) (node (lf 1585320401457348696) (lf 8781587024572645507120) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3408159)) (node (node (lf 14228299922) (lf 1135043453861691420) (lf 14228299922) (lf 14228299922)) (node (lf 11953940559313576148996) (lf 792721504474628104) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 136905372803303) (lf 3178861)) (node (node (lf 15101075617) (lf 9297978760649094119464) (lf 15101075617) (lf 15101075617)) (node (lf 62128917192783) (lf 130851816718356) (lf 62128917192783) (lf 62128917192783)) (lf 62129722499121) (lf 1008895937332641822)) (node (node (lf 1044931881915941000) (lf 131954818023496) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 6510288981) (lf 8707664933691781955620) (lf 6510288981) (lf 6510288981)) (lf 136905775554793) (lf 1135030262339436640))) (node (node (node (lf 9740205152082650513412) (lf 900806791724777500) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12684976283) (lf 9372063014101892137072) (lf 12684976283) (lf 12684976283)) (node (lf 1876163) (lf 1540152) (lf 1876163) (lf 1876163)) (lf 3244331)) (node (node (lf 1253401) (lf 105563719991326) (lf 1253401) (lf 1253401)) (node (lf 57729259986953) (lf 8560081958509419560968) (lf 57729259986953) (lf 57729259986953)) (lf 9150634525732254580904) (lf 3539321)) (node (node (lf 15302172834) (lf 9371954888128416448552) (lf 15302172834) (lf 15302172834)) (node (lf 1974481) (lf 93469226237994) (lf 1974481) (lf 1974481)) (lf 1085497268139327664) (lf 13423370312)) (node (node (lf 11216124835161333661736) (lf 139653010145376) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 15101272217) (lf 114360215797796) (lf 15101272217) (lf 15101272217)) (lf 2056435) (lf 1134990677302804504))) (node (node (node (lf 113260302033030) (lf 360476) (lf 113260302033030) (lf 113260302033030)) (node (lf 69823216672799) (lf 122606552809508) (lf 69823216672799) (lf 69823216672799)) (node (lf 6778560549) (lf 16376103028) (lf 6778560549) (lf 6778560549)) (lf 3547567)) (node (node (lf 1269787) (lf 7822284265248361283614) (lf 1269787) (lf 1269787)) (node (lf 8560262142083443753096) (lf 792721505279934484) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 68727060930605) (lf 13087473688)) (node (node (lf 57727112241189) (lf 1008906378532012076) (lf 57727112241189) (lf 57727112241189)) (node (lf 121510330671253) (lf 1310776) (lf 121510330671253) (lf 121510330671253)) (lf 139104933028053) (lf 954870335600754742)) (node (node (lf 7852154917) (lf 9150593966940080570422) (lf 7852154917) (lf 7852154917)) (node (lf 1810587) (lf 846773498377797674) (lf 1810587) (lf 1810587)) (lf 2089087) (lf 819738698689380376))) (node (node (node (lf 11879587977) (lf 1008911876090232860) (lf 11879587977) (lf 11879587977)) (node (lf 1441187619047669808) (lf 1728700) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 15638257863) (lf 3424599)) (node (node (lf 10551960982613777367054) (lf 9298275992726942973982) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 43435743043599) (lf 8707628896098669903892) (lf 43435743043599) (lf 43435743043599)) (lf 140203907735759) (lf 116553869975580)) (node (node (lf 57728185999369) (lf 113261912113206) (lf 57728185999369) (lf 57728185999369)) (node (lf 974871) (lf 91270471270436) (lf 974871) (lf 974871)) (lf 16712130791) (lf 1135014321366990912)) (node (node (lf 100617327796375) (lf 9371900858127027437632) (lf 100617327796375) (lf 100617327796375)) (node (lf 1843421) (lf 8707664940288851722288) (lf 1843421) (lf 1843421)) (lf 3211529) (lf 139648178307096))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 9297978751853001097240) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1107989974220062870) (lf 9150666030031676768320) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 794719) (lf 882808892869345328) (lf 794719) (lf 794719)) (lf 3375385)) (node (node (lf 10134659219) (lf 954873077803057180) (lf 10134659219) (lf 10134659219)) (node (lf 106115557105825) (lf 13959323728) (lf 106115557105825) (lf 106115557105825)) (lf 15503777959) (lf 3408225)) (node (node (lf 8191210140627843104910) (lf 113260972589096) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 100949364644899552838074382) (lf 7674647256766074994708) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 1144046262788341966) (lf 131954482479132)) (node (node (lf 128104984289447) (lf 138550679928886) (lf 128104984289447) (lf 128104984289447)) (node (lf 2023641) (lf 9002776810074652622884) (lf 2023641) (lf 2023641)) (lf 17114783927) (lf 1135017070347386952))) (node (node (node (lf 9597689991) (lf 9298167903037351002136) (lf 9597689991) (lf 9597689991)) (node (lf 35737953443865) (lf 9372026969911710318676) (lf 35737953443865) (lf 35737953443865)) (node (lf 8302034753247350751392) (lf 8781713125362212110384) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3195173)) (node (node (lf 3691241495) (lf 7379454321087469649950) (lf 3691241495) (lf 3691241495)) (node (lf 1630279) (lf 846766899026231304) (lf 1630279) (lf 1630279)) (lf 136905372803301) (lf 3244399)) (node (node (lf 1351843) (lf 8265042157312772997160) (lf 1351843) (lf 1351843)) (node (lf 16174948559) (lf 90170691354660) (lf 16174948559) (lf 16174948559)) (lf 132507192107185) (lf 1144021518340046878)) (node (node (lf 15704875170) (lf 131955220676686) (lf 15704875170) (lf 15704875170)) (node (lf 8120967257) (lf 1044925280483213348) (lf 8120967257) (lf 8120967257)) (lf 136905708339416) (lf 1144046259834699888))) (node (node (node (lf 11342651529) (lf 1134993975837704220) (lf 11342651529) (lf 11342651529)) (node (lf 855787295240175770) (lf 122606285127700) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1990891) (lf 15972810808) (lf 1990891) (lf 1990891)) (lf 3309873)) (node (node (lf 84628054252196339615170568) (lf 136350046027806) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 99135754527527676485877828) (lf 936852085713534984) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 7449960491) (lf 3416479)) (node (node (lf 100616656707719) (lf 12214255660) (lf 100616656707719) (lf 100616656707719)) (node (lf 696403) (lf 801737501433020464) (lf 696403) (lf 696403)) (lf 2007157) (lf 16107724912)) (node (node (lf 16174686377) (lf 139654620758136) (lf 16174686377) (lf 16174686377)) (node (lf 761931) (lf 134151425392676) (lf 761931) (lf 761931)) (lf 1711436586065756252) (lf 8264852997332330070040))) (node (node (node (lf 10805698697) (lf 13825064988) (lf 10805698697) (lf 10805698697)) (node (lf 140200686117047) (lf 1004399485067329574) (lf 140200686117047) (lf 140200686117047)) (node (lf 16443613413) (lf 8781713142954398154832) (lf 16443613413) (lf 16443613413)) (lf 3424585)) (node (node (lf 1302683) (lf 8855337962174994251806) (lf 1302683) (lf 1302683)) (node (lf 1663173) (lf 10738630676) (lf 1663173) (lf 1663173)) (lf 139104396091621) (lf 1080971123154092056)) (node (node (lf 57728185999399) (lf 1117002666804314156) (lf 57728185999399) (lf 57728185999399)) (node (lf 9003002018649834406036) (lf 1044949473497514064) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1135043461982863572) (lf 1135007172595253302)) (node (node (lf 7852040213) (lf 8265042170506912530496) (lf 7852040213) (lf 7852040213)) (node (lf 1663131) (lf 1062942977796014122) (lf 1663131) (lf 1663131)) (lf 115457101795695841518534718) (lf 1116976278525018136)))) (node (node (node (node (lf 1335443) (lf 9150449835259330035736) (lf 1335443) (lf 1335443)) (node (lf 3825655833) (lf 9372062987713613070400) (lf 3825655833) (lf 3825655833)) (node (lf 1843423) (lf 1071960077219250224) (lf 1843423) (lf 1843423)) (lf 3522841)) (node (node (lf 1946361877) (lf 1117009263874179100) (lf 1946361877) (lf 1946361877)) (node (lf 106115624206496) (lf 15973736558) (lf 106115624206496) (lf 106115624206496)) (lf 62129453998121) (lf 3514795)) (node (node (lf 106113677910169) (lf 138549740404776) (lf 106113677910169) (lf 106113677910169)) (node (lf 8191291231262545068174) (lf 1071938082557067284) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 62129856946257) (lf 13087522846)) (node (node (lf 128104447385737) (lf 116561118134336) (lf 128104447385737) (lf 128104447385737)) (node (lf 1728663) (lf 846773497975144484) (lf 1728663) (lf 1728663)) (lf 66528306077753) (lf 1008922877850550356))) (node (node (node (lf 13355835527) (lf 9298275989428408090648) (lf 13355835527) (lf 13355835527)) (node (lf 12819341491) (lf 9150666047623862812768) (lf 12819341491) (lf 12819341491)) (node (lf 843877) (lf 134152230699056) (lf 843877) (lf 843877)) (lf 3162407)) (node (node (lf 12282175639) (lf 9150341752166807830558) (lf 12282175639) (lf 12282175639)) (node (lf 13490512007) (lf 747672308692598792) (lf 13490512007) (lf 13490512007)) (lf 136905372803273) (lf 3252619)) (node (node (lf 1351717) (lf 8265069178910537269288) (lf 1351717) (lf 1351717)) (node (lf 15101206735) (lf 765703206855852070) (lf 15101206735) (lf 15101206735)) (lf 132507057856689) (lf 900827139132686376)) (node (node (lf 59926672416805) (lf 131955623329876) (lf 59926672416805) (lf 59926672416805)) (node (lf 8120901657) (lf 882808892064038948) (lf 8120901657) (lf 8120901657)) (lf 17114833147) (lf 711652306021744664))) (node (node (node (lf 900812294652502150) (lf 864783491727163420) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1126004372394033306) (lf 122607493185586) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 1990819) (lf 1044942878306795588) (lf 1990819) (lf 1990819)) (lf 3424567)) (node (node (lf 88520954912905) (lf 7379517371482252951582) (lf 88520954912905) (lf 88520954912905)) (node (lf 128107668906181) (lf 127552476479496) (lf 128107668906181) (lf 128107668906181)) (lf 15906726059) (lf 3359103)) (node (node (lf 1035920284480454790) (lf 14227767340) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1728659) (lf 1098975076840013872) (lf 1728659) (lf 1728659)) (lf 8121131093) (lf 16913031292)) (node (node (lf 12282388627) (lf 8265006136212335362102) (lf 12282388627) (lf 12282388627)) (node (lf 1007691) (lf 1044926379994841126) (lf 1007691) (lf 1007691)) (lf 139104664395965) (lf 9371657641756916432920))) (node (node (node (lf 14027071631) (lf 16643981340) (lf 14027071631) (lf 14027071631)) (node (lf 17114325151) (lf 122607358115888) (lf 17114325151) (lf 17114325151)) (node (lf 16443547813) (lf 130857453863016) (lf 16443547813) (lf 16443547813)) (lf 3211601)) (node (node (lf 156136825397274) (lf 9371900839435329765406) (lf 156136825397274) (lf 156136825397274)) (node (lf 1941713) (lf 738671706507608084) (lf 1941713) (lf 1941713)) (lf 1135039063399416036) (lf 1335324)) (node (node (lf 57727649128485) (lf 1117009263874179116) (lf 57727649128485) (lf 57727649128485)) (node (lf 778329) (lf 15839002732) (lf 778329) (lf 778329)) (lf 2023543) (lf 900827140743299136)) (node (node (lf 1499191) (lf 8855365002464456196160) (lf 1499191) (lf 1499191)) (node (lf 6510321749) (lf 1062952877561839658) (lf 6510321749) (lf 6510321749)) (lf 9408965512754617893054) (lf 109961363914776)))) (node (node (node (node (lf 2483101701) (lf 9371846792941266337816) (lf 2483101701) (lf 2483101701)) (node (lf 66524816023607) (lf 9372026963314640552008) (lf 66524816023607) (lf 66524816023607)) (node (lf 1843297) (lf 107763951239216) (lf 1843297) (lf 1843297)) (lf 3490077)) (node (node (lf 117108257235091) (lf 1117015860944044060) (lf 117108257235091) (lf 117108257235091)) (node (lf 1630403) (lf 738678308946083848) (lf 1630403) (lf 1630403)) (lf 108807751456828358694338600) (lf 3211625)) (node (node (lf 12953329817) (lf 7822239234749645635624) (lf 12953329817) (lf 12953329817)) (node (lf 1712209) (lf 9002866873271107174420) (lf 1712209) (lf 1712209)) (lf 62129856716849) (lf 900827138461597726)) (node (node (lf 8560081976655523119240) (lf 138551351017536) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 2023575) (lf 96768029491236) (lf 2023575) (lf 2023575)) (lf 113643491687329514818043960) (lf 1144030866671910996))) (node (node (node (lf 1122313) (lf 10603446300) (lf 1122313) (lf 1122313)) (node (lf 12685041835) (lf 9372063005305799114848) (lf 12685041835) (lf 12685041835)) (node (lf 1892581) (lf 12617924658) (lf 1892581) (lf 1892581)) (lf 3326247)) (node (node (lf 12282224791) (lf 1116979577059901470) (lf 12282224791) (lf 12282224791)) (node (lf 1646665) (lf 846770197561163784) (lf 1646665) (lf 1646665)) (lf 9150666052579048063176) (lf 3449251)) (node (node (lf 11275640994) (lf 8855446054063609479208) (lf 11275640994) (lf 11275640994)) (node (lf 1712329) (lf 1098969579281874982) (lf 1712329) (lf 1712329)) (lf 8892402629997261095088) (lf 13087719478)) (node (node (lf 62126769446957) (lf 131956428636256) (lf 62126769446957) (lf 62126769446957)) (node (lf 14564368537) (lf 8707718976887310499876) (lf 14564368537) (lf 14564368537)) (lf 17114816755) (lf 900803493189877784))) (node (node (node (lf 10671480967) (lf 1116985074618007580) (lf 10671480967) (lf 10671480967)) (node (lf 35738356211743) (lf 1004393987374891044) (lf 35738356211743) (lf 35738356211743)) (node (lf 7047258149) (lf 15570796648) (lf 7047258149) (lf 7047258149)) (lf 3440961)) (node (node (lf 972861642219094152) (lf 9297978755151535980574) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 8560226109437932765320) (lf 12617629710) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 15772246187) (lf 3506559)) (node (node (lf 26940786663461) (lf 16912449580) (lf 26940786663461) (lf 26940786663461)) (node (lf 102762974726248130400632852) (lf 11946688562) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 136905641320661) (lf 878307492667850806)) (node (node (lf 3825623061) (lf 9371846809433940754486) (lf 3825623061) (lf 3825623061)) (node (lf 1827037) (lf 8781695105466144456742) (lf 1827037) (lf 1827037)) (lf 1139548160517701820) (lf 9150341748868272947224))) (node (node (node (lf 1450145) (lf 900825483422728220) (lf 1450145) (lf 1450145)) (node (lf 1441187619047669808) (lf 14966816824) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 7449927719) (lf 3490133)) (node (node (lf 10551960965571011592206) (lf 9150666011339979096094) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1062970472298791108) (lf 90169885884436) (lf 1062970472298791108) (lf 1062970472298791108)) (lf 140203907735787) (lf 105564055535644)) (node (node (lf 31339370061833) (lf 1144050653250650156) (lf 31339370061833) (lf 31339370061833)) (node (lf 778263) (lf 747687701855387684) (lf 778263) (lf 778263)) (lf 8523800631) (lf 1008913531800387648)) (node (node (lf 34638307680279) (lf 8855392024062220468288) (lf 34638307680279) (lf 34638307680279)) (node (lf 6241820701) (lf 9003074050948594499626) (lf 6241820701) (lf 6241820701)) (lf 3350935) (lf 131951596797976)))) (node (node (node (node (lf 1105927) (lf 9298113859841822457880) (lf 1105927) (lf 1105927)) (node (lf 8120705081) (lf 9298167936022699835476) (lf 8120705081) (lf 8120705081)) (node (lf 1585320401457348688) (lf 114361021104176) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3440927)) (node (node (lf 14228324501) (lf 1144050653250650140) (lf 14228324501) (lf 14228324501)) (node (lf 14295834821) (lf 87970057486344) (lf 14295834821) (lf 14295834821)) (lf 132506789404841) (lf 3195245)) (node (node (lf 1008911880453079192) (lf 9371765736944066543656) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 62128917192777) (lf 134150351650836) (lf 62128917192777) (lf 62128917192777)) (lf 62129454063665) (lf 1080971123556745246)) (node (node (lf 1400875) (lf 136352864600136) (lf 1400875) (lf 1400875)) (node (lf 5973385289) (lf 9002812838871671652388) (lf 5973385289) (lf 5973385289)) (lf 1121531563521933528) (lf 1135030264486920288))) (node (node (node (lf 79791760605869319544422404) (lf 927828389891653660) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 16845873323) (lf 1004392885984198664) (lf 16845873323) (lf 16845873323)) (node (lf 1876131) (lf 12751192120) (lf 1876131) (lf 1876131)) (lf 3326251)) (node (node (lf 31337759285257) (lf 109961766567966) (lf 31337759285257) (lf 31337759285257)) (node (lf 57729796874309) (lf 96766150443016) (lf 57729796874309) (lf 57729796874309)) (lf 9150666052579047833768) (lf 3187075)) (node (node (lf 1368103) (lf 9298239969427482083368) (lf 1368103) (lf 1368103)) (node (lf 132506252353737) (lf 882798996190953514) (lf 132506252353737) (lf 132506252353737)) (lf 16577896691) (lf 13826023502)) (node (node (lf 1369155862660481064) (lf 136355548954736) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 16711885001) (lf 8781695104366632828964) (lf 16711885001) (lf 16711885001)) (lf 2056427) (lf 1143997876691763224))) (node (node (node (lf 1171593) (lf 131948911886364) (lf 1171593) (lf 1171593)) (node (lf 12953575607) (lf 122608164306980) (lf 12953575607) (lf 12953575607)) (node (lf 15906709733) (lf 129755123646526) (lf 15906709733) (lf 15906709733)) (lf 3178821)) (node (node (lf 2080612379) (lf 9150449838557864919070) (lf 2080612379) (lf 2080612379)) (node (lf 1663051) (lf 87970862792724) (lf 1663051) (lf 1663051)) (lf 13429734148749317144620) (lf 878301993096364056)) (node (node (lf 31339370061863) (lf 1116992771199516716) (lf 31339370061863) (lf 31339370061863)) (node (lf 134705007206549) (lf 134153036365940) (lf 134705007206549) (lf 134705007206549)) (lf 136905641205973) (lf 1008906383028650038)) (node (node (lf 7852154901) (lf 9298167919530025418806) (lf 7852154901) (lf 7852154901)) (node (lf 2056415) (lf 7010555475006696325162) (lf 2056415) (lf 2056415)) (lf 14093884496544902529118) (lf 900803493190008856))) (node (node (node (lf 14027071625) (lf 1080969471201902620) (lf 14027071625) (lf 14027071625)) (node (lf 175926222979120) (lf 1827004) (lf 175926222979120) (lf 175926222979120)) (lf 15638257831) (lf 3490135)) (node (node (lf 86441664369572064459407374) (lf 9372080983420424912926) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 100949364644900102929465414) (lf 93468420816916) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 9372026984762366017742) (lf 116559171977244)) (node (node (lf 97318121824421) (lf 116560447045686) (lf 97318121824421) (lf 97318121824421)) (node (lf 103367511432038938879508502) (lf 6567806592340562624548) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 16712130743) (lf 1144019869408149568)) (node (node (lf 855784546461073558) (lf 8855446067257749012544) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 16980386013) (lf 97868346441776) (lf 16980386013) (lf 16980386013)) (lf 3227913) (lf 7084369463003828371480))))))
set_option maxRecDepth 524288 in
private def p22566 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19ee368867b06fd370e2c0858508a137061e98d389b7f0edc1b34dbd8a8e16526ddc40f067e0ee4212465b8cba196a336c6ad0cd936e62d785ea9b6f02440624d81881a09746c04db58a9a16526d9c3a707e610726d8c5e11a8a10726d7c345085536b6655824a9b5710541378c809b530eac6d3c48b0b31030e0f280c288330e9418f84189b4b11fc25d4da38afe168a6d0c5ad1a71367e1fe8d9d867210926cdc4a71b2e11426bec2511af9366604780ec9b2f13842d985d08273119409c4ce781da339c3674d93882a364a6c0c5ad1b0231f26cac391072e364e1308c809b23100c1b34d8f87e634ca6b0c6530cb21b44347861b0d1a358407c4d8d9a66028c34880f90c4719743114d8b96b22d7c0f18b28884f0ff419d84269b130fcc1d48d33018a361e3448d858d6e182a6c1c57d0af211426c0c3211a7133d667a80f89aff16b46974d7d8b6a17526b4c37f0c0e1b4433d4d558ca61964368868f0c361a3407c83cb083934be12c8d2f1a7d353620583f31ad116e66aa861a8b6f16e42db84508c4318846a6827a9af7104c2dd826f0bdd35e61a4840106cd35de1a483669aeb0a7c1b14d7387e2101c32986850d8609ec20f851d0b9135c622f84ee9adf072c5a44d6d86920d8a6b5c68f0d1935a61d48d510839359e0768d6599fa1822675c0df014633ac07c4d63991a03122d4c47908be16a26b0c3750839357e61b8bb503aa30f26adc57b082615542ad85af1ab535760488d09868e34226adc5e91ab313dc27c84509aaf0f0c06a4d11881634426aac6d10d09344620e86850da2186c3678d109a070f0c6814d29881634a230ec3f90c39352e10e8d4a9a270e8c1a38d129aa7203c6a8c2791a9f1a346a6c68f0cb1352e1a383a30146024c06286070c121b44363861b0ce603e41e583569a7b0fbc69e4d49877e12bc2d34d479a7235163428d438da21b3a6a0c40509d6175a69fc40b0aee09642f04d3d8126346269dc0951a3534e6205857704ba178269bc26b016e320230ec25b0c39347668e86169a6b12bc29d4d3387521072698c5e11a5f1b3c3688d2d8ca609e2695c25b081a34a61f88cef1a2e1b141b986c70d0e1072693c40f1a15349615582da992b32542e34d238d8e1b12690c6c90cea0d5a68fc6771a3b1a3c36585c68ceb1adc33a4d1b87ee34661a3839d06ae32644074d17881616b467785e11a2b1b1436386d29a270d5c06286730d8e182230ec40b0b5a33bc36286c70c3a1b4c688c0f906fa1782687c5bb0af6343620982630bd5342e1dd8cfa9a130d5c33a86b70c2a03b2683c4790bd134162e3841d192b32543624d03815e0352680c5550ab6114267fcc9701d933f6363861299f70ffc2144cf98d1a1a3c35d4cf784ae320c67ac27919e7186c368865299e302bc2c3820299df16b42e34ced81be320c675c0ed19d3186c673c6d10c2133960558c8099c70ed42d14135803a04d2670c401053e0d92243c22b075e0322242c487090a0e6266fc4d50a0133762dd8cdb8b0e17aa0d3c12b034d336635d860d8d1e183266bc39505a917de0dd85f70c4d32f623f8cbc99ab120c2804cd3877e0e62668c52f08be11fc0c384b8999f11b42b24ccd898e068a665c47f030e18ca211c385070e108a664c4790a01068e02881a28cc71a0c3314cc785d20bd41f54cc581160262157c2af0025330e31385f70379330623084ba8b53148c25d45a18b420e1c2d44cbf81d2004a65ec02d02a518f620285d48c5f18f41858ca88be317c4003460f8c5e1afc32081ba85e332ec0e0413d824e04f2172c2f105ca0faa2fcc0c90bb717e430745d38ba60f6c2ed46a380660e6209bc127026d18ce016814e8bef1b0432145f38bee1a8a266c6bf0c5d0c2e2f98632805f0a5c017830b09020ad2265c4cb099a0faa65dc62f0d7e19020a4c4510026052422880130b1232e605c8206996f049c237813c8c771b0431d4cb582fe32ce093813b0872069a658c4cf034d18e635f8638995f049c238813a995b1a84314c6af0c5132ae26a81a6995304940128142994f1b4430d4ca388c612da638cca318e1329601184750285328e639850d18e923a60cd819308ca12da473c4830992142235cc6b50d6e195a211c40f084617a41f2830c8983130445388e9091a239a334c6b90d5a19a2650c40f07720d0421344c1898222bc24588ac8983123c24888f6897f130421b84be993f103c1dd84288627103c19282e1061d0b3e2088312859b0b3c1668398993b135428142dd8b7e16f422842d785ba0e1416b44d389a613441f54c9b8782036264cc68709371b1c3394499893610bc24c4c978c263256363868684ef087c13b4c9384d626021bbc37d06ee1782648c41105560b84191830e86270aac1894c8f8b7617b2199c40f06660ff421245d98b6a1762556c2e105ed141e5568ab902ce2af2282c50708821412646c61b0da2181a337c3c301b10fa62f083218c421a3c36b40db89ae0faa068c0db07120342124c2c1053a0c8433086c10cdd091e12483e9048d322e23984c709e9322623084b6990f087c13c4c8589ca13b42284c83881a037c1e24c8181ce041263fc3af043216521e2c25718f90dbe1a3836f078a0d5a407c407073a0fbc20e4805900a087410789d2900b203c105880498fb029c07c4c7b889610e409e4c798116074a63bc1210269) (q (ReplayFast.packedGroup 6 0x300213bc1f706ce0ffc4a4896303f601fc1dc81cb04ed01fe207890108521094040807f068212fc13b87e712ce25d401c848f157909de25f890104521f7a0fdce09120107de480894912c607dc1b383ff081e36ec646838707360ec413e81fb045216d43ee896f01be103413b86530caa1b44363861b0ce603e430980a30fc507ee11485b503f61f7612a85eb0fd225dc4b880a30c9f023c1fb854f1a2507ee114896f01be10340fd87dd19ba1fa44b8854f1a9507ee06f840d078a029c2b9861b0c3e1b4435b86070ce2193c30981fb0fc60584243427d86ce0ffc13e8c8d881e3672114c229044e1f9a13ec3670762258c0fb827d129130960488d1284fb240412d896f04fa1f6a4b7c40d0fce25bc04783f719d525ae20781191a1525962068cf292c70d9c1de840f07fe046421447df8fbe25942488c008fbf1234612473382323282309c3f70e650d9e0fb890106ce252430987df0fca089c0518d910c361b443038c8d07360eb41d189631c1625aa6c8c0df081a320c07c895d04b62acc4b94c8d9b6e03144b5808d12b70ed46c847df8c2607dc4a487df12011f76206895b0fba00e411380a3191a03223efcde90fbe0ea471387e912d32acc4a347df9bd2086c1f980df1c3e2acc3f480a31bf5184e0fb894906ce24044b483c30fbe086c06f8cf712ba2acc4b9825b1c1a33d432a837d0d8e34c430987e092d30d9c4a481f71202388c1ce83a512d138a61e185a292d30f0c6f48e27128e2acc4b48e0b12e1389e10d8cf69c470d9c1e181f71292240470f857f1566388a712c5a708fa0e62711c3f301be37a42d185470aba25c4684c0951a1138862bd85a29c3f086c67b89469bd30fcc06f840d04b6358470645f5812a03b21b3c36712a109f612d85710452103405183af04fa37a2003c0070d0617d21b3c36712a9383e1f980df1b1b10346c64e0d843609e26dfc247195704ac6554d6f81460312699c349080636fa346ccaf05ad0d9e0fb8949120203d4699811f1c1a2acc2068db30d1a1a3c35d86870d8e184c11483a707e6037c6b78349076e0d9c2a385950ae22562706c40d1b661a14368861b1a6935be2068db30d0e1b1c33983a707e635bc701c25b1c2d35be39989709a6b320c4a34d33920208a45ae436788060d9c658c08d01d931f6206825d18f92ace2098cdc955305f45554733868e02542a7835683ef07dc39988b48cef1a3c33b4961959a2aa40ae8ab28cd71b4433547339292240410d8949022a0ffc2078daf120238246b740cb825632c2060c0cb06ea03020fbc8b50e6607da3f0c3d3079203b23efc08d012a36444b5473392a224044a4821b080e0fcc399826b1be634dc029864d00de016c036896104fe1964347868d1b1e107c407841d0fc20c643f1839b1c161f7a4b0c3f3080e086c70487db129a0ea40478d331b121a14343868906f61b4436386b70cd6184c30580ed01960f4401c8307129613c469a47339292240410d85b50e66387c7068e03080e1fa470789609c3f086c701826f12b138760628e1b9b0a195a399c4150e6609bc4ac83f3080e240410d825504f21964347868d083a0dcc40786550d8e184c1e18d3107a603b4046894f1b230d246c846ad86ea0dcc0fd41f783ee252448086ad12a138661a383a1012a153c1fb83569aeb0d246ba4ce186923382356c6ad12a9257e32d827e8d5b101c10d83a71b661a34344868f0d6e196435d860b04fe19343ed808f1b12032c1be817b0b3119360868d3683ef252448086ad03ee25420fcc25904f107de10d840703ee257c70787e683ef101c10d8db31c2e1a1434686890da21a3c35b864d0d76182c1d3840703f2251c3ed81f7011e362270bc4071b66353c64346ad929210543568733821a3392356c95504de039c39989588d571ab43554e1587120e5c2d14e13880a13ac2e84e118afa12742cf4e0f811e02946c44363880a1742150c2a106c507e64a387db0ae607e42cc4e0d882615ec2f54dad8b0e36b46bd4e0b869215742018d749b2315746c84e098372254a701c94704b2380a703c3a31b6d141e5e5817d0a0d3816346868f0cb209fa13ec6d10ca61ac4303827d0b3205ec0644e039a9a1f6a399c255021a02ac20a8103081615c402b890104521ccc4a8814b074e36cc346868f0cb21aec13e8599092205ec0b1894b00922a620fcc0a503f205a40644c8d991a03e2700c09101d933d62068cf48d8b1654100c2010d8937fe69186549bfb0fe46fdc08f1b3235940624dad8b7609b40738dac87d3102c1f44df9844a023c2a68de7875e379a6fbcdd30b2934c62058d309beb16b46f84ddb868e02446ed4df3882a02dc073810a9be315346824def85c20faa6f6c097002537ae2ac84509b63101c1f885ad1b6137a630d86cf01f20f4c2f04dd587ea37526f3c0c519b216526f2c09507ee153c68442018d8e1aca0ffc1ff072e08026f1c6170d1e1b2a6eac5ad0ae20d1c1d0854b1ba937862a685c687d30fa407c4ddf8b0e36e26eec0af076e03526dcc4131b71376e2a583569a6f105469b4cdd84da3372679c0f919e609f26ecc0491935375e2078dae9bab0d5c33986770d8e1a3c35986d30d9616442ef850d0b85374e24d86b29ba301040094dcf83920a426e6c5711a2d341620383a707e234126e5c6d10c99372635985949b8f350c3584dc58552) (ReplayFast.packedGroup 6 0x129425684509d63119c26484509d5f12d42d34ead82da3012755c6650c59305e60b8353160531f606f8c7c9d53037c07c4ea7856a0e62752c095162916466e98590991311846448ea388861592311c6230d793a867488e9f992e107274ecd6b083915062a085649d3708442ca4e99815e036274bc2ab06193a5664285b30ba13a4e3438e2799fa348c7134e9181be03b2270c4e709c13a3e275833d0a793a361cb80d49d170f0c744c4b10b4d3a1e25885a09c6738cc1ab4e85805a054a556c32715593a0e2bd85a69d0316e420d4e7f808e034273ec57b0bd139ee02380d8871710541c9838b1cf515160e885449cf717bc08083ea870b0e141ca80d69cf315dc7164e778956114273ac3c301ad39ce1cb80d89ce319b43454e6f81560362736cd430cd616b427985df06f20c12735c0a50432381a734cd870a65399e23c85029bef37dc1ab4e6589e2177a33fc40b014a15dc33f86d70bbd0b2633382c89cc70fd4049855306ad39861378e5c9cbf002404c4e5d8b7617aa72dc0931a2539662d983ea9caf16b42ef4e55844a0314729c37d0b29394617184509c9f38642a78df69c9b3214725c2e305ed39261e785de9c8f0f4c2f04dc1994e350c6e08c7c9bcf08942a780931bcd34261d88d089c8b0ebc11287de9c8716b471ec5710bbd3366073810a98ff38f466c8c7e9c8315c42f04229843208a271fc2ab061d38f60528219019138ee23384ee99d70b8c1f540b9817233aa71cc3bb084938de1f9841d01be38d63428ca701ed367602583bf096a3672719c49b0d0e1072718c0b1002538be2b88e2d8b5a1782715c0e70205389e3f085c69c471b242e3456d85c20c322b3c56d0876159a6e4c3a30a960fd41ab8d1309360df46e443558ae60e8c1a3854b07ea31fc35886b30cf6126c15d83549c3f330c63b4e0b87a20c02704c48302a537ce2698502886b16bc2f64007800e10d265cc147197136ce3418db31be60a6c2a3836a9bf711c409e4df38916166a6d9c6670d06122c16383790b3136662d785e89b13361c2f44d6199fa1a926aec2e1061d355614f84b505ad352e2bf85a49a330a8c6b64d11811a0da2684c3fb084933ae0598012994b0edc68841f7843a07da124c29304911b461fb8d088d8f101c6c446c1880e355235fc40d19d51ade1fb8d5c8d6b101c6b046af87de3462354c40d1a9507e610b81f88d4b0fe46cc469f8366382209ac45d02691a6e1fc8cee8d1f101c6d941a38246068a32ec169194903ee20680fa8843101c21041438246050a0a0c1230281069609281a4834304940d0429d85260a721acc34706b10c06204830086af0d1c1ab4355868e0d521adc34706b5107e203841e8bc3102c2f040ff881a03fa07bc40d01ed03f620680fc8bc7102c2f145df8816177a2f3c40b0bcd0c1e2048306860b102418242ff88120bfa181c4090605192e32e864a8cff1a3c33f46178d1e185a2ffc6af0bfd198636086608c4f1b0431346938d821a7a1bfc6b706fd1a0e35b86b48c931b1c32443d58da20f52328c6510d511a06328869a8ccb194433246018d0618022f8c6bf0be119f635f86a48c0b1afc30244358d2610d21eac68107a90dfe33e837e8cff19fc1bf41458246051220cc407083137a605380f9881a03e220dc407083535d61d984011ae9377e05581048bcb102c2f24c7f8ae631fa1e2c40d07890a8620182a09a0f104c6834427881e109a13bc3c304ed186e1e0861a9baf04746eb4ce5882a339267dc41319f532f60948cbc999b04946664633825218ca647c413191d0a9614a82a48a8b0d342a2413b824e04ea0a8c12902a1054e09481528857103c2154429881e10a2212c40f0849053e094814e829b04a40a6414b8252052a1b5c34906d50d961a4836486d30d241b4430f88220c3a216c40f08590ad614b82b486231044188430d88220c3218ac411062917be20985ee8bd3104c2f445ed882617b20e9c12d03a531e60968c789bb702bc3374109882a0422081c4150205320620a8c80820b10540824107882a041a2f5c4130bd536ee1358df29b6f099c6ef4ccb8252332a199c3b9066536be05480d29b37168c2d08e110af2366a085c4150215367e15683989b3b0aac19582da8bf317e43484d91877e167e257859e9b1f371c2ca46c587e216b42b886c485430d242b082a09a0f16146834d878ac215646ac4d218b5e07ea270c4e11b85344606a80d9012e3742650c5531941259e2a989669a17037c6c04ca1868e0fe46504cf38cee1b2a66ec40f1b3d336e05780d69943171c04a8d2092ef101c6c7497580ae004a4b8c3af07f2376a4b7c2d705aa118423e84b892cf0fe46844963815636aa20ec40708391b161d386c48fd308042e3422d875e08b401c8491019233642cc47e7822234da3f1c40f022233923efc5710b5a0fe42a686c58d8a171a3eec40d014603e209cc127027116ce2d985b108a11b3e19482f68ccf1adc33346739b0e0302305c60b0d6e195c13c46198cba1862138c3ff04e1186e055810d0092034a309c6d108161b3c2f0448f881e33ea1b3ccf90b3109f6688837506e60fa213bc57f0b4d09c620781151b5d08a62b9859883f710541388cda80ff0d9c20783ff00fe0eec19d842483ef023c70e827e80ff07dc480894912c608a41b383ff03f601fc1dc84bf04ee259c4ba848f0396))) (q (ReplayFast.packedGroup 6 0x29be5328a6d035229ca534c47f0299299e232818f027505460c48150807718ac300803a94bb181402a4a5980e2035a52bca5714de29640ac8a6694af297452b816b14d129760af815714b9054623f802b02a13e3e26281a49f1b120c0a64f8b89e6219a645c02d0295298626184de9487096c12e897894830bec6454a3f94c228fc5218a6f02b205c45204a3f94c2055452c8a5d02be05dc52b8f85147d290e0aa815702d605b45348f85148529060aa8a6114ce3e145204f898056053a7c3c02b02953e160158f8388fe053a483c4110826244427989069f030e947614f7f829e00342284f7d80463da27bdc1851ef300ac241814e828307cc0a04f7780a206920a2c02302893dd620884130a093dce26381a49ee314547b7c47309293db60128f689ed700940a141a18c7206827b4c47702853d9e2638f589ecb009423a81429ec713547b14ebd873a3af27b1c4830a111a0634086369eb301447ac81ba94f3120c3194a6194c229e4537816f14b910a61de842894e30f0c2d34a6194c229c40b98a5894c305ac0bc8a609ec30efc1e1804e9ebf06a47aec01718ed3d6e019802d061d32b665684de9eb318ec0d24f57880a0faa7aac02508ea32ee0df8cbb02853d4e217843309bd30c601e8ba58cca180a5cdc3bd0232109a180c2a906320c02586c31d060528561d383a514292c1e2a181d295e32bc45868ba503b630c2578caf1160e07845cd4af183aa075c5784f51876a100c2ae8d6c89f713ec158830c9e9f1004170832709d20a8c17b4e59880a3962738c3a50632106a6e3c089002536fe1d2842098fb00b42f74371863a13cc1b885df06e60de420d8e7105fd0dc636a86d70cda35ac17f83710835317e246848b124d30ce10789dc982b15c46e34bfd84a20a325e1cc1517fa36e400885811b6e074c5e14c1582560944096824697fb09442d78bfd09db101427685d697ff0c3c281408181022d825fec2511b7216bc2f68dc30992135463e85d697eb002404d4be5864a109208dc11b091d2f66237813a83db153c0f64bc384a216bc6df85ec973f2ffc60281d903aa30bc65b8b96972b33f4075464b992e03ba0f6ce19012a19e432581ec970f2e1c5e181ab17292e760ea8b2c96ff049c09e8439087a2dfa5c5cbf5182a06a40d58bb91e16317a5bfc4030b5e370c2b08f4f0ba10d9e1b3841c9613062c09b4b05960a2c245fe81a917392c260d581ad17152c165f28bd9035e2dfa576cb0516122e7c0f28aec9613078c0f08b08960b30cc58281e717313d3e1c38f371ada11a400780111b853a16235813a81e7120c74240eb81d60f2c0794f4d8806139c2b085d09e9702346704f4984d225d27a3c4450892140a2f7c1530b0a120c2f74f45853e206a77fc0a70ae60e9c12e8eff1d873b0c20e44e19b0e138429c4f4387e2106a7a0c3af01893cfe1d883fb08513cf61e782fe9e77350c2ef4f3988ce159279bc0991aed3cd66628d7698fb0f6c1ee824a864309741908c7c9e670d0c25982da9b8f16546e385de99c30ecc6704d89834e1354267853898df122c63749759e4e25d2270c5af09c23622798c45f032d25d64ba8f27021202d40094f2f8086004a796c3a9083934362dd8d0c9d73039c0834de99d7237a202cc2b300b20c3a5c2c1af17093cae22385689037012c40d4f298aee36c2793c0e501620412792c5530d5d38ce1f78e329d573aac14e4f238162364a100c5950402172a790c0a31ded3c7e30086989e3b029477b4f1b81ca0faa78cc0a50d8d3c5e04a8ae69c9f0e847274de58742379268fc0931a3d38c605a8e309ac70ff46b14f1581220e8c06f8c0c90270e841d588129e27029405188389b8b10246e24c2587ee02946124d63867610aa19fc3b9067e10b268fc3f51a2530360538d631bd12fbe68f8356903712cc2cbc34305ad0dbe0d481af17dd0d660d68c0c85730e9c40d40c7868e0ae43388679093619ec2ed86b3018e0af42cb42bb8146358c3ee42b9868e0dbc1ac82bb018e181c2ed867b0d7a0ae215dc2bb058619ec3588596943b0f2420e481b87420ebc40d447d88fa11ec1cc481d903a0ea450e4f11824a06a409a4f0f98ba30dc0ee8bb49e1b15dc776ceed08353c2e235813c9e13016c0814f07814a0312679ccf319dd3c1612e897e9b1f16b46c785e099f3165467c841a9e070ebc3418d850b320df4062424d8b6a175c065824c9e030cb42154eff87960f241f4481f8a9e153440f463b8c76190a77ec3a71d3d3a461f98e909df7095c05386c104f13b661f98ed90d1d3be60578c9a9def023c3634ef58be6137a762c08f1d892ab62758aac8adb13f42b64ef39b0a381a778c3bb19b93bbe2bf8d489ddb184c3424d418b6a3502775c40509d60bda0f5c3570cf2192c0f54ee984a23b32773c0910d8d35061288d409dcb151c7094ee38a961652770c3bf095e0b4a76fc80f0d0e126c70c4edd88fe054a76dc3f7101e3b663438cfd1d213b5e0e8856a9dab348c2e34ed3811e08943634ed1811e3b3e10786c69d9b097c1454ecb812a0d5a764c5ad19413b1e19b82d699ff02441fb80df19fe25da762c20f01893b0e6e086849d830a641f542b98572165a75fc25505153af61f7841a9d7713f41864eb98b72203a75bc5471af90c8619085e498ff152c63f44d789ae069a75ac5710b293ace21c81a6895b) (q (ReplayFast.packedGroup 6 0x3a6a7ecc58d1fce15b41db900b1f8640aa6d3c58d097e27a47ec89208d7716347f3856d1736402c81c887f074e0fc435d86890d063fa443a857310ee08446d34fe7866e3f9a7f4c3b71f86213c2a68ffa8d77106c20c83171fce21da2b6cb9b20161634206833d0d763f9c81683f913160eac7f489cf0a9a08443ef80a70ae63a6c50286b10d66348c2e383cd0cf60a9c154856d13d93fa681e902c8d772e6c80589910b1a0cf47f38fe907561aec804868719fa41027f3cd751d8e412c2308fe69fd31aec1db8fc31736402c4f38d9f074e2acc7f446bb876e3f0c19e858d080231941a48b9b201640e437b884f07e21534825887720221aec6b58e7110f210441708f4f09f60b741f58059197d412e1db8ce1053e0124824c097208f0abc16a4ef980923be2822c883156621d2821cbe1002511a623484671ad940f61d390090d0e33f481e50419bba40fe0468e90a07b0fe481dc0df01dd3fa63ef89ea896740c4817439387260e1c2598fe8a073402c43e4d5d8652357281bc0df1ac325dc6b08686a06b094c5b0502ba056262a819d00b132d40c61128b5ca05f402c3f6502da016218a815c58d097e2db4814c48b09222492813c21104462462812c44109dd03fe05380fea047099c7e7501184464042810c6cb1ad610626c6c3f11b193b8e1d08ee2a03f0e847f9c54b1fe5407650e8e40a03706740c980ad1db925960538964a03306e44874345877a0d1280bc1b704fd188626e85c48847188407c43d9884613f419683d907b60c341c985e8a02b069c1275013874e4022808c4910b253b1e14f80491d8d403e14f82d6a01b35d414f8049066e25ba164c2c90d110a8e2b383e507b61504151846705ed402e10f8b5ca0130fc420e500784ae261a4afc95f0d7936be2a6821f04f2195c3418e531b5e0f2c67a4e5386ea394a667c365199e35da6f1cde301dd40160d88534a00706e413f4345868a10b2800c3a10a9e037c3684fff874e085c77d4ffb84463fea6cfc223124116262c48d9e943f15342a78a1e9ffb0cb46844ffb891a164a7fcc25b0ff90dfe16e83ea855f0a5c15742bd857a0dfa7fbc5711b693c063588da8951f08ac1d7857104b62a3a211c4fd065a3c0421184249feb06a45da4ff38ae6085c2ca44b788be12da7f8c25b04ae27827f7c9b7036e25427f6c25b13793fae12b89809fd3012c16d4fe7889e1592751c4371d453f9621e844d0ac928962a6854f14493f8e21e84450971162e222844d0b162fda7f0c43d088a12da7efc193197a06727d9c445052e112414c8fb29fbb3e2406c4df7874237da7edc0af040d3f662468b6c951f16543588ca71a86391c3ee414b829605340188484920f241c54741478086051c0c94fd784ba26027eac12d039e05227e9c3870712080a7d7c1951f5e06727e8c13104462eaa7e3c54d1f8d031612e80c49f9f072414742b385660c527e6c263191d36863618d431b413f2e21b81529f93098c1454fc7874e107434486831b0a395274dc5731d353f1603982889f5f00ac0a94f2b88723caa6d7c27919ea19541e98d231bc134b612d8d2d181b329c6a18dae818b02940628c0d0c0e0f4c6a18d389a5b08ac6964daf84b639041e987dc98530ebc1158598893f127c25485b693f715342a789fa97ef0a5c1a5839897c30edc04b8dae970f2e1c5f081af03522fda5f0cc29035a2f82746c3871d191c0e742813b08de174237fc12d0252081216cc0491f5e0b62379c6ff0e06004a2cdc6f50de6004a2c9c59306e6166a7e1c0af1cf51c4e388871300251c863908723002538fe1958e3e8fa7123424587d29eff04a47bf4f5582c63d527dcc3f31d85347e2a98d1e9d8b02947624da7874a369a483c90712153d7e0b68f5e86b306a41ac481d85722072114c3af0451187606f861c99f7104c7dc446d88da33ea7e0c5ad1a7d2f961fe8be490270ebc4094e638776388209ac3a31cc5048609081349bab102c6ea410f8156043a73bc3b11ced046e1de811a9c730ffc71c42a187660a827dfc21719ed3ef61d089669db713cc79e85e29943025476d45ed8b5a096c13e410f821e364a2c0c5850b0216dc6ac85ec85ff0c6415482fe92cf259c1e98ca09eaf039c20a85b51ead3eee08680ab1ba203627dcc34b052e0f0c2bd83989f5f111421e84bd1f5e12e23c9c54f0a9a1e4a7dbc04709752fbe2a98bee87f70ec41fd8d6c96f70a5414c83fd06760bda566c295052e111421e83b906820b4c16a804b09712586566896102d205d45bd4fb5866e3e7a632c295089a10f41db85651ad9318e6318c190a22319257acaed1622075457a4fb38a020c527d8c18b02752f5e3a38bbf89e61d4a566cacd17ae056c5df4faf86863e7a16cc295052e0f0416c4fad8bc23eae1be80f89f530cf47754fa783aa2f9e6018be7035e2f6a601c1a9035a300a7d2c5471f470e7c36845d78b6a175a7cac5871f293e862da83ea9dd70a5414c8eea9f3f0a5414b804907820b527cec3311d770a6414b8eba9dc30a5414b8ee09f37063409c4f99876a0d927cbc3c306960a5c2bf8f95815e0e627c9c09507ee33b27a0c22b1e8139de1fd836499f70d8415246b7894639da2e5c3a30d6d17162e283c90b9532ee1de8cfa8b73107c2dc80fa8e9b0f241e98d8c8cbb1d343a78450804b009465d4123824619727c8c39d1d85) (ReplayFast.packedGroup 6 0x25546e988b494a3294452983ea8c2716b412d80df084609ec1be8612860b19ac6a183049df70fd46cf4d1f843a347a760c3af04561652334c57d0af211446808668974f15ac7cc856495df2e345d3816316ed077e57781df17553a9e2428ea69d6f09cc10f88049d43023c35f4e9b963e31240f08bc69c93022404c437986920d342b54305860a0c0c1bc8e489d2f16ec2f446318c62198414e4e6985860a7272ac4030aba35f2705c57b1d15345e1b98d169bdf096c10e82788577024415d4dd3874e374c4ab90130a9a37c434485ad0d06256474d89689ba721746f787db1ba60e9c5e189591f723b7c4a3894f076e382c11189011c9b045c7e14e0b9bde1f6c42e8dd3178625641d383f3083a1a2434185711dbe253c2018eb70b2937be726885c9ba7043c45a825f04c6251c77f89589b7b0fcc20e4db58832252a6d3c2670b0e39726cfc0910d7d1bfe057857f0dfd356e6ad84b2866b0cd425784eb0a6534661f8841e99af157c66b4cf9825a04a40ff873499af0ed468c439386860e4a2a2c5830a89031e1d680c698ff0ebc72a4355814a0d522f6c3f10bd92fbe1d08c7e849300641244b678a760bac29a44d985c61362595c55d1ae92bc612d84f30bc91bde05386f6943b095c4c249eb894e16924f3c1b3043609fa250c4a1055a0b4a4e8c20b1df5184e30986528bcb329c6a185e30bca0f4c7d546c188de15aa1bbc25b0ca619643608d431ad628741bb496f8b5a082c697487f8afa169a3ffc3f1073a2fba3bfc685083d1de6232813c8eeb119c2b54771839e080a3b6c1d11fa903262d685c88187030c064475589a61402159c2e105651d361d480a304ba15dc761874d07960fa237bc57707d11b161da8d788cd3129c2d0464b86f6382a07ec0a301f9181e11282110ffd164e1a58ec08b230fc467744fb869a15a2270c329095b0b8418844918a9e3a6a1e6c4dd0b910eae10f8db486ff08942a686c484030d2420882e1064e13ec1004367882237ba191c29d05cf198434b42af85c20c8c74b42019e9e0dfa069c07900ee14f2066c201201640bc20280d306ce033415742cb8a9e38646e98592855f011c5cd8923044612443ba8777006e01d402f887d1292374409881ed13ea0edc04b8d7906ca151c14d82e705960a9c15483cc819b12b41b38075019a40bc02380d3056e402c2c684bf2052164418f8b66819b40bc1b380d307560804202900b09c2181c04680cd055d181e023813700be01d41db80d51af20d941ca80a9160e0a54173830f1ba21dc418c8af089c340bc06983ab201602bc270808d055f0abc37c86f7194913866ee902e85930c641648e7085970eac2c98669059512b68178367008e034c1d584ad09c1164643f8edf13ed1386100833d1dd6034c202900b0dee213c4a48137026216d4270887908220b8402c8013197e181a270c319165512b606f83f30c9610721e6c30f13d90d9e817900b13a240b481780d1011a034c1d582af87e63a82155c59106ad034e820902f01a601240688dd901520272069d02f1736402c100858d076e034c157904100923ed419b8d75053e25bc2a382d5095a0aac3ba87790eaa1dc437b83a70ae6084418e83f319f10abe069902f076e16347e1900d01a640bc1db8fc32016369a069d02f076e0cf41b3858d0402402c81780d3055e2e6c4f389eb13960e9c82942af867a3bac15784e11e8a1db2157c4b3067a3bac27583b7080a0abc1b3c049053e335c6ec42af8eda0f3473440d3a05e0edc80580af1f86034c6ec8d9e81a7402c8178201067a2acc3bf8571076e2e6c06984891d8e279c1d3887707e61074343868919fa1a0c6de905081a7402c817833d015e0edc5cd8367009235d414f8be10a8e0b542c986b3055e33f43ba80d30ded0d9e805902f067a2acc3bf85711736279c1d3836710ed1dfe1db877f13d6012414f8be1208d4156056801286cf0fcc1b3505188064142829cfb910ed414681f8d76a09b0edc74c4e73870e39ca817d02f1ac64132827c09106ad193e051864ea09b402c8168e4d1321193e112864ea097003c04c5041a016262a2d7c5af1e9a1602726c0a31da512b62028337009635d414f855905ae129472684ac8b0316042f5503d85c20162270c5af038e1382273c573042e139a81ccd311fcf3f9c13c503381160272818c25b138540ae78186569e0306dc13d4c0d8ae230347804db3863e0eac2018db28d53153c35446b18ae62182328c31f0841138619e84e11c25188e32886368c0f0d3c1f544e79906188c6d444bd84b609e2243ce9d0cb10f362d78d07097a139c23085d0857b08ac05183ab081a15c4606825b07d21ac430387dd079a166424382bd0c3d40761d386530cb2350c6b5901ca023073c04e4209825a04a41044fe78caa33f43f04fd989d60cf429c4cb18ab21512644c1611ef91f960db87e48d77024c4344247825a04ac12344b38b5e384a100c2012065034e1f980df009232c40694201a016080481686bb096627465cd89908d77037c1fa864b101d12ce80590310f6a3ef4100d00b09662e6c10089f5207a21ea2b6ccfd01dd08065cd900b0b1a15b47f386bb07f23f6480883ab13a2273c4ff854d042215cc10084dd129127461d5900b0b1a402434486830a9a2dcc6448b6d09163a6c4e850119396279c7fdc3a720121a242a68fe98d06)))) (q (q (ReplayFast.packedGroup 6 0xfe5338b09169900b623881ab005a0b0c15f803f153a01d45a54085876e35b201fc07300f62a82016c02d026e125a016c47120fa00b400c803f010a01cc54b4085807e2a6423a815508b206ac0c58cb7153e124c5528ca90b1e41ea01fc15508b206ac5928a9d196e060454a8b4f16622d242c7847520f632a2016c471035641f41918475005a2c945988181196e2d245a781e503b204f456e8b470876022c63c81fd013a02641db80d8805b0c8c23a907d164200b40bf8b35196e2cdc0f281d9027a2b6c599843b011631e404e904d013100b683e847103560c8c016847515320084028815508b20494593829d0526197c33285f10c06021401f80bd017e026456c402d805a2cb423a817f00c62b42016c475164a2b545988127005a32dc5a48b4f03ca076409e8add168e10f404580128647055422c8471035641f41918a9b164a2a542498cb716922cec5a74a9b86462a6c0aa8459092e2c8c83c4497a0fa2cb2191c15515a6116423881ab20fa32a4191815508b2125c5978b25196e2d242c78b4e965f2cb4591c17f166a163c65b8b3695332c8454c817f152d2c860c2818b16412b4e22c863095370cfc23881ab092601cc54ac05f15a9124e54e80631529051626686990c06051424b8219007d0cfe1618019067d11c683e8b2308e237ec59f447188e241f45918ad3031a2d040bf8b2f08ea124c229815515360b0c59e8cb716862cee2c784970d2e198451d4ad3a0fa04dc5914471a0fa2c8c09b907d16462cec65b8b4309262a6c0aa813d08ca11c45a08b3f0586146c51d86630d3241dc24c4a3b803228ea249d07d1646299c5a0845320fe2cec28d8cb7168604dc0aa8181165e2cf423a858f09261a542668f6b00be2b4a83fd07d16122c8a6d2c1871b4941f60d68b44964f2c9c0d68b3ca0f71a0424b50798646125a83bc58f167941d6023866e9e2b04640664dc981223722757c21d1ded391e08a8d368bcb096c2f24e41877e15fc75746d584ae085478a466d8afe0f0c13b8cc10b45106e7238ebc878f0e9c18c83c7060219ac33686850daa106c1e48e40878f0e9c2b883cf078e3bb26c7c54b0ae2363a2f0c0df084609ec1be86530caa350c67e87e10bc1174608b8e7e85cb100c1a4855d1ea20b942e8507384b6383a82ac57b1cb9413e08e8c9e87d3028c06f825b07d13f1e1fc808f1f8d40961fb904e9f2b08ac7298f409c4719d41e98e229c3709fc70d80c09d7f15ec7304e6988060faa2f6c0df0bd9378e6538ea8820b039c055810d02093546055810d1c55334e06f825b01de18446538d431d520df47164c0d9bc633ba5eec0a91aad2ece6708f451c911f7606f8ebf0fb90b6e1df82da971f0c2428241ff825a04a40ff4a3b88aa39a20d1c4cd0c7232a421981a28ce719cc20e4a258a9e08946fb49fb9aa225da4fcc12d0256093a0d9c1b312151e463c9879092d3104c7ca4955886e40923d4c9fb141a154c4fc47918f22154c3d44953944a28ec2a98a2292a302a482a41f992a207e45cd87da9297096c06f85ad1a6211ee1be8cf483f3254442e8339129207e44aa83bb1ac6045445a894b011e33b423d894692970fb4273447b811e1afc5598958884b0ff421241f983f20ce608e8d6283f30ce44ac885d156607e219cc85d08f6252411585711296253c19c8d08929702441fb854f1bed11ee199847b1295139e19d842488f725244a9822b1ac6045442e88b5181a139c4b48958859b0ef408c8fc2854b11ec23e82cd054a0ed425f4b83897612e42bf8cd286df01dc031810286b32e0c1b7835917b92e0e5c78bb303562e0a838cc3d176a05645e9506f98ba163c62b4285850a2d62836c25f18f141ae1318bc2a0d3082c67b45f587ee17d2833c10d12c541961e18eaea0c70fcc67650618afe080a1e6c3f90799417e04e8d02a0bb02bc101905b8786368c13b84611dad2f5621b847f0ad61692540ca8102962f5282cc20b04f1415e243827a9d3b0dcc74e50538b5a40ba828cceb08a141262bb82592071411e019814ea083086c8014e47860a1a121bbc65306ee1ad46a183731c8d40be10a8d2ea05b31645da81ad17e125961058964a05313a422842c9874a0aa4164462f8c5e068a809c2f306d5403623f86329fab2b845af81e516b13dde23182a494c313147bb442d877a10b2012c47702ae009231fc51114c118de31b863f028600140d246bf84b61afa783c2151e0d0d061a083b9084910a608c84289f5709a45e14f4f81ca040a7a6c0ad021a015c0814f4580920f0414f8ce1066e4122585cb0b03c2076c61a4b0b962607545854e3595ce076c5ab4df995960b0c6284deb88c216742b24de781be38d420f4dd3824e04a40c94dc787e63a4467e8687083d31f61d38e368b73037c2dc4ba5921206cc4a84b7f974a0a72013c0d901aa009c6e346bd808e04f40c9469f869e0d2404e45ef88063d346f585d08bb7114c23a82c50a32125219fc4550c62048a116ce19012a19e430c80ea83f3251c1d781f90453361476241f9928e25247df88b501ce15cc052822b0cae1a2413c827f03f21a3c12a81b112b225442dd80b5011e08a4480822d0d3e252c08a833e8453251c2b980a5129202f47a085db0d7a08a42448de71bf206544a7895716fe36e205ac5ef18fa02d40854d1d8b5a0fe468e86a48283057c0a04a5392a2) (q (ReplayFast.packedGroup 6 0x3e446cd467f8cf6105c382805d0e7e1124222867f0e261b8c3b48fa909fe1b62389cca11b591b6620b87050db21b8e06f825d1f7237043a68de9074a1a143718fb50f051b6614a801113061da42798f510eba027436c467f8cf6037c02e87531b021cda33dc4170e0a0174109873f0812004400686ed0e4e1c4c2bb867f0e2a1c842d687230e3e373c19e81c90e2e0aa41d283191ce23bb4543868504aa19ec17e80a50db51c8e2798e570dae35ac4bb84190db63ed438b47218e4e1bb439f82950892004422287230e423d447d484ff0e3e027427986d9812a2c7233fc577082e1c1412c867f1f6a1c5c15483a5063239c46d886850e4619ac6a18fa91db61c7a33fc6ed0db6163c05282151dce1c6a2c7c295002202641e7c4011f3101762dd8449088a39f42818dcf067a017403b8b4f16d1017622284490b7639f42818dcf0426003402e905504aa105c382873f079e33ec050870f0de23aa465386851ce21cf21e7c33d1f5216ec82a8255001a15ec6878413082e0d2c08f858f01063d845a08cc701ba1b743878e0f1b1a1c2217ec117051d084e39f82fd1d7e34dc39b829906963d5c10986f108921134222843d0cfe0f3c32e467f8f02043c6c986eb01423b421e7c5770b5a1cec130810f0dba25dc3428d430bbe2efc54b874685ff1bec1d48fb50db1084e69b873705320d2c7ab8f470426414c3a9421385320d2c7ab8d371e8e105c3828f3f16923ed467282550ea63ca42d68d2f074a084c39742fd889211147ed82fd0af6140c6bd42fd9fb6044c08684170e0a0a641a58f570e7e112422284ff05fe1be4370877d0f021dec7ee83a90b5a0c74279868506e231a4546830505fa01bc33f8dbb0ead0bfe14c834b1eae043471e8adb0f4a1ba4384831d09e625dc6348685066e01bc3358d430f0e36ec17f8769079e34fa56dce3d082e04343828011001a16b456d8aed0db21c1c20f83a909e60dc43428c69151a0c1417e806f0cfe36ec2cd4adb9c7a0a641a58f57021a105c3828fdd0d0a38043738f3f063a2b6c7364e3d821a105c3828e3d0e161bac0478b25083d3f6e75f833d052a044c08684170e0a0a641a58f570e7e3f6c3c086f90dc21df42d68fdd0d0e33f469185c909b60bdc20080eb01221dca7edcfdb0e7d3f764bb86e29fb73afc08684170e0a0a641a58f57002200340308dbb1e7e3804384859b20a61c2a79fc6e90dc61b7c37586851a863f02700c9770d0e33f4635c08f01d51e4608e8f3e87830fcc70042d3889a10f42b1879118d501361e08295052e0b4c16a804d1fc53d1e224844d088a10f432e4f3d89de0bda78dcd150b913b761d98403052a004404c83649d63045c81146e58dca152c3744ea78f2e152c3d642d987823f0c16c4dd9821a02ac6ec4ea18a961d0258dc091163536666cc848e9d271d2c066870e9d1304546b14e8197e230440d58c5898cb1004632496986960a5c1db89689b330e1c7a38d989cf702443a04e3d86320c743c58dcf0f4d37f622484451f9e140a57ac269152d2bb618c831d0df6373c38341df95ea2bb40ec81dd03bd367e7408ea88e430a54008800d0e363d4439047059bfa1c141fc83f71b3d1e0e14a87831ea21e1a6fec3f11bf92d260868b489c37151c71446e39ce2107c3718317063a3b843734dfd87e60fbc6cd4c8d87fe0eec6464dcf86863b826d6c2950f2e3d443d64d9f852a1e7c7a8878e9b370a54008800d0de63d443844d8f844e400a674c2950022026473b4ca99ace35ba64bc5b50b252eae08f900a8b1f2acc730858e8bab09647944593882a039c2c9456984a216d414a844d002210f42ea80991cee15a257acaed15ea075c0ed8baa988f111400681c3029d2d1e0898b46984b089472d4bfd875e08940fe4bf7880635b25e6c977011e3a4a10cc2191b1d2dae1088c3c96cb40241b98e2c96b713cc5b84b55994a26b25a7c73d06321cfa5a6c16b17992d2e0c98edd03392d260559074968f09845fe4b43814a3b4220dc31d09e6106a5a0c1c7096214f259fc08f1c352cf604f8b12967713cc6234b3785520c6c2798f3d1c792cd604783f714492cc60478b30966705646004b318ae2087c81c4ae3843a2b8a584c57f16112cbe2bf8e8887cf0f9c17b4b278b0607441014b25992e03aa591c1cf20c12c86049854f018d2c261dd8e8895c7037c67a4add84a636b256dc0531b752b661158dc8865f08740498d6e85270cbc1494ad5882e07e2351c6a31d4d2b4e10a8c2495a3037c2e540f981be3a4467480f8955b0d3c78d40db81b6093a552c1891f092a8e2028aac9543150c63c4a9d815e3f7254dc57d093a169a54cc57d0af218f629e8eb10a7516c62d8863c952f0724089828e952b094412f828c8d03100c1da855d1b35180e08b8dce8be3045c73d458f801a004405d8bf6892f2f3c0b78bc889270e7c1ab4471822e3f3a15dc0df07460aea216c3a91d890806200820086470fe47504293823210b211ac3f71b3d07f606f80a31bf904961198235198d00b683e8b2d005a37ec5b2403f88ea00fa091c473092a1a5405fc4cd024500fe24a8681195100b683e8b2d007e00dc0168b6108e206ac3bc8b4d16b632dc5b580bf027a10ec09b817f024a07645aa4125811631e404c822f1ce63f6a05fccb716d62d6c0f28ae2807f00b423881ab092e00fc54e8f9b1545) (ReplayFast.packedGroup 6 0x15160c48f888a0f15f423f8a7089730fcc6cf44978b7a1512213c45d1d560482210c45b18ed0fee60b8c2e87d30fa41fd850702f205dc55843fb87d22abc5e4817b179d0fa61f483fb02c2058c56043fb87d22ae40b48c0087d3057c0b3816515790f161f483c515de057c0b38b9287d30fa424b816b02e62f2a1f4cb7716ea05e45bc43c582ae057459943b19586056c5d641f583ea2e6216cc45b1eb90af61f985b8855336ac1cb8d7a8433011c73a411b82320d1204dc09d002602b4652405d887a111422684490136197402e82190de2046c154873b0bda0af45598752857b1cec7df87368553026c224844d088a10f432e82a902361cea154c05d0432026c378811b05523efc15e82d915661b6c4a5861d04561b9216cc3b10dbe37243ae42bd80ba08643788fbf07f2046c15482bd01be0a5473b83fb011a151c076861d0c2a1a0c6c28f950dbe2acc37542bd81ea2eac3bb42a980ba086404d86f102360aa43bb879f1f7e1d8425c87a304b636ba154c05d04323c5408dc6f10136017408d82a9057a11242268445087a19741e2858d1fca1a3c3438cfd052a3b7c6f885ad0fc20b643cb43c58b1a1e7c7de8c650f1d0b661db8d10857b3f3413182a9022e37f2154c05d0432026c37886dd17fa3d1a109c3f31799046e04d86d9089210f433f409b9f52026c83582a9078a086204dc7470e7e017410c82a90136112422284ff0de21d4c3a2858d00220e9c6de86850cd6350c59b83e90e7a0b6476e821281370aa402e873f0892111415e84ff0842109c04d8b5b0e15026e10c805d0e7e026c08d80cc81370ffc2c6801119d2026c2b487810dc21dcc279809115c9109e1ff858d0ef6046c2b44421843209cc1e2c0cd00b90af66cc82a9843201742138421057a2acc3a282a90dea1d8c2c68011159a3c547f0875919d21b7c04d848b16361d72154c05d0432108415487450cf603742c68573078a085c30f86830b261c1c6d48acd0df5164e02e82191f7e0aa225cc96920021e3a15ec4b908421e6433d80dd055201743d383ff0432164c3c282bd08521b9a2c9c3330f3112e6224844509fe0aa4210821900ba1cfc25c84f30f460cec39f805d0432109c21082a90892111427f84b909e61e8c385858d00222b347f0878b0636122c78a8ce90dd6026c3cb8091163112e625c87a3066616347f08c6f0f1512e612d874518c219ec1198c5a85531084213821900ba1cfc22484450ef61ddc154878109fe13cc3bd858d06661dbc7f08c6e85531be42c6840915661d5c2b980a717362b3467486e10ede1dcc40982a9068e35a473544218842109c10c805d0ea62acc39d8fff0e6d1086213821900ba0e9c39f84b9063a10843428af10e7512e62ee877b0e0e1a3c3428bd70bc9109e10c805d0e7e1124222906b09fe109c378811720d61634222843d0b26070c623807d027612e45eb89610e55164e1d38dbd0d0a329c12887dd0db9109e08e874487d31cdc77f875285ab15c41f4421985aa1c3c723870f043204541c484268ac70e5c73042198e1e086408a8daa876308ac10b86de84331c3c073867b0ac6105402e858d0b160e6c1d88593022a364c64086e10efa1d5c3b9878104aa08622c9c05d0b1a1c3c20a858b0762158c139870f01ce19ec371805c8ac71c3c20a805d0b1a02ac2b182d5077a1f9c2c542d585aa1d122b1d0670e1d0b5638782d5021e044c6ca805d0b1a164c2b18b470f26098439f8449088a398454b850917ae31d22b1c44d087a2d1c2b145939b260e2437683ed852a004404c8fe506d10d2e0488e3285ab1c3c39d83ed0ea60d2c37683ed00ba10542c686e907660b5405586f285ab0a5414b85931a6e0b546dd46e986960fb420a805d0b1a1ba405583b70de7043469b858a8dd30d2c37686e90e791bb62018c968dd31cfc02e83191b7e1a146a1866b166e1a4432d86890d061a1c691857107da112422285090de23d1c36e874707e603241158c2904fe136c244900486970fb402e834b0dd21d3c2d68ea11a091ba6226858d087a158c75386db021a2dca371c5930db71e043cb87ad0e162b64375459388921134222843d0cba1cec36e90530e6d0fb637185bb0b260fb402e83a7083a2acc36d86890d060d2c008800d0df21c2437a901f0de51b6e36d87410dc716ec20085928db716ec2c983ed00ba0e9c20e86891b0a1a1c24d834b15661b6c73589710ed11b6e36d90670dc11b6e2dd859307da01741d3841d0d121a0c1a590670dd23fcc36f42d580de019c16a434b85320d2c7ab46d987fa375a33fc4ef16f5139e1fe904e80bb01741fe874b00ba0eec273467b881e0a641a583ff1f41017602e87448b373bcc32b43e187fa045464f43d7860a1dfa17fc57b1d2d017602e874a8427026c109405d8de20bfc1eb805d015e0f0c52c8d0280bb01741eb8fb5011a2d3c6e343d78e7e105c382805d0de23f743438cfd0b1e037c3a083c10db9084e2798ae51cf61b7202ec05d04260bfc39f86ed082e1c141eb86db0b1e3f7438d83df8d0e02445ca43d785323ed47cb8ddb0e2e0f5c1ef83e100ea0c64528405d84260bfc20b873f00ba047c7da8f9700f21c5c18c8a8880bb084c02e86ed0e42045c36d858f0752259c38d42ff80ba105c39f8011001a1c1433d867f15da1c2c2cd825d0aee1b642d68eed074a0bfa36cc4170e0a))) (q (ReplayFast.packedGroup 6 0xfcc06f81d912fe3b0c6c086ea83b335044bf83f30aee3b0c77f8321074a288c27884f314220abc50c417983b205e213eca990b41076608788c103b20fcc06f8f0504fa16b44d941d99a1e043c20285b504a235f42eb84ed0aaa139438c81d913b61e5c3ca8c851b0629c461e84a3041a24d238cc4e511a21c6438d8c851b0629c461e84a3041a22a20ecc2511e0a045c5b18291038607623b8c8691c021fca2bacd3700c236ea182c31d0609158e3438dbc8aa3044c69b4549956626d2243c39519b105e668789b481c3085412c83a904f2038481740fd89e62c32071c1c902f103861e484868187158c6d540158ee2417a003c0a304b616b46f785490aa2087432986550cae34c467a8ca70bca348c6c283730aea038407180fd0192030c6b784c30042005400347078b5a3c6c69c46f98e0e1be43da497195962ed40ba8c56878b1dcc0e38f2f010505460a883c48ce70ea4339481390262ec20bcc821175a2e5c0bc815f17822a945be472f8e5e30d45d081e31875075e0eb8b0492d30544480472f8e5e2eb40ee8c4883af1dbc0eb876892c3187c2d945d39e1632dc2e9481d85e23d923b9c2990ee505464b0881d02a225a4602815717a125a60ac8b4c92c32eb45cb817702be2aac0a88b7c904320745d68b9702ee2aaa40ec81d158605ac55f481d82e23ab2409cbed035230223c9cbf11fea3042186c29705320c3402e45d784a2175a3c7c53908f214f23b9c2970f2601723b4c7690ee61e3c57547d9813e412c3ec480b84be3f3a3f4c3491cd11f9e5f181af17f11f765c4879f172d1e4e198830e8edf1e4c3b747d98b6617ba334c3c3153634043348e288edf1dbc5c64783876e1e9a3bec77d0f051eb60478b128f4f37ec65b8bf68f4b025404788208f4732dc6b6479f835206ac5e247998992148c66447838f062e423c9cbe7170206ac5d4478f8ed206ac579470996161c2457b478b82622e5a3c3c3c30a8e368a3c2cefd01dd1e0e60981ad17bd1dce0cf81a90ee51e0674d877f8efe078c0f28af68eff2c4c0f38bac8efb1df45db81a917e51df60d58b848ef72e7c5f481a903562eb47858c448ee71dbc0f08afb035a2c023b7cc0317b51da657e8afb035e2ba23b1c23d198d1d8623f8f89015e376c64d84be83b31d840ec906d154210ec09d8d8a83b32d645a981d503b22d7c5ec8b288ec33f545ec8b5916520784570475d8d96185c075475991661f645fe8944887b10f448147578b76341a3a9c401076a35b23a7c3f919a51d3610887de8b0316ec2c046bd808e070c35e819308ca066a3a5c261152d1b3e17086ce8e8f0f2460a47458afe38a23a0c2591e191cfe1fc8d671e8106ce0db81b28e7b0fd42d6822b0ae2152c3f48ee28e7709ec32986590e6f350c6b58b648d471a8c102472f83aa07645e3472b811202722cfc3bf0af6167a393c6b70b411c8e1fc8e268e43115c0ba8c768e3f264438bc8c3135a26047c9886a8e2b10041b34713876a0e6231dc1ab0cf618ec0df42b9903a0ae41ce83a310491c3e11289b88e1718441ba8de28e132eb40eb8ba08e0f0254047880a8e0b07645ae46fb814a3b3a37cc09310f51bd611280930a9e2c42379c46308c235b2378c6851b791bae1d3839d14511ba608b8ef88dcb08544fd46dd823e2d8236dd071120118362a68de10d961b24306868318fd1b5e12a82028cbb00240a946238b4e29c41dd811e8b8711ac79845b98a221b6227ac2791a623a7432c4477813e3a92226ca6b14c6056c522443d92220974451442b8b9a38ea208c1631ec90f661738494865b180432381ba8657149c2648502864b008401e42bd8b9a0af2189c4771eda188c27a42bd88ce0de207dc2bf084d013602e804d064e0134224844d088a10f415e805d05320a5c187805b0e1e01342dc8753061a13c402980fb0e8a16b4189874b1dc21cf41d286f11b7a38dc342837d1e750c4e07d8745009a16e43a9805d05320a5c18684f1074e390c36b8d6b1b7a1bc2169cd451c850af6775865c81f70134778805d009a0cb4775805d009a0f643a9874b052e0a64196830d09e21d3c2d68e430da6348c15e87410a960fd407d42bd80ba3ff402640fb8b86136c5bd404d80ba013419283fd08560174026829700c20c4a026c74500ba1b6c029805b0e1e0b4c02e86db00b61c3c0298745057a1cec195874705320a5c37880df08221d2c749868f18fa01bc34286890d160df4186804d194e1a0c35584f10e7a03ec18f848b1b5209d4290441180ba104414a8f511f2e1d047c987368db7017414c829706520c3a195c05d06521b9215ec74500ba0a64374870f057a0cac71f8f9f00a60b4e36e83a9014638dc37842bd888a112402e8299052e0af4280832906190af63a2873d0e8e0c7c374870f00ba0a6414b8329061e1bc402986db057a028405180a704aa1b7439b8bc319f625a416946e980ba1b9e02d811304c23ae2372c299087a11243a282950e9e3cf437884010e821b8e1ce89668dc304c449b437784b60dda36fc1131e911b6e1f98de6884f0074213434b873a0d2a36cc3f9019119fe7d48d5a8cf706ac53045bd8746409229fc53f1bd515a62de85688ca33ecc02e461f8802335a2dccebb00b9164e7ce805c829307fc0a442ab87420aaa126c251049912461d084908b070e94328404b80963cca2b4c5831961) (q (ReplayFast.packedGroup 6 0x4341e1805f1cdd1d463a888a9809a004a351c3711de20dc435188a90fea240e04a85b5120522a61b886a30b6a024445489039dca346a454c5750d460dc42da8e130a8e2b4c4c0471985be0c42351c6a30ff602444dd8b25101d1a8e35186e30fe91a8e04883a30b7a22a459290088c97087478e437191a20dc22e5c05b1aa1166e10e8091207209e41be859a86e30dc435189b686e30dc4149864b0b961a8e407868719fa025407545cb91863fbc2e5464b937a328446540e5815610541e1810d1f761a8c0728f0886e30dc432683710526192c38c880f0d22196c54490411692240a477c25502091c665448c930209192e4de880f0d22196c8208b49122118461398259148622ea1e0c57f015e1c62190c57706410dc61b888ef04e60dc408f82930782192c40786910cb602441a8809f043a3534308827e8c970cbc46143c1937a33fc46543718526192c1b887f5101e1a1c67e86850cd62a243f58dbb0bea014c1e880fd00b61fc21b8c2930c960d4404f809115122af44be8dbb00b6203c348865b0d0e33f404883f70fc20f041e88371043a405c4a6497d901e1a1c67e809107ee08742fa87e11dee35341e880a104aa0dc466c805b12f92af64c08dbb043a016c28289a509e62c3a325c7fd157a26f44c48dbb00a6016c407868719fa1a1433589ab043a17d418e864b1ded2afe2028e94957b024410a80a50d8e26f255cc8f51f262782535c0ad0082036236ac25b0bc1184613a8ade8b7316b430886190b71172e12d80950bc112161cc8485208d16f61fb85cb1c4616f2305c09514d517a612c860b01be1b546f488268bab414c68585e90ba91a8e05583c30afe340c82f8dd9069e022c3514ab18f0e34a2231c463097516e66a186cd0b72178a2d3c5a31982169a557cfc111752a661fb85531a2e3b2254bc2590fd52a3606f85f4802b02bc2bf801486af33cc1ab49678746259a544c09514a1182e12c860b0f9929c63e68227116129461059048945726ec3fa87870c39289e2bf905c8bab1f1c3e787cd0baa1f12305c0910746182a149c2931566289c7c98984944f0a4c5138a5114560a4c5388a879942231a538d067144d29ae2a9872294c326fc0dc890c94a315244634a45930a320c4634a2b852626e2514cd650be9289e5598293012a3adc1a88b3c94473984137839719b11c7e13780e7049d0a4e1498ef10e3d286610d820b11490d6e1fb809506b525a6129813b19560d644b44a118e1a1142368c5470da125ae1058802929f0d4404f8273023e1d5c3e2809504162b7a3abc091043a2b7a385cc95201117a61ce83a30f8d0a4e4a782930e3d15ae06f85f50e161b42149c3510af616ec2f48a1112d615ec2dd85e90786398c2d3856b0eae111c1494a11886e10e4149c2930a05276e0dc88a28e3f253c38f857b0786168c2a38d3a936b1b8c46449b39a6a22d21f1c3e302051c7e4a7827320ce0d44559871e935f09cc1a8871e935b1c8c32a496d9df6277a40ac3191029138602d84e0929f3afc4a7496380b635724a7c8d104e6047c49ac351013e3c5a48bd069100523be3e18ca10fe923461dd84258676109230ac96711e50cbe06f809107460fdc07686151b0a0cba454c55313751fce83487ea8c1708543058f0685ab095482a427193621fcc454827105aa2344559897e84e326c43f980c30e3609c42dd826f0bd60e1c66e427184e226d472289b28c1b087459f458587f2023c30640c381862e6c38d45498222258a061c7f313621524454871b018623442c289b504b22cc22c2c0e707fe103c1378db9191e0e1c1c6858517ca37ca468d069118115263f989b10e361524723897e8a9325fc4548ab305ab26d469688c0818726c43f989b311520b5438d822b01863a242a48cf720a623ba2a4c9db12962342061c22b12fe33dc460811501850b560bc89b113661e142a4898f0fe616b416a88c11c8e26b2454c785131d0d1608b83448f2f02b406c42ad855a14223cac263051d1e1638d8d63023a1c6a3b8cd0b13051c6e0bc89ac8e330f0c2d280d7154a081a276c0491f6d05e60bc88688367099c82a41798ee205e427681b28b8b138c81441b38b8a06ca375c21f04fd171632688c0836706cc2e245d7835a30aa2e2c98f0b8a419c46045c5936a26c42eb8e16836706cc4c785c5136a25fc4b789b28d5b372c6b586ad0839171675f88c08367263c37585c5039601fc0d98b51021a2302375c98f09d60cf45a0807f080a16d419e84eb16821c0c3758b5d175a043409888a88dd7086c10589168baf09644bf45c596922302276c17909da1dc2237c46508de1692276c5c509da263c55989b11c0626d22e2c4ed131e25fc6418ca70d0a1a3c4d844ed89da2acc2eb84ed131e1714334c57f0dfe3ea46a482770cd20b8c2758405067a3ddc17b45d7931e0fcc4d789b506ee096c780894e8b8b26d42f689b289db263c834897e862b032c3c941d9862a01720bcc771021e23040ec81790bae1bac38c811704be13b44d985c513621a3c2a686871a4618844a745c59446289c4a9896d0d1e33c434382371a4600b42e2471981be0fcc758878514551bae2eb8db71369175e2eb89b30b5a37c44d845d784a213b612f8117051907660bc825f015e41840e7811720bd05e60bc81d902f225fc4da906b13663fec4d844e584c611c20ecc10f1182) (ReplayFast.packedGroup 6 0xb5612a88bb117e41646a7858283cb1a1c2c188be81db00bc16a88c301da0de451840ed805e07f416a88c3017a03b40f28a2b1471079616a81fd005e230c07687450a8e18744de40ed81be3fc413683f920d227844a5861d0c2607942dc80ec85ab00bc4618ab320d22602136d06913bd07f601781fd04da0b54240c4810ad61fea240c5ed0ad61ff216ace010f8509b646182d5014609b451c825b15c50de63a78a3285ab245c515882884db3fb419141fd805e123c0fe826d05aa2acc3f942d585aa383a136c1fd11922acc136854704261f0a136c7c30d8a023424088ba83fb26ec46184a104da155c2dd841306f21fd44cd821d075a07f2136c26d0b670ed420080878d8a3cdc79a808720c112863fa8feb01be028c2508cf48b37336c04685979d2203e467e83750ac515ae0518eae891f013c38d4487843a0d2a1f0c96f130506e61a4861f0802015e16e9050805f0f8402b804f0e36121c033856b07e600bc0558b49021a19342e58ce500ba09540dc848f09ea16b44c3448f994a086c39641b992de082c2bb83f304f240e432c808d1ad6186c20e83a5134100be2b58597091e1fac69b8dbb00de01b402d87d10fe200bc3fb81b9063a307a247c4150fd615fc05b826b1b7632e402d848e8b2f25bc3fd456b8ad619343fa456b8ad62d240868ce51486095413c86531a86324c7e089ba8ad7209c4b58d7f1005128610a8980893b15fc67144879c02013c02b871b090e0dc2247c3b5069215fc1cc8e411c4a0ad2243cdbb00b600bc10e8486805f36ec02d802e890f177428289b7167626921b8c08f043a25f41a5cfe71a6209e41be83731c390b960478a50859b1bfc7cb8ca480af0f8402b402f876a0d2419e84150afe02dc69b8dbb005e0e62033c41501ce16d41724057809e0dc402b8fa900ce0b342ae895b16560ed430f8e131c2202342d987a10f120fcc1d28e9f01d5019e33f842d02f21e3202bcebf059a09cc02b810d2069015e1da8349067a1054243857f016e34dc1358dbb07320d2c017c06700ae01b4247802f056a127429d448f895e403a243c9bd090e023c3fe448793121ff4240c2151e310dc60278371021a419c16680e71aa23d343a8805f17c110b61da855d1c410de6200861f0b1e0ed41a48ce1053e0de48258451176633aa207c3a50fdd0de619b84a086e3013c75f82cd0ffa039c1a4840106e20de469b8dbb00de26f44e189ab063a08746204379937a25dc3448d85085a26221b8c41500b60ca44b184ad09021d521adc4cb09dd0d2e02d848712c50b360bc8a20844f06dc13a86c7146501fe10e87ca809f0d2c1138119077a123c03f835b04b6037c03f8227009e2a2454c85f513c633f416686551c1a25021adc22702320ef4247807f009e0d6c47e829315310d6e113811900fe013c3268ce504aa2a2454c89e28697013c04a807f07ee0d2c35f87f88697013c04a8351013e089c139834b00fe013c149835a8697391c402834a86b7166c3e5434b822a2b7a113c04f044e2a1c113807f101e1a1c67e86851a86013c2fa83d31a7e15d44c2432f84b2096c46a42bb8bda2712149c25b118d03f64df80fd1351089e02789b880ff013c14989c6809f0dc4778822706e21a8c027807f19420aec1a88669135d0aee03f8ca104b6037c1e182bb0afe15ac2fa8a990a8e33f42d28655096209e410d893a8577096c7c98a9913bd01fe1a8832f00fe19a41a588f3043625346a9407f865e0d2c15d89af02aa09cc40786910cb6279c03f434b8b82154c34d86cb1ad619dc407835b0c2a0a6c1cf88e5095e01242cb432f865e15fc3a28e8b0a8e34ec455432f865e2a24452432f9d160e5c1e18a9b09620d440e380470336035c32e809c85772a2446b4227809e1a8c1b882931de2089a11ac231046e080a113c2350afe1d146a48547044e037c15d839d0da21d1215dcfa31425089e11388f4846b2ae4113c90307860d44113857f015e08d42078b0904ee1d1482d84a7040a0de42424235919608d46508a38846b232c37185531fda15aa113c8cb1de2089c3718ab8844f3e4c4f240c191e6414c469404f86e21a8c149804f0b6a03041138ee504b615aa113cc8d0b6a3b941a8809f04e6047c3ab8d3b0f8d03062da82350afe352406080df065e205c7d28e12818303041a882730f9e22cc04882271de2027c08f8ade846b08d44da8417129d030613984b11d0e151c060857f0c4624d2060c0c1046b0cbc7c9880881831f3c56988d8809f0dc43518293046a2a3402782bb12da1f0c2bf880f0d123614048834b0a8e36443718a7111d622c401c80c08577203c3438cfd082e175440387c5012203aa027c29306e21a8c11a8a8d0bd23bc42bf804f04b61fd477d82bb044e24ea027c273023e0d4447987c7115602442de822715be151c5fa8d9111ca013c01c8a9e8bd30a4c1b886a3046a17a4546cef1151a2b3467f87fc959b1b8c47f4a8d87ee24f447a8829044e037c04883a3195126d677888f492db17b483987fa846b08d4407868719fa2a3435189b4929b096c4da48078bda41cc403423585260dc4351894d12da2c2456088c3046a1fd2560c25b118525b61b886a30bd33bc456085d511a625b440145d5852617542f44ac184b2096c469494d9de226f2351c94d0d452af610d891e9487082c10d891892fb09644c0494d9aa2))))) (q (q (q (ReplayFast.packedGroup 6 0xfac16f80fd138d089e00585bb03f61fe407cc0ed168603e210cc00b138d07de00587f8827f002c4bb8685130a36ec029805b137e271c4e289a9063a39b207cc00b130903b600589b881830b7406d8450817732fc0dc402f86763422005c8d1005e002c05d848f076a100c2ae895b1ea2365c7088295018215fc3a2813f09d61f62060c95b011a030407c842d05fe418c3b580ec81f3256c046855d1d0e10b450c80ed0e4a412438840ed9ea20a5434040c192b602342ae8e87085a290c0608ff104b23d4414a83b50aba38442018d970f4213ac4b085ee81833d4414a871d0d0102ee005802f009e030438d895b011a10b405d80ed01f240c42cb40f992b602342ae83b50afe1694748859719fa096c32a86872082160c07c8b2b125903e625a89a281db23140768273076a100c2ae857f0b4a1bcc05783f31ea20d243d380f903ee12ec15288a3039628fa0fbc6ff1e8903e62b485b5076a100c2ae857f0b4a122437f80af1ea20a5425a84a30d6e321445a88bf0bb206dc1d2831f0b06415c34582550d56080c290823709e21362076c0ed12b6412c7a882950172157420183b51e6a0fcc216808d0afe07dc7488cfd0d0e10741ba8ff901f107de36b8e0e81db23144ad904b1ea20a5405c855d08060ed479a842d12b602342bf80ed0406095424387c281db1f3c10e8219117102ee38d842d12b6023446180ed017628ca076c71b01da230c216895b011a02ec2da83b50aba15fc2d284890dfe037c7a8829b12e606dc7f68f010846195c1ba837b0cce2cac5098379058e0c6c50d40ed9186037c21680ed104628cc12d82b481db230c21680df12b60234076825b0daa0ad43f240ed81be256c046882912e6028c15a822703ee0eb45958a12818300bc005804f018203b4136895b011a09dc17fc25b0b2d09de1f9842d12b6023413b89831d2233f432a86872082107c2c1891f063a275c6ce89d884ef0fcc4ad808d19d909b613688bb12b60234528426d885a232a10cd0170cb235ac2c18b2b11d903b6216895b011a03b410c85a684b3037c23d9038843310b412c8ff112b6023406f85e1036e08641e486f712b90866676898081db234c52888f4818305e438b40bb9fde1b52005c02f091e03b405d80c10432002c136827707e60ddc2f6825b04f2086c487426d8e9e26ea005c0bb001609b413b83f3015e037c1da834905fe1ad413c821b12210bfe2bf8255040e2444242821b14f50b5665b819c84db002c4de4219818200bc24780ed0176002c1c982d507c20e5c10c808d04d90b5616a839705fe0c8c10c4393891e03b4060839307320f8623e85ed07c111f6521894b13750e661da84b10b4a151c30e83e085ab26f416a834b043610f21c9c02f091e03b400585b901810d2e67b89888647278451c808d07f233b2136c25b0b2e15bc12d80df04da0fe46738e2c85ff0e5c1f98393043202346768e9113ae33f41d2856285ab0fcc06f86b504f2082c55e4259a0d22782060c02f091e03b406080bb118609642bf80af076a09dc16a8ab111910b561a4827304aa081c45184850436094c53b42778afe04fc02381c7096204f40ce42598016232a09fc3b50abe27aa060c02f091e03b405d800b04b200bc09f88cb018223241f985ad143213d209fc3f3076a011c0e384b1033604fc465861104ee0b5410588d685ab12c469485470b4a15bc1c98db1074a128213bc4f504f216b432986590d5a235a12cc8d311e625bc47a40bb801602ec13b849d0a8e120406f82590c3a096c41382b58146087467a42599fda096213bc00b017612742a38277056a23242c881fd8d9635ac0fe42b587e61f3c5e688fe84ef1f1c0f2c8f5011e0874560834a817702ec0f2827720d2201a13bc56b20d2202212cc829064628e20f2cff104da0c8c48b40bb817609640f2896f117509663e7864b11b107f64bb87c283cb235c07087cc818322ec12c88ca81771f1c06088f480172acc00580bb03ca382c1f980df20aa095417f83b504e61ad413d81b11d06129c291896883cb260406f8e0b20aa09545d289648177002c705905504aa0bfc27c84f70b26230c1f98a1904f219646b5841d074a22fc2cf85570abe2842005c2ff09f213f42c9857b08260ed41a48e210aae157c6ac800b001e02ec1cc8d49056903b6247802f03fa03b40f282d504ee27042f689c284ef175413b83f31392096c1bb827b2032390425c89a084ef1d142af854704ee1bfc05783b50bda11f42768f4501ae268c04685830e461a1a2eac3e10bda16e6834898889730e9418f858309721a1c0508cfd207e086216ac02f091e07f40768ab303ca0b542d3d06913050b5616a83e1a0d2261a16ac3b520d21cd47a2897b0b061a143438ca719fa348c748808d1af2151c31089b283cb0b5446283e108fa1bfc2bf83b503ca3d142d3447d84ee02bc2bf83b50692141c23e8207040a08bc53f41e58e8a151c0238cdb1c820234464872303c90f861f085b913b6286413f86530cb2350c6b5858311922abc25087251e8916e602385b887c323ec1f088f88b7323241f985b9083e160c18b8d55094116e63428d43155e232a250c8ed12de233a16ac8c51566232425089db0b72151c16a905504aa09ec32a8f4b0e4516e66ba82d489430b5425a8ec685ab0b5482a43798692100419482e10ea60d9c02c8295197d) (q (ReplayFast.packedGroup 6 0x1224097819881db033402781e50aea03b2061c2710a9e030a076c0cd009e0dc44de40d5819a013c07689ba819b07b413a868719fa0fcc81d81f7156607b402582750d22196c37580d50542082402581ed04ea1a4432d86eb03621a1c24d8e19043e1a243418cfd0d0a350c1d380d5019a232c46085711d6a0edc20185990a8e35dc244808d0fc2177c278811a841307dc55981ed0096087c1d380d504121f7c464420981aa232a0fbc1ed041207dc12d829283ef07b413a820903ee02343428ca71906085c15d898303da09d43428ca719061a2402580cd0e6a087c14a897f1b663d144bd42bb842e08240f681f7011a09d43428ca71906012c066821f05260a541a5825512fe10d42c987351b0e34ca10bc1ed04ea0824344868300960e9c10f82930696095480385bb075615bc2f5420983da09d4348865b0096035410f82790c2208240f682750d22196c02580d5043e09e4343849b1c32085c06a81ed04ea1a4432d827f054323140db88b4842f232c12a859305762302104c04b01aa07b44648ffb117507b6025821f03da085c12d80df009615c46988279079215b432a41ed83da085c8348208842f013c06a88c283df402c02540d5819a085c06a81ef019909ae02e805b0ee619420f7c04b0ae202ac027804d0e86087c727810d16a9035606681ef04ea1a4432d804b01ea193483380d51311085e0828255052507b655981ec8413013c4c041ef819a013c83389bc83db013c4de411b867a13ac29b40cd84e6013c08d811f019a012a0f5c5ad0799046e025811b082a013c00580e703d609ac6dd805300b61fd41d382750d0a1a1c34487f10cd6126c341821f0fbe386475a87fb04e2151c2da834908060fac16f84d70602093c3f783b31e6907ae025811b152e07b480e81ea8237046c10b826b016e09cc3fe858704122b7208dc7db0236012c0f682750d22196c0f790168237013c3fa87fd0fee09d434486830fd6012c005811b044e1244138422d89e60c12066c0cd0f8507ae54b81ea842f34843fe41ed809e1fd20f5c1ef04f1046e027804b0fd61fd47fd87fa81870fdc061804a82330e842a5835682231f4c3ea40d5842e09e447788ca818702441158d1306fa37da03fc95f0b29013e017800b009e0a5403f404f8096087c017800b01aa013c28580c307420fdc04a854f03da07ac1658e4f025e0734245848d0222046c08c83bd07fe15cc65d8733125a3f0c4eb411b813e1c22088cb9b005e002c2b3804b01aa013c28580c3043e153c04a809f16210356025821f005e002c2b88e4f00fd013e02783ff085208b2027c22d01aa08b4017804b0016013c1fb8e191bca19d41e986c91bc2046c47c40d5877a00bc02580ab022215243f1825501aa386433c865b054103560258a2d01aa153404689ad054108b6025802f001608b413842bb91961c342d742a584f21ae476042a1990e012a14dc51314810a660b485da852f005c3904295a002012a149ce17009509de3c2887a84eb1a3c025400b8b1a002a12cc4f909ee13f402e84508433110c5ea421595062a02091c169024508060498a2483ef3b6402541ef842e1faa09fc2fb062503e6115848d2056363a076c04b045615342c2808f07a61c8c39f86b31ca501fe138804f877a3374061404b8016013c4d8802f0096002c09f80f900fe3ea410a8749040101fe076800b04320aec0f7404b81da08641f9800b03ee01fc02580af027e07bc149837707e60edc00584010b2e09e4046821b06ca338406b829b006e011c16489288433002c0fb88c684030cc4100903d197d085600589a883ef012c326807e83df012c0058ab3138d012e005821904b20cbc03f813f076e03e40fb83f303de23541bb859704f2023410d891b008e035c1c280a100963aa410a89d483df07bc12cc2190bba01fc09f83b70016105405580e704b2162c7a6808d012e004c5288764844f039c2dd826f13f21bb42d7421980fe04fc0058227076e105405580e720ce09642c58f4d0f5637b210acca7074a1bc209fc00b009e26c203fc00b0ff20854005813f043241cc03f829313f5086609f8215001623c410e80df0146096c67a413f827e086210ac00b0ff2085405b8415009e002c13883491a6e09ac0738dbb00a6016c037806d01da09d420185b50ad20fac4fc82df12ee1a14335805d0692002c4d48301133e0ecc2c482a11ca109d609f80f9043225dc3438d230d0a350c00589c50b5a1b6475784db06fa399429c4215827e002c4e382e5130904fe559813f01da002c4c287f912ee0854702413f827e03b400587f90dca261209fc27501da002c3fc8f1d130903e607c813f04ee0a54076821900160a4c1f98297052609ec1bb88c6852f013c00580c3076e2984023859b118d0a56113827781f2193409f80f9009e002c06180e7076e02ac20a858b04b23d3404b8749002509b651b89dd11e2342c51a41d9852e0a640ec41fb8b7607ea12cc0ab021a0352113c00b130a07be0059069118d04fe0f7800b156607dc1f9813f01be287435a9059130907de00588f120d227720f7d06701f103f62dd84d70e3d03e607c80fd01da002c0fb88c720e6271a09fc00b118d03f600587f901da03e455989770d0a329c0058a4481f307dc07380ed044e002c20a804f01860d244bb80f90d0a07bc6dd866b027e014c02d84030b6a) (ReplayFast.packedGroup 6 0x31446fc801908aa0c9478f8f70841314347b741f788d63ec20b5c16b187907be0c08f7883db01845b041e985f622320e6cab310c101fe2b8807e836b032c74287928317062c0c680f0800f001c6778dff1bdd06661848c9c8267056c48040f19bf2315a071cf8b10e5037661e8bb520e205c47bd8aca818b10ec22384ee80830fe4606402f809e01a402080bd011e2c5404f8403005e0264724808b049900be0348041017a023c58a809f009e00bc8258e5f00161ddc00985d30116357a056c1d5186d013e0348a7d14fe010405e81f9011e2c5404f804f01ba04cc05680c5182203c45da81af18b2100430f8e4906b5031604f8a7d14fe070c04c8e49026e022c5da8f0f02621b842af835f127613741ad8c58815b04cc0fc8041017a01a40478b15009e02b460880e3018a085c51a40c5811e07342d68a2f033213745da8f0b18b102b606e81f9008202f4034808f162a013c0e18099026e022c0568bb5018a30da099c0dd03f201a428581c9182203c45da8133035e316419e82f318aa2d84628807104922b2a078cf0b18f6069c74040e381ba010405e8069011e2c5402780e3015b044c05640dd83f2010405e8069011e2c54027809f14fa29fc0058a03140a0fe472285ad140206d44ff84dd079a316436586170802187c1ad80dd01e106d6005808f162a06d405e809f076a2cbc10489ce836b248c1108c3c815b02f4791809880d301a412880ac818b077409881ee815b01a402080ad018a1e144b389ba818b07e40208069018a097c0ff808f017a06d40f4828703da2b9a0f4c25f03fe07b40f441ef927622ac49e80df1a3907a658181e91bf60f3a0f4c70903d22bda0dac1f9008202f40478069018a0d240da80ad03ed06d60f781b483ef1c3c02041b5962630140da8bad013231ec0e781a70ef507b612f858f013202e459141e9835208dc57f40d588d20d6a062c06904a2010403480c50f0a0e8c05680d5041e278476489de81ab010405e80c5013e1eb2062c06904a2010403480ad017a03141da80d503d2083c4f089df11a6037c68e85470802187c79a813d0e5d07a606281f9069201a40f48bad036a0a4a0f4c779196e16820daca7b035e06a46228be9047e1d8a0ccc3f9035e1d742e440d5808201a4056826101aa07b408980f983860a3a06ac06902262d72062c04100d202b4047821f01aa038c13681cd075e277c06288f281c728dc47a8bfd147103560208069015a087c04780bd02263c8c04c8b12815b023c05e8791013e04745734069808201a407c8253015a349c03c8e38815b002c05680d5044a265206ace47011e02f4005802f04e20e8c0f488df01be28a46b740ad8016283c72388e30c9e00bc4fe4069808203e4468808f017a07dc589804f805e027a020c2e500820bfc08b804f00d2097c7e28dda80d30f0c08b8069008e070c2f88e73015a03545a54069826e357c61e8bb503c6078462e8aa11629013e02082e505fe0f0c08b82c7052a07e4027857f04be02bc3748e4d1f9e081c283866c809f0f0c08b804f008e39cc03480d588de04f2034c04f07860a82027c2510786043c08b8137009e03540718069130624640da878a80d3094412e8069033224ec49b83f909ba1c1a0ccc131041a2e8a034c251046208bc397877b0a8e01a2071c2811fae08545dc8c3f02b2078c034891881ab09440e48fcf046208bc397877b0a8e01a448c813101c501a6106893b1b421a6a027c8d3115604c41068bac80830b94163829503f2013c6a0825101aa097c17f81170dd20a240e180410f0a26e404a83f70ae2153c1558e4f18be088c49b404184a2097c08b82890386091c2da8d41076e1e0c74c804100d2194465f824b09ae1fa452f81311211035606a83050f061e144dc857103310c161828785137202541fb85710a9e0aac7278489204e011c0e1819c860b26e41db82510542409c61e40d584a220945b58802809f0b94027825f05fe035409b8e4d0ba20edc15dd0111fa50356172804f05fe03542b3878120221cba06ac25f03fe319408c404f852a0b1c17287f5021e0c14027878518ca035408cc117057503563af879b01aa1e72027c3f7012a04642bb80cd04ba013c51a411993be04644ee4305858e230a180c0990e110bfe16387f485cb03e4163c339058d0b2e2a9881f105d0b2676487cc858f2e6c0254295852a26f215dc95119490a862f880470386406a14acb9b0186139c06182950f2203b612880ec852b20c406188330a9a1e442b387a5013e2c7a013c02702110a4e0f78c0484ff097437b427580162632113c2330472080a06cc95101b1035612e80d4843f08946194217844a30f2108c99309e62632104c20f187907de05e8225100907be1438b5c83db0884107891883d315c459a41e58016263a0e6c54d011e1c8c359860918fd06660668980825f002c4c940fd8016265207cc00b132103562a680d481db11dc3c240d587f23732066c2111c9d030e0058998809f39e430586d280971fb4005c04f0016033405e827301ea047c0f7400b801609d43438cfd18d60332005c0ed156603b4027800b01aa230a005c00b019a02f4061804a81ab16ec13780e7016a035420980cd00960ebc115804f044e1fa47f780fd04fe073432b8d851d8a0334025822b04fe19543248657009e260c047860d01f23c0c0f480371232))) (q (ReplayFast.packedGroup 6 0x58c10482171201087e6e18d0c842f32cc7404209959631642298c110a3600040058bb5035e07de00b8e1e82bf00fc5e9815f18b2304448081af02722ed20afc15f182104ce1ee83e6807f07dc01f8cab18b2316c031807b15ae315426b82fb0a1e0c444d3403f80c601ec0398c5917a62fc456b8c55159604cc5da8f9b195e315c22981690a3237e401f4133835a04ca0fbc1f71956000462d800b00c601ec0e48ad718aa135c17d8311131907de0fb8f9b0002315c005807303922b2c1368904840b0efc16d8d25055907de62c8bf1176a06b436d41ef932207a6005886a831700c45c14167890629e47c6814f04ce161c01985eb07ca13445ff415d82ba313c1628ac482bb0afc1608ac882b717fc353415786921c4a0a2c55719c5048e20086f281bb028c68f407581720812012c45b195a0b6200ec0610521000603a801d08d600040aa813a8003000403a801d03ee2b2c1798f9b1d0a314462b817f0316115400c8a3b17a630f432f86630cca008c23a8144803b007400080dd000200945da807502ae2f4c0918c550046005c1798c5108ba0b04618829c82af007403a84c90002149c241832b0a020b840918f5b1566054a091c2ef00eb000400e8c5900ea315c07dc0fb04da2b2c7bd816681f7009407d8bb502462f4c0ad815718a9056e176833f18a1055e14c86970cc228ec6fd8c50824700dc241817f029e32bc00f8c511bf228ec00c8c3081f732ac5f884c5035a048c5658f7b17a605747bd8bd308ea32ac5f881ad098a18bc07d412388a60a5c315862d0cc617cc51d84df18a214641768c5480eb0074000807517a631647cd80dd1f362ed46558bf1035a11e4294806315ae068c31282d902422b2c628819105a2118a03ac01d08f200042948a7d14fe061c7c6814f006600c45c184390a060b841948f5a803b000462d8123003a07dc565807518ae055c5e9816908e62b2c17782f318aa31446fc851308aa0f6451d41578002048c00e817f1d0901d603a801d98b6056c62b8bb508ae048c000815717e20bbc1798c5518a2007415f829d0cbe19f414d80fa82b72ed40918c5b000207a45e982ef05e63154628802508ba00740ad8023058218c47b441e988be14bc62d8ccb1b4a2b5c15b82af00ba05bc5f8805105de0bcc62a8c5105f6007422e829d0cbe181401281bf804201520b7ccd108fe061c094845f0a5e133c6b88f7f14d2340424b41578196048e000807318b631640008acb02ae3e6c62b84530a1a048c136816e82473e6c62b8caf05da05fc62a8bd3058a048a0abcacb18b631642618001176a116c0ab8bd302b606fc62b850d027f05bc176806318aa04fc56b41bf98b221740d6818197e229f453f8c3d03c607540f08c5d186e2c54230854318f2090c122812b09ae069c02683eb088239642008ed682af31645da845b18b600040ab8c5712e214340318ad702de0bb462a84ad0a6607a20b7cacb041231420abc85d18b206b45f88001034e112422084390256316c53e8a7f1996061c5348ad7029e02e41598033170614c462a82fb10cd03ee0318ad680eb3e6c000402580e62b2a001c2f318a1000603a8c5501f6315c0128003037e304428f82f31d0a31440aa818108aa0afc5e98475092a1a5434b84cd0cc2050c000829c81f707bc012c003062a2ed4608802518ae05bc03a8c5501f6000a012cbb5004a055c655879282af06fc001802505262fc4608821f17a6055c1798c51024218940d182168527032c001421f88f21512012c07518aa000c0df8c1118b6145c012831508d604ec0aa818117a6032c5f884c70609009603a8c5b004a07bc29d8c551822145c42f41ef94ce06fa012c07518aa000c6088bb5004a315c0b780fb85e603ec6284025976a01d462a8c1118b6145c0f78ad7052a00945e941ef9822316c00181bf03de2f4c0ab82f30196314410f8bf083df06fc0c4900c82833d5410b400398b20b9c62b84531822146c00181bf05ca07bc5e9816308ea0bfc0a08292860b04fc10b42e598b201d4173853d1822315c28d81bf00be0b9217fccab1d010b9e0df8003031e30447c28bd302be06fc001818f1095057e0af8c3c8007304400180750a7a316462a851d10d905062628ef50c6d006e24184d502a62acc280400398b2304403a8c550a3a2ed40d7845b052a2f4c0ab801b17e2131426f869d0d4218e43148f8f0006108200dcc11037e30f40ab81af02821084090801b18a2078c58a82d108da31720a0c1af0c4a18b426685f31ea605046258241848202b2172cc5b18aa2b5c25681e8852b2a940df407580ea06fe6088acb037e0a541778c5505570bcc7428c5102aa0b041558c570a3e28ec3318699093230f465b906e858f324428142ab803205540c18bd300460a8601e85fb0bfa1334330829d085e050a14acc59037e304442e8e811956316c6fd8c5108b22b2c3bc8c5702f608266fc8a3b05ce08220dfcacb037e30445da816d05de0bcc62a8c5105820c5421341bf982231645da81af1596005c0b684210c4e190c14a8c550a3a06fa14acc1118b22ed422d81af1596005c0b684210c5a17cc31f8c5b0c4a18e40328ad70cf60a4e6558bf0851301b45b0416797a6059c61e426d82fa30f2126c1651879092e0378b6082ef05dc61e42499ee6000c63b421f9e22189431c8ccd042f017c56b42159596) (q (ReplayFast.packedGroup 6 0x6c23f802300be02f4319801b030600ea05ecc1118b6315428b800508be11fc56b82fb007e24c416784ba807f060c5da8c3d05160904608800100162fc43c98f668047001414582630f31006e01f81c9007e142c5e98acb0002002c60881610036082462d401b97a62b2c01f8c11017a315c23a81610046000400580050036050a05ec1610002002c00285230a5a316c0588c54807f2f4c01f80bd18ae2b2c0b4802300be3154162815d017e17ea05ec0bd00c602f401f8bd3159604bc62d808118aa093401180051efa18d4300815f82ba0b04001412f800a02f401f85a9192211e419540bd97a62b2c000800b1822058405e8c5b0162017c62a40bd97a600fc0978acb1822001405e8c5708ea006c0b080230002002c0a1c60f0285006e655801b0f2502f66088161004600040058005017a16a462a82b701e60cb40aec005007a005c0a9ce85176904be5658c1102c20004005800515ae054c62b812f18b602c41778c5482a7304456581610002002c0028411099a19040da81ba825f001426485a908f20b1a01fc1c3007d03ee002833f000500fe0aa8acb17a6000400580051822170c02f8c550162316c01f800509921e640798c1102aa008c000800b009a06ec32286290616050c2178f5d176a049c10f40f39822001465582ab0f2502f626483091ccd02c628b820880bf0bbc002403f8036065a01dcecd1fbd00960ae80248067132466a403189061324280832b0652059a015cc31147500966298ac70586313200fc0b11e9d006e0cd8e84803315542d84005803232ac62c801b000a00940c18c57003232d4608851b000214d40158291051609544db8261022e007c462402b80360014012818318ae316400c8cb50a6a304428d812f0001009600d8cb30031007e70787f68037006400280250062006c00f848300563f2466f402b807e2ed200fc03102aa2ed462c80251822000462d8511035e116c00581bd0c861a4c31f401b806205545da8c59004a30440d78019000a00cc241803f19be006c02f8a23003e00ac565803b017a1b7201fc15518b230440d7845b0002002c28581a50a7a0684241802b02a62acc0794033804a00040058c591822316c288899318b200946088c5b0a2200c40aa8bb5035e000400580050a6a06245658cc305b100c65da8c59004a30440d78901176a05ac6084025804a006465581c3000a061c62b8c590032071c62d850d0002002c26b806300f62b5c62a831105f627ba012c0191956316462d8031004a00cc62b850d0392242a019c005003229fc53e8a6903923acc01f40318002002c01289048033316453f8a7d000a006428580310066304428d8c5703060602019c0310032142c62c8a7f14fa00140bf818101f6315a018c0190a162fc4000800b18b200145da81ad0062304428e851b0a22252462a8c5718b600cc0aa828b03322b5c65e8267171d00ce0b58900806300cc0e1815e804b2ed401880048033001400c818b02aa00940bf82910332018456b40258316055400c8c5917e21314000800b000a2ed40d6845b030a30440f68c5b004a0674015828b04be3822012cbf102aa31640d684c5031200920f6c1bd0c8a19043148639049106960aa8001001606240d0c1f71595064632286291ebd06160aa8185004b0094565418b826e00ca0c0c46502fb00fc534403397e22ed462c81ad000a2404018cc3d02e205cc01840198002002c002801902be05fc01940198032000400580339d022522018cc571f0a2b2a00cc15f000a06042418f7b029e05340198031187a2b2c000800b14fe29f40be89250032062a0becacb0002002c294852b18ae31540be82c50d1a24820c0c15f0002002c0c08992831705f462b41819f3601ec299415f98b22fc4000800b176a06b44a4413f80f2040a079c3271ec5017e55980f2807f11fc7c18033031500662328b82800b00fc00c813f000a2f4c62c815f02aa2f4c6088c570a36060456b805f03350606000800b1039057e6088c5902be14440c8415f9822060400e8ad6800b04fc7408bf118222f4c62c803f000a147462a81a102aa0662002c4c50002002c0aa81bd0c8a1904321830b0c721a4c0d28005042d04fe00c81c3007d006600c8c5718b204fc608851b0002002c5e9803f02aa057c02f881d15ad057e00c813f033600fa09fc01918b200fc0398c5717a604fc07dc50d01f6316a09fc45302aa03ec62d84c3027d006662c815f1822006428e8c550a22316c01f8155195606640d0c06515ad06666088001001631645f88e81098a3d6200cc03f003212c40a0401982be304462c803f02aa07b428585110a3a316c62a847905da314422c8243031e2b2c4748019056e091456b819917e23a04262829d0342197a122c01908b22dfc192424385da314460880010016316401f8155176a06bc2fb812083db30445e98c59030207b456b42179ea6050a0c0c001001605540c08bb5031e2b2c31d8bf1038219141858c89032332ac62d41818002002c0d781bd0c8a190c18586931ea63daa0afcbd3007e018c0c68bb503222b2c62c815515ae06040d6815e84130bc464441a3853e328a0b1c6050bf500ee00b803b05b1057e0d1862505b10506097886c807f00fc5e9815f18ae08240b18c1118b2146c0a04163807e2f4c0af8c57042e30440b18c59176a06bc48042099822) (ReplayFast.packedGroup 6 0x27c2b38107012a050c5888157162e07cc57c403d8802134c01e8f3682b7056c18e881482b7206418f881082af260c18e880082a707ec02f41078f0a041c64c8ebc80bf15d402f800b02ae0ea44bb86891b0a054a0abc00b0fda017e3a5805e828b0e9c3a6410787e6105c3c282b902863b2a02fc05f028a25dc3448d850752041c00581539d8a25e202fc1070282041c0a2815312ee1a14335800b1b7634dc029806f00b6141402f8275063a0c0c54282df1ead054e05b89770d0e126c67e86850cd6105400581531416282435281351f8e0f444fb8a071b7615fc0ab805300b60a9c108830713dd054e4bb86871a460fcc0058dbb1a6e01bc036805b0a0a017c6168c690a3a0c744f980c913e1051600587ed020f044c1f980e704c21544373810700a605141d4805312ee054c114868882a725dc342898313120174089822d0eb625d20a2c7f70ffa1fc4279831d07ad017e285805e82870d4416540819d6e0202058c785016104be2bc81448137026c04c4121815e0b32072c6ff01c9036e2df80da823b1d8453441098afa389207ec57d043103ee68a81ea817f096c05f40f3828226644c7841b131902f612d80bc804f02ac0138dde81bb212400588e281ab071414740cd81921b0c39b86ca818f13c418840bf84f602f63298377194e350c1e583c91f5902b61d487b2814b0fc4385407f86920ed42424051809a16da01fc00703d100ee02d8963072a0422016c02d16dd008e615879f17f1005e2b980cc800f2e6c6b1811d000e012c3d94007884a0eec6b1811d000e03f421283bb10dd001e21283bb1ac6045408e833b1a12001c1388017082e2acc034401787ee002c303803f119a153c0528e5a800f0cec684809f000e10941dd839b070e0e046b18115023a0ff41998ad5002e008c41d88770126153c112840d0146031c2b885732089005e2da822b002e2acc72e825504660d9c01d86a910d100ee78980ad016220e406a883e802f005c01d8d2d112500ee2a78a8f10e5005e11580b11092024c2a7807f017e2c7c0d881b709e2173429c8842800f10941dd8d63022a047419d8d09000e050c090801700161ea456888de802f220406e8844800f358c08e842507760e1c1c08115067634241fe833300a2001c55985bb1cba09541198367025e02f40114007802e008c13880b111261bf43808006802f005c1fa854b0076028c612403b907600ec42440518ace027c07980fb044a00fc028414384e2223a097c54b002e04bc43c887510ee10241aa8bee825f08ac35882a4824322740058a0c81f72384005884681e709c444840d58ae6102459040bf875e15c4100854f0e8d02f66d780b191ba002c42040ad91b6002c41e40818c0e201202fc211133101561a480d480a31bd43de403f8146037c1fb80911ace381a01ecea30a05001e12d800707960ad201dc00b0f5e1cf4420403387ea0d5a018c00b10e500ae005886e804709c413b40218016218200ec00b0f65005e2a585bc800b002c425400380162192000c0010006006c0e5400180020a2400140018006006c565800100162b5c00e8bd3030e315c0028c5b002e315428982c505f627a416789ee802f000c00e8bd3030e315c0bf8bb51596005c0aa8022800b000c00e8bd3030e315c0bf8bb51596005c56b802102aa001426484830a060be46558bf100a2017c62a82c5007a29742fd401d803a315c07d8aca803b2b5c00e8c551596000c0c68bb5002e0014010815505e6314416082a0803b0204001c0031822006c56580010016007462b817b12090076001800508be007453e8a7f02f900765658c1117a6058400d800100162414001c003005631546088c570a3e006c000800b15960b144f482d705e60012001c02b003a0554002845f006204a423f8183176a30f400184cf197a2acc019830d08a207440564003976a3044000800b0f2617dc0028121000500c60158c5502aa304400d8acb0002002c5e980b118b603cc4a4402b84960076608801b159600040058005003a315c02f8c550a3e0b1401d89e8803b304400d80010016007462d805f18aa145c4c9401d95962b5c0aa8005003a2f4c0c180cb176a3044000800b17e21e4c7ac81bb0862064200ec00509922b2c56b802102aa069c0028c110002002c5f8801d1e161e4a00ec14308663d6200dc01d03920074031800501962fc40188acb003609b462b401b8056006c53f8a7d000a117c0be40319596006c00e802b15ae00c462d81d9007e315c010805f18aa0b1414d815b02b900fe010800508be369415b816f17e2014402f8c5505f605740b181be806300ac00e801b00620012015c1c30039008e5658ad7004200141758c511bf200aa00ecacb000a304400e802302da054a011c01d0046006c01f8ad7052229e4806806f0a7500fe00e80230a1630445658001001600fc62d81c10c8a17fc02a8c5716ce085202ac021000a14b40af8c54807f0084285800100160014292852318aa315c16280bf02b9007600e81550046304400d8acb000a2b5c01f8c5700aa316c29d82eb042901560028055017902fe30086470381015656b8c11000a00840aa850b0002002c02881c10c82181402a82f91f92239a01fc155000a148c01f8c5a817b032c5f8402398222b2c0118c57000a017c62a851f058a267401dc2f305ad008e6088acb02ee)))) (q (q (ReplayFast.packedGroup 6 0x1040e4825f0516012408b80410392097c6d380390b820cf402580b30a72053c27881050fae40dc457404b8692012c1c1838707123f4c113823b198d012e27184e908020cf40ff83ed05e61db405c8d6d164e080c751853f0c79012612f8fcf0083154402a885d1b4e170401c8041009601d412f8fd3039e0e1c65c81ff038601241474075812201d2025c25f00aa010401c81371b4e105c05180b3009604c459640b3851e029603888208147216c3d8837f10ad01fe0e8901480ab0154020803900fe097c2e080911fa6073c1c3825f197207fc6d380498092004a048c25f012237ec03783db07ba32dc1b4809918f6022c80a409184be0fb40e1814700e206740c9847f03fe10040098123034635b40598b270ac901fe02a807584be03e2037cdfb0f45015601c804100aa369c03a40559b4e01541f88417009601bc1cd90090d0e33f4691813700e203bc41083d301be0f34456404b80fa012a037c1370b8200e402083ed04be07fc02a840100e2208405c814f164e333c04680eb19fa186434386cd12ee07ac3ea405584be07fc0208039051a2d7402a838707120ecc11a806f005a3a145964055826e17045ae8b2d00de0cdc6ba82a314aa0d242008bb300aa0fac26b802c80df12fc5b684c102e604440374075812222dc6fa88b880970a1c0004041876e045c74c807300d900e6020804b00fe15fc0208ce30a8e0ed45978da71dde01d406183f1014a16b43df884910b6222411080390145030e1d483a50f6d021e08b880a80ff15fc0208ce30a8e369c03a807f01da084c3e7407f9dde16b42c886cb1ad625dc20780a480eb097c2bf83b5165e2a6c0578207022e2a72020c551036605c40208075012201fc043409181be35843ed407f836605c403a80df0082097c6b0807f02fa188203fc0df07e2101c36186cb194e35ac30b8dbd08323464748837506da0dcc18b808d01ee056c0298177018501d602081b302e2097c0bf825f030205ec2a381fd0c4101060d9817100fe010412f80750a8e0f040468e9119fa1a1c6ba8dbd074a267203ac075030a1a1c048872280eb16b405283a50dd22672020c25f00ea01042a383c1011a0fc47488cfd1aea1a1c6da404180ea01044ac407584be0fc426e81870c4203242a383c1011a3a4467e8687083201d20c3c6cb0c2e3a44048c08d012101fe46288b503660fc426e807f08321a1c69180c9119506166de83a50dd2285a020c0df008105fe0bf87c883031f040bfc21302fb151c2d9417b84be16ca043c0df1ac2037c12f81b3105a10040438547008105de6a185ad1cae0f54278871882b733840ad417190da05c442e84dd10e60fc406486cb1ad61064374886482e321b442e84dd10e60fc406486cb1ad63cb43d9416f82a23e1c410400d801a026a0b6c401010902b60569008826b04d43df40ff81be03fa0b5ce79130105a65e88ab502e22df20b3c5191815058e251887e808b01143cb416187f202542a9849282b30564555415f84463fda0aecbc1188605c4567415780d20a320a9c0070519053e3ac8942829b0174017414b943e26e20a1c30f06220ac466f4121803200ba088cbfd12190416169868e81fb24e400c8856807b15fc01e40ed81be35843fe40c399c2205a051c3a9014617e4796406f82221f5a024c65100de0122048c1171bb9021e1da808680db097c14740198f0a328400c8785012a0174357854f118d00663c2839d00ba343c00c81c91a82030c04883c3153601b40a6813702a222cc76488b081230e7402e83f301fa10741648689012236147928104818700646a08d0f0f0a0e7402e83f3002203f420e83df059100663c280c304a204840768117052200640e18137012a2c5463c8d5e81db03b406141218186020612884171dd2020454a41059d8a235a07ec05d1599030e3c286e3018503ce6a484af04f9034603980d081870174464408180fa000203ac6e9134500461e1811714d6393437f905f0afe340c008808b00ea03f40a7407f8dd222fa02ec03720ce005e00b80c28093111422485010619005e01b85cb00fe002c39c805d0bba00dc0a980370092172c01b8dd900fe00dc0058d51020a193402982550296265409083c7002e272a024c0370b96055c0a185b501ce00dc6a880530286101401b80ab16920f0c072810d0102012403f841500162414079815d0e0611320aec4af080a0cdc19a84d30409055e0a185b5006e01fc5a48d5100a6002c4c584050016263448280f306320cf4381894902622ef20a9c0ab021a32920a5c07f03c9050e03f800b133209ac01b810d029600dc03f814303c9052e03f800b132e0e7476440c380fe030a0a1c0ab19490486005801713990396086841502423e5c0724107973a2d5a05acb5d16ae07c459c409b8012026a050c50d1839020620a8c8b07c6052a03fc10f006d01b674384b1038a32dc7d7405f86921c52025c0b704ca10541da857f165e00f603f820680770e9c34785471fd21a2201bc03b00be16ec1f9800b02a6012c040803d011e25dc77b8f190ce61a2405089d3006e36ac073826f1e0602d466c848900da0fa40cd891280973afc02f403d809600ee02f826920aa2bd401d81530752044c4bb86891b5636140508ec51da6261201dc15300be09a482a81131e4e3eac2dd84150076039c1548dab016a0e241c7803d0f0a) (q (ReplayFast.packedGroup 6 0x20aa01dc141005e004c4c1808d0032100c4ad803b1f720e6c50a829f06c900ee0a0802f0032256c0098983010220b451e803b1a6502360a0802f0032004c4c1808d018603442cb8e9104ba33f43438e550d1e28f2068c141005e004c4c1808d0df6005c07940c3828200bc0098983011a1bec0528017003203e447d88f901ee05142a388f7076a1f2404b8e29025e03440e9857d0e5e030c07540f9828200bc00989830102165c12e80ee81ef00bc00b88f9042603ce00687c881df0034416402f805e21b2076c4d5004d0136026904280af013402b40c1809a0302075c04d0371037e0268726819301342c040c7809a2afa053c04d1c61028e0268950810f013436f405f809a127a027c04d1cb1012e0268dd0806701346804027809a1142008c339005e21aa007c1c9009d003600780470386374c025800c801f045c5b08251009a0044064811700fe021c05380c70f220edc00780271e8a017c428885510b2216c4298835074a0c7c2d680331e86351c426405f822e029c0438157009a03240088087018e1e440078117076e29ac053802700be01fc01980110192003c03f8f451222037c05187711159028e1fc80a281bf229c685891480bf013449d893f128a22c400980df123a32fc190827f09e616ac02f8932818f029c08b80eb02a6006407640a79736097c12a80870022032403f884b01ee03e400c8937127603ec0b54087810e045c68680731ce5021e08b87948023139408b801104aa3f3a008c04d022e04dc07780c91a820d1407b80f90b5a102c007878507ea0d1c19e81c9010e03f43018fcf002203cc117810f020a0064493891911560e7c0b0857701be029c3388ca71a860f546e280ff0bce0b7c4978053018d041642987ff011a1c22043c7851c5e0484043885281f3216c00c893c81ef003c026811881df0d146a080c912761cc44a2885900320fcc02e8f451162004c4958f81123903b6064890881d7212c064c0ed01d6055408b8137019103b603980ec81930554064811d02ba03bc0b98175158503be5548bac81b3013403980d880f701ec17b40ed82aa04dc025816e81d703b40e480eb08e103b60aa813681d7055412f816e81d3026c12940d5800e20d4427885b10b234ac42940d394f629940ea8a74818b001c0a540a3a04207aa04dc04f018a01fc04d82bd08ce10ac3ba84cf080232dc1798ba714de0bcc177812501460bf4724409b9e16026c3978781047208ec11b869f14da331a05cc2370e5d026e785807f009e067c17982f512aa001c04d869f01a635d46b6875307060e1c25b81251a1a0a3c5c5811300e2067441080b881a71a7c052809f0096045c14781251eea003451f8906813701fc809878507f606a45e38bbb06a62bda027cf0b018a026c3ba8281000e1cbc3c0808d18f2004c6d38785013e013c44d8a27112a22646ea8896817731e4397409b9e160bcc20080c501363ce41b5816d0132022c397409b85e610041438955018a3e6452a804d014a026c05d40d187060e442d140c982d20ec40b2815881870f74074806f013902f63ee81e10ed102e621e8013121102d65828fa70fb902ce5968b5703ba2dca052c0a500161bba052c00f0e71008e1ac807e801f02941288023024e003c094812d0d7a0c02011c02300fe02d40598728816b008c05a80a500fe1ca40958127025204c41068a570ede296c0924023804602d409381290172054439640b984be33e2011ccf904be049c05a8129032a01fc225843f017212c4277802281731d9c227843f0aca1d9409581270a9a30bc5fd81a9178d008e09581270ece260c26e8022816b0134052807f089e112c093800f087e04b41408149016a1d9c0e484ef1306137461c8c4503aa2f1205ac0a5050e04a409680b48167049c094812d026208345d181f516ed0296123807f0256049c0968bb5186e1e4c0ea8284801b045c0e185d1008e00340528b4b1f9604f2052c19b0ef2064a051c2e309960bda050c0bd04b6321a048c0bd0979023e71a8b2c810f16b42a783ef1daa1b4a03fc1f910ba017445a885d00162524009894710ba037c005894900fe006472a89571a1e36044ac4081841e3c8203fc85d00fe217456a800b14a6252203fc05d03f100f60d8803d008101d603b80d080db0014482406180ba07ba02ac055183230842878c2280ab015428c8513184d01560508c1a8083318c28b851d18d900f628a851f18cd00e62ae87448027004c6a080808027004c43880130aa200e43fd8977011e1a1c67e8e91119100e601c81c3009500e6009804b0392045c09b86e9007212fc5ae8b6d165a05cc4874039822e02bc12f801514aa00f2009c0130072369c01980130f0a006440786870936348c09a85530b2100ce08b80130f0a170400c825f002a159c2a98033113e010472682bb0ba1010642d81371fa100ce08b801300321e1412f80150aa60e740198591011a1b2473f868310de057c425403980322172009c551008200e40e280131e16012619e853d095204f2009c04904be00e40ff8041038a051c02a806100f2034c3b985390f1e12a465582dd002632fc0e7824e80ab051c0ff807100c206740c98773197e11fc0ff84e909c6171416e807e8093097c01c80d5008100e612f80411b4e00e40e4804900aa0a3c05181370149015604380408097045c0364049826e) (ReplayFast.packedGroup 6 0x1408f809901162d5c65b870516e5008626784ee802b0d841ae8f350165001602383c30066001405780370aba08bc00a903314b1001601c8037006600a41e18aa1160e08dc11780a920aa2f64015855d0b9a094403f804d000e1df43b48005006a0254010402b806e08bc82a8039001a00aa01cc037006603940868038808f0034129403780fe0034019802907862f64129855d0b9e17342ad8555008e012c028869f006d014603a81d68097029401f838f069e1a7c02580d6808f00cc0148bd901a500de1e180a5013a02a4044810900ad0016002861101b900d6441887504ba20ea019c0290e8a0f0c71485a11c2a15e40198139017500ce52c8e8c80530f0c01480330b42385406b818f0f0100ce0238029078639d466d80a9160e32dc384402980520f0c01a402980a2029402f838d072200dc014803700be15e402880a50b4212ac06340298aba00cc04e8089005100de02f85790afe31e402880a500ca033c034859d1f5e00dc36040698b42063c397406580be39cc0328e87003201fa032c05f0b3a0b5202fc047014a017c74580a30cde004c03f405fa0ca0f0c2d1846d00a202942e780330b9a028c023866f00f2392a022c0450a3a059a022cc530a36302201bc037076e0112005c6f90016017a031ce49010a1caa030d033010a331202fc0050f5e024c058405d8f6a0174406405b80ee00b202cc34909f5013606b807d1aad00d6052807701b1004e1298035002603a40268709016a004c01a869f001a027c0698401007d00d600980e9009a08dc129876f001a331405e4019802602e400980e9009a2e1c3b781e30fb9004e12982831bf6013465b80e9014a04dc09e8437087210ec23280df00b2004c00c840100b61b3c1c380791cba13fc01a40198f0a03142a9854f0032227202dc40100dd004e00989531a1a10041c3806e80b304f4129804d196e1194074805b19560164639405b9f9a31c40094059996e30bc0d58bfa80ab0fac02181e71491014e5458a73035e299201fc231046e00fa028c3c302c5009e54d8026809f1504127404d850e094a021ca6314ca0faa00ec46705e60072014c439005101060958040801f0944007404188f203b201fc23d002100e65838aa117b900ae0158038807b041c5ae403b8a2231a201cc999117a265c4bc8d0b10c500ae005802a806317340ef402b800a20da010c00b02f227d200fca7514ca0774549401d8a862e9a00bca4d148e076c5274005807e007c559802b003e007400283c3001601fc5978013036e02fc4394005800a007c015801d002e002c10d8091114201fc4f386591ad6203c01c8892802f007c005802100622acc0098041113e096c01d85ad002e1cea018c031003e00743c38d2a806300c400f4021803a007c005802100560f0c55984b11a96151c6958872805700f40158041801602844394021803e008412d803180162acc439402184e6170400f801d01ea002c6d780210436215c559857f1c360352010c3f10016024413c86550cb21ad46918d6b07a640242e383a50a8e21bc559857f1b22222200fc01f0041007600381e9007a007410e8030807b007c00581cc80770fc412d80cc806302440184037812e22a200fc20b04ae002c139803f003e00dc129842d1aa621a201bc20b007e024400f8257001609cc12989d11aa60e944498b2b1111007e01f8fff0055005e6b985110bc9004606d81a68013002400f801700d2004401b832900b60b844b18059072a0ac40a185010992134401d83dd020601fc03b8e80806f004400485048023004474480090026007c0058017140a00dc0348c5a806f13c427984e113d9007e0048013003e13c427080e2803f21cc0088863003e16b400480131d12049c0738037072a02ac05b896310d60fc43d9886710c20ea418e8740806f004c01e83f1009e1a1420c8051021a3d34081805300b6141401b80410086221c634806b0099010619b8f45008231a2028c013009e1a14056404f8b5a350c2f182550216014c02d822d10cd00f6744886a806f106c6ec8884803f3a2400f8011010221c2017cf0b06c5007e2028009024e37ec09e8f0b014e10dc21c84650d9e13fc01e4011803e0024008800d006e1414089801301c62dc200fc1130652016c1708059003e00ba021c31f063a2212020c31d111500f600980e706de00d4032813e806b015401e851b008100a622082e3009d002603f8dfb067a00242758029080a2a8c17b82e3196e12cc09e843708ca142408d4029838e04da004c33d0012071c657802900860dba014c127014d0026031833d024e0024089801f010600a401a40099d1201840044035867a018c0938035020632bc021ce8502650026093833d00c6010c08a8d511b760024431886b0f6621cc07088608087007c0418e2b005300a44544035867a007c1e24009867a002429c8009024e021c27b81a704a63a02004c063067a049c20a846b05ea3a14174803509f209640648051069a00ec1f5800902020f1201ac1271d0a029c19e808d006a017c29d403580c60cf4093803b0012010c01a838b0789023619e81830a750206005805d1405018e0408e85067a04ec23280630a79020678581c7009100ee20a8aad005f049c454401390da050401780170026260c01d800d16861f2201dc141005e004c4c18081007603bc0408d0b001a))) (q (ReplayFast.packedGroup 5 0x9e01e82c10055004e19d801a8017002c28b80128047008c28e850f006d008e01d802e803f007c021400585ae00140014011805a00c40d48028801f003c00840199956008a008c2ed002e004429c400f801e37ec0e38018801f32bc01381310069000e001800f1315009e007806c803f14b4003401d805e00b41608038800f00fc00382c1001500560a0800f801e007465981c3003e01c419c8014803b01fc013805b003a009e00783391d0a070c00f80710029003e007801780ee0022007c017001e01fa012c019001d00060658000801f003c0138034800b00140124045800a0112021c00501e101060028812807f0014628403d800a2faa01cc005180d00de0028c0e806b00145da4033800a2eba018c005154d008e0028022805f0014604402d800a2aea015c00517d900a60028ab6804f06bc006401f800a0a4200ec0051d0201fa000c00500fe40b43c984eb00ee358c00280730001006e00280008033001418a4017800a0c5403f4015800a006a009c00518b5004600282fe801f0014608400d800a3162005c00518a900260028b60800f2b2c002c07f0016094c2da8405000a3c2c17485cd001200c411c8007198e01545484009800a0bcc00582530b9a3c2c20285b50d3e0184031801f198d001600582530b6a00141b18cb700b60022005c251001a004c785800f003213a4271800b002e005404f400b8032004c27482f305ea003c785800d000a002c141801700223314724804e8033026c009c0050026001465b81370386012400c802c802f00243c0870905ea0072009c009050e00b2008c78100c21cba004c0050fba00243f3400b800a2d1459681a916a1002600287dd0f3e175a002c00500fd001e549804303ce292a002c0cb046e0014004872e800b32dc26b800b047a08c411b8007014a00442e78005034e10e422084471e560164060807b00ee0d8400b401184a6002e0038287046e32dc01e40078016001c008800b0462001479581a68023004400985610ab2009a009c00b04a500460088029046e004c65b808e80530d2465b85cd0b9e014c01f4011869232dc0058253046e0d7c2e68231047a014c00840279fb201047474015814a04bc1da8026801708c4128828f002601e46c4400998f6069a003c0b9047e00bc1294005a0aa0014005806704a500160148005000e027c00a800b029a2c4c10e87bb0f720024357402980160534002809f04ee002c0a68007000a017443e8d3d001300243bf4015800a002c0a687b3029a1aea005c005000e047c00a809f00162b9a00ac015005200aa00ac0150057256c1294015800e001408f83b5002a3d441294029800e) (q (ReplayFast.packedGroup 2 0x2c00080068017001c17780071d0a003c00a80050026129423c800300160072009c005001e001c21283b9077612da008c01d0022010401382c1035200ca007c007003e000c1a18029004900361778007801a004c0038015004601143bc8018800f004c0078007004a000c014c005103604e2009c33d0025) (ReplayFast.packedGroup 1 0x3f800100e20022000c017000e0bcc007801b001e001c005800d000a117c000802105ea00441a080028003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22566 : (runProg 6 (evenMask 217) (s22566,get4 s22566 0) p22566).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H4 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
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
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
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
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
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
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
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
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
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
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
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
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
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
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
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
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h26 h30 h64 h70 h72 h78 h87 h90 h92 h93 h102 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u69 := (R u102 (R u72 (R u70 Z277 70) 72) 102)
  have u66 := (R u102 (R u72 (R u70 Z286 70) 72) 102)
  have u86 := (R u102 (R u72 (R u70 Z289 70) 72) 102)
  have u8 := (R u72 Z353 72)
  have u29 := (R u93 Z1466 93)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s22566 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4995,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1408 u92 92),Z5780,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 (R u102 Z2360 102) 109),(R Z7647 u92 92),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,Z3357⟩,⟨⟨(R u72 Z399 72),(R Z5154 u78 78),(R u72 Z399 72),(R u72 Z399 72)⟩,⟨Z1653,(R (R Z6626 u64 64) u128 128),Z1653,Z1653⟩,(R u113 Z2613 113),Z3733⟩,⟨⟨Z753,(R (R (R Z5313 u23 23) u86 86) u87 87),Z753,Z753⟩,⟨Z2018,Z7234,Z2018,Z2018⟩,(R Z2835 u87 87),(R Z4167 u78 78)⟩,⟨⟨Z1018,(R (R Z5527 u23 23) u87 87),Z1018,Z1018⟩,⟨(R u107 Z2226 107),(R Z7413 u92 92),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u107 Z3037 107),Z4588⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5046,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u26 Z1427 26),Z5856,(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7678,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3465⟩,⟨⟨Z512,(R Z5192 u78 78),Z512,Z512⟩,⟨Z1771,(R Z6773 u16 16),Z1771,Z1771⟩,Z2662,Z3813⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5373,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z2075 u8 8) u38 38),(R Z7293 u16 16),(R (R Z2075 u8 8) u38 38),(R (R Z2075 u8 8) u38 38)⟩,(R Z2865 u64 64),Z4246⟩,⟨⟨(R (R Z1064 u23 23) u29 29),(R (R Z5557 u23 23) u87 87),(R (R Z1064 u23 23) u29 29),(R (R Z1064 u23 23) u29 29)⟩,⟨(R u43 Z2245 43),(R (R Z7443 u64 64) u128 128),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R (R Z3100 u92 92) u128 128),Z4706⟩⟩,⟨⟨⟨(R u72 Z172 72),(R Z5067 u78 78),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u93 Z1503 93),Z5984,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u113 Z2511 113),(R (R (R Z7758 u64 64) u92 92) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3545⟩,⟨⟨(R Z586 u16 16),(R (R Z5229 u23 23) u87 87),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1850,(R Z6843 u92 92),Z1850,Z1850⟩,Z2680,Z3868⟩,⟨⟨(R Z958 u23 23),Z5415,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u72 Z2093 72),(R Z7327 u16 16),(R u72 Z2093 72),(R u72 Z2093 72)⟩,(R u113 Z2924 113),(R (R Z4400 u23 23) u87 87)⟩,⟨⟨(R (R Z1226 u8 8) u23 23),(R (R Z5582 u23 23) u87 87),(R (R Z1226 u8 8) u23 23),(R (R Z1226 u8 8) u23 23)⟩,⟨(R u107 Z2277 107),(R (R Z7482 u64 64) u128 128),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3158,(R Z4922 u86 86)⟩⟩,⟨⟨⟨(R u72 (R u70 Z381 70) 72),(R (R (R Z5103 u23 23) u78 78) u87 87),(R u72 (R u70 Z381 70) 72),(R u72 (R u70 Z381 70) 72)⟩,⟨(R u93 Z1601 93),Z6332,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u113 Z2550 113),(R (R Z7816 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3633⟩,⟨⟨(R u45 Z631 45),Z5275,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u109 (R u102 Z1918 102) 109),(R (R Z7179 u16 16) u30 30),(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,Z2762,Z4084⟩,⟨⟨Z995,(R Z5453 u86 86),Z995,Z995⟩,⟨Z2201,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z2201,Z2201⟩,Z2989,Z4496⟩,⟨⟨(R u26 Z1321 26),Z5701,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u109 Z2321 109),Z7576,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3234 u64 64),(R Z4959 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5001,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1412,Z5784,Z1412,Z1412⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7654 u30 30),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3433⟩,⟨⟨(R u65 Z437 65),(R Z5164 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1672 u92 92),(R (R Z6672 u64 64) u128 128),(R Z1672 u92 92),(R Z1672 u92 92)⟩,Z2628,Z3760⟩,⟨⟨Z775,(R (R Z5335 u23 23) u87 87),Z775,Z775⟩,⟨Z2032,Z7246,Z2032,Z2032⟩,(R Z2839 u87 87),(R Z4184 u78 78)⟩,⟨⟨Z1025,(R (R Z5531 u23 23) u87 87),Z1025,Z1025⟩,⟨(R u107 Z2230 107),(R (R Z7422 u64 64) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u107 Z3045 107),Z4618⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5050,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1431,Z5860,Z1431,Z1431⟩,⟨(R Z2484 u128 128),Z7683,(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3491⟩,⟨⟨(R u107 Z542 107),Z5202,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u43 Z1789 43),Z6790,(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2667,Z3825⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5387,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u102 (R u72 Z2079 72) 102),(R (R Z7298 u16 16) u30 30),(R u102 (R u72 Z2079 72) 102),(R u102 (R u72 Z2079 72) 102)⟩,Z2873,(R (R Z4258 u23 23) u87 87)⟩,⟨⟨Z1096,(R (R Z5569 u23 23) u87 87),Z1096,Z1096⟩,⟨(R u43 Z2249 43),(R Z7449 u92 92),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R (R Z3104 u92 92) u128 128),Z4724⟩⟩,⟨⟨⟨(R u72 Z185 72),(R Z5072 u78 78),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u93 Z1514 93),(R (R Z6230 u64 64) u128 128),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u113 Z2516 113),(R (R (R Z7768 u64 64) u92 92) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3564⟩,⟨⟨(R Z590 u16 16),(R (R Z5233 u23 23) u87 87),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1859,(R Z6851 u30 30),Z1859,Z1859⟩,(R u113 Z2708 113),Z3876⟩,⟨⟨Z982,(R (R (R Z5421 u23 23) u86 86) u87 87),Z982,Z982⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7333 u16 16) u92 92),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u26 Z2953 26),(R (R Z4410 u23 23) u87 87)⟩,⟨⟨(R u72 Z1247 72),(R (R Z5586 u23 23) u87 87),(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u45 Z2300 45),(R Z7502 u92 92),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R (R Z3182 u30 30) u64 64),Z4933⟩⟩,⟨⟨⟨(R u72 Z385 72),(R (R (R Z5109 u23 23) u78 78) u87 87),(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1608,(R Z6364 u92 92),Z1608,Z1608⟩,⟨(R u113 Z2554 113),(R (R Z7841 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3656⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5282,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u102 (R u70 Z1979 70) 102),Z7189,(R u102 (R u70 Z1979 70) 102),(R u102 (R u70 Z1979 70) 102)⟩,(R u102 Z2772 102),Z4116⟩,⟨⟨Z999,(R Z5480 u86 86),Z999,Z999⟩,⟨Z2205,(R (R (R Z7387 u16 16) u64 64) u128 128),Z2205,Z2205⟩,(R Z2996 u90 90),Z4508⟩,⟨⟨(R (R u26 Z1328 26) u30 30),Z5757,(R (R u26 Z1328 26) u30 30),(R (R u26 Z1328 26) u30 30)⟩,⟨(R u109 Z2327 109),(R (R (R Z7596 u64 64) u92 92) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R Z3258 u128 128),(R Z4965 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5022,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u26 Z1417 26),Z5804,(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R (R Z7659 u30 30) u64 64) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3451⟩,⟨⟨Z472,(R Z5181 u78 78),Z472,Z472⟩,⟨(R (R Z1677 u92 92) u128 128),(R (R Z6710 u64 64) u128 128),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,Z2648,Z3764⟩,⟨⟨Z810,(R (R Z5339 u23 23) u87 87),Z810,Z810⟩,⟨Z2046,(R Z7255 u92 92),Z2046,Z2046⟩,Z2844,Z4206⟩,⟨⟨Z1034,(R (R Z5546 u23 23) u87 87),Z1034,Z1034⟩,⟨(R u107 Z2236 107),Z7426,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R Z3073 u64 64),Z4684⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5055,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1494 93),Z5864,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2491 49),(R Z7691 u92 92),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3500⟩,⟨⟨(R u107 Z551 107),Z5206,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u107 Z1827 107),Z6801,(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2672,Z3858⟩,⟨⟨(R u26 Z894 26),Z5399,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u72 Z2085 72),(R Z7308 u16 16),(R u72 Z2085 72),(R u72 Z2085 72)⟩,Z2885,Z4306⟩,⟨⟨Z1201,(R (R Z5574 u23 23) u87 87),Z1201,Z1201⟩,⟨(R u107 Z2269 107),(R Z7455 u30 30),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u109 Z3137 109),(R Z4905 u78 78)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z5079 u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u93 Z1549 93),(R Z6270 u16 16),(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R u113 Z2521 113),(R (R (R Z7781 u30 30) u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3613⟩,⟨⟨(R Z612 u92 92),Z5252,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1879,(R Z7054 u16 16),Z1879,Z1879⟩,(R u113 Z2718 113),Z3881⟩,⟨⟨Z986,(R (R (R Z5426 u23 23) u86 86) u87 87),Z986,Z986⟩,⟨Z2155,(R (R (R Z7342 u16 16) u64 64) u128 128),Z2155,Z2155⟩,(R u26 Z2964 26),(R (R Z4418 u23 23) u87 87)⟩,⟨⟨(R u93 Z1293 93),Z5668,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2310 45),(R (R (R Z7530 u64 64) u92 92) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R Z3205 u128 128),(R (R Z4938 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u72 (R u70 Z390 70) 72),(R (R (R Z5113 u23 23) u78 78) u87 87),(R u72 (R u70 Z390 70) 72),(R u72 (R u70 Z390 70) 72)⟩,⟨Z1617,Z6476,Z1617,Z1617⟩,⟨(R u113 Z2558 113),(R (R Z7848 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3707⟩,⟨⟨(R (R Z696 u6 6) u30 30),Z5304,(R (R Z696 u6 6) u30 30),(R (R Z696 u6 6) u30 30)⟩,⟨(R u102 Z1986 102),Z7196,(R u102 Z1986 102),(R u102 Z1986 102)⟩,Z2787,(R (R (R Z4136 u23 23) u78 78) u87 87)⟩,⟨⟨Z1003,(R Z5498 u86 86),Z1003,Z1003⟩,⟨(R u43 Z2212 43),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u43 Z3005 43),Z4562⟩,⟨⟨Z1362,Z5772,Z1362,Z1362⟩,⟨(R u45 Z2332 45),(R (R (R Z7604 u30 30) u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3317,(R (R Z4972 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5038,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1423,Z5840,Z1423,Z1423⟩,⟨(R Z2456 u64 64),Z7673,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3458⟩,⟨⟨(R (R (R Z506 u66 66) u78 78) u90 90),(R Z5185 u78 78),(R (R (R Z506 u66 66) u78 78) u90 90),(R (R (R Z506 u66 66) u78 78) u90 90)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6765 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2653,Z3799⟩,⟨⟨(R u72 Z821 72),Z5358,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z2054,Z7278,Z2054,Z2054⟩,Z2852,Z4230⟩,⟨⟨(R Z1039 u92 92),(R (R Z5550 u23 23) u87 87),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u107 Z2241 107),(R Z7434 u92 92),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R Z3077 u64 64),Z4696⟩⟩,⟨⟨⟨Z161,(R Z5061 u78 78),Z161,Z161⟩,⟨(R u93 Z1498 93),Z5868,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2507 113),(R (R Z7729 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3517⟩,⟨⟨(R u107 Z558 107),(R Z5221 u86 86),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1840,(R Z6819 u92 92),Z1840,Z1840⟩,Z2676,Z3862⟩,⟨⟨(R (R Z931 u86 86) u90 90),Z5409,(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨(R u102 Z2089 102),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u102 Z2089 102),(R u102 Z2089 102)⟩,(R Z2890 u128 128),(R (R Z4382 u23 23) u87 87)⟩,⟨⟨Z1219,(R (R Z5578 u23 23) u87 87),Z1219,Z1219⟩,⟨(R u107 Z2273 107),(R (R Z7467 u64 64) u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u109 Z3145 109),(R Z4915 u78 78)⟩⟩,⟨⟨⟨(R u72 Z333 72),(R Z5086 u78 78),(R u72 Z333 72),(R u72 Z333 72)⟩,⟨Z1579,Z6304,Z1579,Z1579⟩,⟨(R u49 Z2528 49),(R (R (R Z7793 u30 30) u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3618⟩,⟨⟨(R Z616 u92 92),Z5257,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1887,(R Z7173 u16 16),Z1887,Z1887⟩,Z2731,(R Z4052 u78 78)⟩,⟨⟨Z991,(R (R (R Z5430 u23 23) u86 86) u87 87),Z991,Z991⟩,⟨Z2179,(R (R (R Z7353 u16 16) u30 30) u92 92),Z2179,Z2179⟩,Z2978,Z4480⟩,⟨⟨(R u26 Z1311 26),Z5692,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u109 Z2315 109),Z7567,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3209,Z4951⟩⟩,⟨⟨⟨(R u72 (R u70 Z394 70) 72),(R Z5150 u78 78),(R u72 (R u70 Z394 70) 72),(R u72 (R u70 Z394 70) 72)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z6552 u92 92),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,(R u113 Z2602 113),Z3715⟩,⟨⟨(R Z747 u16 16),Z5308,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1996,Z7213,Z1996,Z1996⟩,Z2818,(R Z4152 u78 78)⟩,⟨⟨Z1007,(R (R Z5522 u23 23) u87 87),Z1007,Z1007⟩,⟨(R u43 Z2222 43),Z7406,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u107 Z3028 107),Z4574⟩,⟨⟨Z1384,Z5776,Z1384,Z1384⟩,⟨(R u45 Z2339 45),(R (R Z7629 u64 64) u128 128),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3339,(R (R Z4976 u23 23) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4997,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1409 u92 92),Z5781,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2361 109),(R Z7648 u92 92),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3359⟩,⟨⟨(R u72 Z404 72),(R Z5156 u78 78),(R u72 Z404 72),(R u72 Z404 72)⟩,⟨Z1654,(R (R Z6628 u64 64) u128 128),Z1654,Z1654⟩,(R u113 Z2614 113),Z3756⟩,⟨⟨Z772,(R (R Z5328 u23 23) u87 87),Z772,Z772⟩,⟨Z2020,(R (R Z7237 u64 64) u128 128),Z2020,Z2020⟩,(R Z2836 u87 87),(R Z4168 u78 78)⟩,⟨⟨Z1019,(R (R Z5528 u23 23) u87 87),Z1019,Z1019⟩,⟨(R u107 Z2227 107),(R Z7414 u30 30),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u107 Z3041 107),Z4600⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5047,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u26 Z1428 26),Z5857,(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨Z2479,Z7679,Z2479,Z2479⟩,Z3467⟩,⟨⟨(R u43 Z519 43),(R (R Z5194 u23 23) u87 87),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u102 Z1774 102),(R Z6774 u16 16),(R u102 Z1774 102),(R u102 Z1774 102)⟩,Z2663,Z3817⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5377,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u102 Z2076 102),(R Z7294 u16 16),(R u102 Z2076 102),(R u102 Z2076 102)⟩,Z2867,Z4248⟩,⟨⟨(R Z1065 u23 23),(R (R Z5558 u23 23) u87 87),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u43 Z2246 43),(R Z7445 u92 92),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R (R Z3101 u92 92) u128 128),Z4708⟩⟩,⟨⟨⟨(R u72 Z173 72),(R Z5069 u78 78),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u93 Z1509 93),(R Z5992 u92 92),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u113 Z2512 113),(R (R (R Z7762 u64 64) u92 92) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3546⟩,⟨⟨(R Z587 u16 16),(R (R Z5230 u23 23) u87 87),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1853,(R (R (R Z6847 u64 64) u92 92) u128 128),Z1853,Z1853⟩,(R u49 Z2682 49),Z3873⟩,⟨⟨(R Z959 u23 23),Z5416,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u72 Z2094 72),(R Z7330 u16 16),(R u72 Z2094 72),(R u72 Z2094 72)⟩,(R u113 Z2928 113),(R (R Z4402 u23 23) u87 87)⟩,⟨⟨(R u72 Z1244 72),(R (R Z5583 u23 23) u87 87),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u107 Z2278 107),Z7484,(R u107 Z2278 107),(R u107 Z2278 107)⟩,(R Z3179 u64 64),(R (R Z4923 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u72 (R u70 Z382 70) 72),(R (R (R Z5105 u23 23) u78 78) u87 87),(R u72 (R u70 Z382 70) 72),(R u72 (R u70 Z382 70) 72)⟩,⟨(R u93 Z1602 93),(R (R Z6346 u64 64) u128 128),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u113 Z2551 113),Z7833,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3639⟩,⟨⟨(R u45 Z633 45),Z5276,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u109 (R u102 Z1924 102) 109),(R Z7183 u16 16),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,(R u102 Z2763 102),Z4088⟩,⟨⟨Z996,(R Z5476 u86 86),Z996,Z996⟩,⟨Z2202,(R (R (R Z7376 u16 16) u64 64) u128 128),Z2202,Z2202⟩,Z2993,Z4500⟩,⟨⟨(R u26 Z1322 26),Z5705,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u109 Z2324 109),(R (R Z7577 u64 64) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R Z3235 u64 64),(R Z4960 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5015,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u26 Z1414 26),Z5785,(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7655 u30 30),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3434⟩,⟨⟨(R u65 Z440 65),(R Z5172 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1673 u92 92) u128 128),(R (R Z6700 u64 64) u128 128),(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,Z2645,Z3761⟩,⟨⟨Z776,(R (R Z5336 u23 23) u87 87),Z776,Z776⟩,⟨Z2041,(R (R Z7247 u64 64) u128 128),Z2041,Z2041⟩,Z2840,(R Z4188 u78 78)⟩,⟨⟨Z1027,(R (R Z5542 u23 23) u87 87),Z1027,Z1027⟩,⟨(R u107 Z2232 107),Z7423,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3047,Z4620⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5052,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1432,Z5861,Z1432,Z1432⟩,⟨(R Z2485 u128 128),(R (R Z7684 u64 64) u128 128),(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3495⟩,⟨⟨(R u107 Z545 107),Z5203,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u107 Z1815 107),(R (R Z6792 u64 64) u128 128),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2669,Z3829⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5388,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u72 Z2082 72),(R Z7301 u16 16),(R u72 Z2082 72),(R u72 Z2082 72)⟩,Z2876,(R (R Z4260 u23 23) u87 87)⟩,⟨⟨Z1099,(R (R Z5571 u23 23) u87 87),Z1099,Z1099⟩,⟨(R u43 Z2250 43),(R Z7451 u92 92),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3105,Z4726⟩⟩,⟨⟨⟨(R u72 Z186 72),(R (R (R Z5074 u23 23) u78 78) u87 87),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u93 Z1516 93),(R (R Z6232 u64 64) u128 128),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u113 Z2517 113),(R (R (R Z7775 u30 30) u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3570⟩,⟨⟨(R Z591 u16 16),(R (R Z5234 u23 23) u87 87),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1861,(R (R (R Z6855 u30 30) u64 64) u128 128),Z1861,Z1861⟩,(R u113 Z2712 113),Z3878⟩,⟨⟨(R Z983 u87 87),(R (R (R Z5422 u23 23) u86 86) u87 87),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7337 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2958,(R (R Z4412 u23 23) u87 87)⟩,⟨⟨(R (R Z1249 u86 86) u87 87),Z5663,(R (R Z1249 u86 86) u87 87),(R (R Z1249 u86 86) u87 87)⟩,⟨(R u45 Z2301 45),Z7507,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R (R Z3184 u30 30) u64 64),Z4934⟩⟩,⟨⟨⟨(R u72 Z386 72),(R (R (R Z5110 u23 23) u78 78) u87 87),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u93 Z1610 93),(R (R Z6398 u64 64) u128 128),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u113 Z2555 113),(R (R Z7842 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3680⟩,⟨⟨(R (R (R Z692 u6 6) u16 16) u30 30),Z5283,(R (R (R Z692 u6 6) u16 16) u30 30),(R (R (R Z692 u6 6) u16 16) u30 30)⟩,⟨(R u102 Z1981 102),Z7190,(R u102 Z1981 102),(R u102 Z1981 102)⟩,(R u102 Z2774 102),Z4120⟩,⟨⟨Z1000,(R Z5494 u86 86),Z1000,Z1000⟩,⟨Z2206,(R Z7390 u16 16),Z2206,Z2206⟩,(R Z2997 u90 90),Z4510⟩,⟨⟨(R (R u26 Z1330 26) u30 30),Z5760,(R (R u26 Z1330 26) u30 30),(R (R u26 Z1330 26) u30 30)⟩,⟨(R u109 Z2328 109),(R Z7598 u30 30),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R Z3260 u128 128),(R (R Z4967 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z5023,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z1418,Z5810,Z1418,Z1418⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7663,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3452⟩,⟨⟨(R u26 Z475 26),(R Z5182 u78 78),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z6712 u64 64) u128 128),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2650,Z3773⟩,⟨⟨(R u72 Z811 72),Z5353,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z2047,(R (R (R Z7256 u64 64) u92 92) u128 128),Z2047,Z2047⟩,Z2846,Z4208⟩,⟨⟨(R Z1036 u92 92),(R (R Z5547 u23 23) u87 87),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u107 Z2238 107),Z7429,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R Z3074 u64 64),Z4688⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5056,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1495 93),Z5865,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2495 49),(R Z7695 u92 92),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3501⟩,⟨⟨(R u107 Z554 107),Z5207,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u107 Z1828 107),Z6803,(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2673,Z3859⟩,⟨⟨(R u26 Z901 26),Z5401,(R u26 Z901 26),(R u26 Z901 26)⟩,⟨(R u102 Z2086 102),(R Z7309 u16 16),(R u102 Z2086 102),(R u102 Z2086 102)⟩,(R Z2887 u128 128),(R (R (R Z4314 u23 23) u86 86) u87 87)⟩,⟨⟨Z1212,(R (R Z5575 u23 23) u87 87),Z1212,Z1212⟩,⟨(R u107 Z2270 107),(R Z7457 u30 30),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u109 Z3139 109),(R (R (R Z4907 u23 23) u78 78) u87 87)⟩⟩,⟨⟨⟨Z300,(R Z5083 u78 78),Z300,Z300⟩,⟨(R (R (R Z1571 u78 78) u86 86) u90 90),(R Z6272 u16 16),(R (R (R Z1571 u78 78) u86 86) u90 90),(R (R (R Z1571 u78 78) u86 86) u90 90)⟩,⟨(R u49 Z2523 49),(R Z7782 u30 30),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3614⟩,⟨⟨Z613,Z5253,Z613,Z613⟩,⟨Z1884,(R Z7055 u16 16),Z1884,Z1884⟩,(R u113 Z2719 113),Z3882⟩,⟨⟨(R Z988 u87 87),(R (R (R Z5427 u23 23) u86 86) u87 87),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z2175,(R (R Z7344 u16 16) u30 30),Z2175,Z2175⟩,(R u26 Z2965 26),(R (R Z4420 u23 23) u87 87)⟩,⟨⟨(R Z1304 u90 90),Z5669,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u45 Z2311 45),(R (R (R Z7538 u30 30) u64 64) u128 128),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R Z3206 u128 128),Z4943⟩⟩,⟨⟨⟨(R u72 (R u70 Z391 70) 72),(R (R (R Z5114 u23 23) u78 78) u87 87),(R u72 (R u70 Z391 70) 72),(R u72 (R u70 Z391 70) 72)⟩,⟨Z1625,(R (R Z6492 u64 64) u128 128),Z1625,Z1625⟩,⟨(R u49 Z2576 49),(R (R Z7851 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3708⟩,⟨⟨(R (R (R Z697 u6 6) u16 16) u30 30),Z5305,(R (R (R Z697 u6 6) u16 16) u30 30),(R (R (R Z697 u6 6) u16 16) u30 30)⟩,⟨(R u102 (R u70 Z1988 70) 102),Z7198,(R u102 (R u70 Z1988 70) 102),(R u102 (R u70 Z1988 70) 102)⟩,Z2795,(R Z4142 u78 78)⟩,⟨⟨Z1004,(R Z5502 u86 86),Z1004,Z1004⟩,⟨(R u43 Z2213 43),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u43 Z3009 43),Z4568⟩,⟨⟨Z1365,Z5773,Z1365,Z1365⟩,⟨(R u45 Z2333 45),Z7608,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3322,(R (R Z4973 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z5042,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u26 Z1424 26),Z5846,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R Z2457 u16 16),Z7674,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3460⟩,⟨⟨(R (R Z507 u66 66) u78 78),(R Z5186 u78 78),(R (R Z507 u66 66) u78 78),(R (R Z507 u66 66) u78 78)⟩,⟨Z1731,(R Z6766 u16 16),Z1731,Z1731⟩,Z2654,Z3800⟩,⟨⟨Z822,Z5360,Z822,Z822⟩,⟨Z2055,(R (R Z7286 u64 64) u128 128),Z2055,Z2055⟩,Z2853,Z4232⟩,⟨⟨(R Z1040 u92 92),(R (R Z5554 u23 23) u87 87),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z2242,Z7438,Z2242,Z2242⟩,(R Z3078 u64 64),Z4698⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z5063 u78 78),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u93 Z1499 93),Z5869,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2508 113),(R (R Z7732 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3519⟩,⟨⟨Z559,(R (R Z5223 u23 23) u87 87),Z559,Z559⟩,⟨Z1841,(R Z6820 u30 30),Z1841,Z1841⟩,Z2677,Z3863⟩,⟨⟨(R (R Z932 u66 66) u86 86),Z5410,(R (R Z932 u66 66) u86 86),(R (R Z932 u66 66) u86 86)⟩,⟨(R u102 (R u72 Z2090 72) 102),(R Z7320 u16 16),(R u102 (R u72 Z2090 72) 102),(R u102 (R u72 Z2090 72) 102)⟩,(R Z2891 u128 128),(R (R Z4384 u23 23) u87 87)⟩,⟨⟨(R (R Z1222 u8 8) u23 23),(R (R Z5579 u23 23) u87 87),(R (R Z1222 u8 8) u23 23),(R (R Z1222 u8 8) u23 23)⟩,⟨(R u107 Z2274 107),(R (R Z7473 u64 64) u128 128),(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R u109 (R u93 Z3147 93) 109),(R Z4916 u78 78)⟩⟩,⟨⟨⟨(R u72 Z335 72),(R Z5087 u78 78),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1582,(R Z6310 u92 92),Z1582,Z1582⟩,⟨(R u49 Z2529 49),(R (R (R Z7795 u30 30) u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3619⟩,⟨⟨(R Z617 u92 92),Z5268,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1888,(R Z7174 u16 16),Z1888,Z1888⟩,Z2734,Z4056⟩,⟨⟨Z992,(R Z5445 u86 86),Z992,Z992⟩,⟨Z2180,(R (R Z7357 u16 16) u92 92),Z2180,Z2180⟩,Z2983,Z4486⟩,⟨⟨(R u26 Z1315 26),Z5697,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u109 Z2316 109),(R Z7568 u92 92),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3210 u128 128),(R (R (R Z4952 u23 23) u86 86) u87 87)⟩⟩,⟨⟨⟨(R u72 (R u70 Z395 70) 72),(R Z5151 u78 78),(R u72 (R u70 Z395 70) 72),(R u72 (R u70 Z395 70) 72)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z6568 u64 64) u92 92) u128 128),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,(R u113 Z2603 113),Z3716⟩,⟨⟨(R Z748 u16 16),Z5309,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z2006,Z7215,Z2006,Z2006⟩,Z2819,(R Z4156 u78 78)⟩,⟨⟨Z1008,(R (R Z5523 u23 23) u87 87),Z1008,Z1008⟩,⟨(R u43 Z2223 43),Z7408,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u107 Z3031 107),Z4576⟩,⟨⟨Z1385,Z5777,Z1385,Z1385⟩,⟨(R u109 Z2356 109),(R (R Z7632 u64 64) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3351,(R (R Z4977 u23 23) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4999,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1410 u92 92),Z5782,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 (R u102 Z2363 102) 109),(R (R (R Z7651 u64 64) u92 92) u128 128),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,Z3382⟩,⟨⟨Z406,(R Z5158 u78 78),Z406,Z406⟩,⟨Z1659,Z6662,Z1659,Z1659⟩,(R u113 Z2616 113),Z3758⟩,⟨⟨Z773,(R (R Z5330 u23 23) u87 87),Z773,Z773⟩,⟨Z2021,(R Z7238 u92 92),Z2021,Z2021⟩,(R Z2837 u87 87),(R Z4172 u78 78)⟩,⟨⟨Z1021,(R (R Z5529 u23 23) u87 87),Z1021,Z1021⟩,⟨(R u107 Z2228 107),Z7415,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u107 Z3042 107),Z4608⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5048,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u26 Z1429 26),Z5858,(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨(R Z2482 u128 128),(R (R Z7681 u64 64) u128 128),(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3488⟩,⟨⟨(R u43 Z522 43),Z5196,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1781 u66 66),(R Z6777 u16 16),(R Z1781 u66 66),(R Z1781 u66 66)⟩,Z2664,Z3818⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5378,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u102 Z2077 102),(R Z7295 u16 16),(R u102 Z2077 102),(R u102 Z2077 102)⟩,Z2869,Z4250⟩,⟨⟨(R Z1067 u29 29),(R (R Z5567 u23 23) u87 87),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨(R u43 Z2247 43),(R Z7447 u92 92),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R Z3102 u92 92),Z4716⟩⟩,⟨⟨⟨Z175,(R Z5070 u78 78),Z175,Z175⟩,⟨(R u93 Z1510 93),(R (R Z6026 u64 64) u128 128),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u113 Z2513 113),(R (R (R Z7765 u64 64) u92 92) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3547⟩,⟨⟨(R Z588 u16 16),(R (R Z5231 u23 23) u87 87),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1856,(R Z6849 u30 30),Z1856,Z1856⟩,(R u49 Z2688 49),Z3874⟩,⟨⟨Z960,Z5417,Z960,Z960⟩,⟨(R u72 Z2095 72),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u72 Z2095 72),(R u72 Z2095 72)⟩,Z2942,(R (R Z4404 u23 23) u87 87)⟩,⟨⟨Z1245,(R (R Z5584 u23 23) u87 87),Z1245,Z1245⟩,⟨(R u45 Z2297 45),(R (R Z7485 u64 64) u128 128),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R (R Z3180 u30 30) u64 64),Z4925⟩⟩,⟨⟨⟨(R u72 (R u70 Z383 70) 72),(R (R (R Z5106 u23 23) u78 78) u87 87),(R u72 (R u70 Z383 70) 72),(R u72 (R u70 Z383 70) 72)⟩,⟨Z1604,(R (R Z6348 u64 64) u128 128),Z1604,Z1604⟩,⟨(R u113 Z2552 113),Z7834,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3641⟩,⟨⟨(R u109 Z657 109),Z5280,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u102 Z1975 102),(R Z7185 u16 16),(R u102 Z1975 102),(R u102 Z1975 102)⟩,(R u102 Z2768 102),Z4100⟩,⟨⟨Z997,(R Z5477 u86 86),Z997,Z997⟩,⟨Z2203,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2203,Z2203⟩,(R Z2994 u90 90),Z4502⟩,⟨⟨(R u26 Z1323 26),Z5707,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u109 Z2325 109),Z7584,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3236 u64 64),(R Z4961 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5016,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u26 Z1415 26),Z5786,(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7656 u30 30),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3437⟩,⟨⟨Z459,(R Z5174 u78 78),Z459,Z459⟩,⟨(R (R Z1674 u92 92) u128 128),(R (R Z6705 u64 64) u128 128),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,Z2646,Z3762⟩,⟨⟨(R u72 Z808 72),(R (R Z5337 u23 23) u87 87),(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z2043,(R Z7251 u92 92),Z2043,Z2043⟩,Z2841,(R (R Z4198 u23 23) u87 87)⟩,⟨⟨Z1028,(R (R Z5544 u23 23) u87 87),Z1028,Z1028⟩,⟨(R u107 Z2233 107),(R Z7424 u92 92),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3052,Z4674⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5053,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1433,Z5862,Z1433,Z1433⟩,⟨(R Z2486 u128 128),(R (R Z7686 u64 64) u128 128),(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3496⟩,⟨⟨(R u107 Z547 107),Z5204,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u107 Z1818 107),Z6794,(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2670,Z3830⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5389,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z2083,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2083,Z2083⟩,Z2878,Z4266⟩,⟨⟨Z1102,(R (R Z5572 u23 23) u87 87),Z1102,Z1102⟩,⟨(R u43 Z2251 43),(R (R (R Z7452 u64 64) u92 92) u128 128),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u45 Z3108 45),Z4732⟩⟩,⟨⟨⟨Z187,(R Z5076 u78 78),Z187,Z187⟩,⟨(R u93 Z1517 93),(R Z6236 u16 16),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u113 Z2518 113),(R Z7776 u30 30),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3572⟩,⟨⟨Z593,Z5248,Z593,Z593⟩,⟨Z1866,Z6875,Z1866,Z1866⟩,(R u113 Z2713 113),Z3879⟩,⟨⟨(R Z984 u87 87),(R (R (R Z5424 u23 23) u86 86) u87 87),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7338 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u26 Z2959 26),(R (R Z4414 u23 23) u87 87)⟩,⟨⟨Z1254,Z5665,Z1254,Z1254⟩,⟨(R u45 Z2307 45),(R (R Z7511 u64 64) u128 128),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3202,Z4935⟩⟩,⟨⟨⟨(R u72 Z387 72),(R (R (R Z5111 u23 23) u78 78) u87 87),(R u72 Z387 72),(R u72 Z387 72)⟩,⟨(R u93 Z1611 93),(R (R Z6448 u64 64) u128 128),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u113 Z2556 113),Z7843,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3684⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z5284,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u102 (R u70 Z1982 70) 102),Z7191,(R u102 (R u70 Z1982 70) 102),(R u102 (R u70 Z1982 70) 102)⟩,(R u102 Z2777 102),(R Z4124 u78 78)⟩,⟨⟨Z1001,(R Z5495 u86 86),Z1001,Z1001⟩,⟨(R u43 Z2210 43),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R Z2998 u90 90),Z4554⟩,⟨⟨(R (R u26 Z1333 26) u30 30),Z5769,(R (R u26 Z1333 26) u30 30),(R (R u26 Z1333 26) u30 30)⟩,⟨Z2329,(R Z7599 u30 30),Z2329,Z2329⟩,(R Z3261 u128 128),(R (R Z4969 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5025,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1419,Z5811,Z1419,Z1419⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7666 u64 64) u128 128),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3454⟩,⟨⟨(R u26 Z478 26),(R Z5183 u78 78),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6732 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z2651,Z3793⟩,⟨⟨(R u72 Z812 72),Z5354,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z2048,(R (R (R Z7264 u30 30) u64 64) u128 128),Z2048,Z2048⟩,Z2847,Z4216⟩,⟨⟨(R Z1037 u92 92),(R (R Z5548 u23 23) u87 87),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u107 Z2239 107),Z7432,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R Z3075 u64 64),Z4690⟩⟩,⟨⟨⟨Z139,(R Z5057 u78 78),Z139,Z139⟩,⟨(R u93 Z1496 93),Z5866,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2505 49),(R (R (R Z7696 u64 64) u92 92) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3505⟩,⟨⟨(R u107 Z556 107),(R (R (R Z5208 u23 23) u86 86) u87 87),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1833,(R (R Z6805 u64 64) u128 128),Z1833,Z1833⟩,Z2674,Z3860⟩,⟨⟨Z906,Z5407,Z906,Z906⟩,⟨(R u102 Z2087 102),(R (R Z7310 u16 16) u92 92),(R u102 Z2087 102),(R u102 Z2087 102)⟩,(R Z2888 u128 128),(R (R Z4374 u23 23) u87 87)⟩,⟨⟨Z1214,(R (R Z5576 u23 23) u87 87),Z1214,Z1214⟩,⟨(R u107 Z2271 107),(R (R (R Z7460 u30 30) u64 64) u128 128),(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u109 (R u93 Z3141 93) 109),(R Z4911 u78 78)⟩⟩,⟨⟨⟨(R (R Z323 u8 8) u23 23),(R Z5084 u78 78),(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨Z1572,(R (R (R Z6292 u16 16) u64 64) u128 128),Z1572,Z1572⟩,⟨(R u49 Z2525 49),(R (R (R Z7786 u30 30) u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3615⟩,⟨⟨(R Z614 u92 92),Z5255,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1885,(R Z7056 u16 16),Z1885,Z1885⟩,(R u113 Z2720 113),Z3884⟩,⟨⟨Z989,(R (R (R Z5428 u23 23) u86 86) u87 87),Z989,Z989⟩,⟨Z2176,(R Z7348 u16 16),Z2176,Z2176⟩,Z2973,Z4474⟩,⟨⟨(R u26 Z1309 26),Z5677,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u45 Z2312 45),(R (R Z7545 u64 64) u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3207 u128 128),Z4948⟩⟩,⟨⟨⟨(R u72 (R u70 Z392 70) 72),(R Z5128 u78 78),(R u72 (R u70 Z392 70) 72),(R u72 (R u70 Z392 70) 72)⟩,⟨Z1630,(R (R Z6532 u64 64) u128 128),Z1630,Z1630⟩,⟨(R u49 Z2579 49),(R (R Z7852 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3710⟩,⟨⟨Z724,Z5306,Z724,Z724⟩,⟨(R u102 (R u70 Z1989 70) 102),Z7200,(R u102 (R u70 Z1989 70) 102),(R u102 (R u70 Z1989 70) 102)⟩,(R Z2810 u23 23),(R Z4144 u78 78)⟩,⟨⟨Z1005,(R Z5503 u86 86),Z1005,Z1005⟩,⟨(R u43 Z2214 43),Z7399,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u43 Z3016 43),Z4570⟩,⟨⟨Z1371,Z5774,Z1371,Z1371⟩,⟨(R u45 Z2335 45),(R (R Z7611 u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3325,(R (R Z4974 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z5044,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u26 Z1425 26),Z5854,(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7675,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3462⟩,⟨⟨(R (R (R Z510 u66 66) u78 78) u90 90),(R Z5190 u78 78),(R (R (R Z510 u66 66) u78 78) u90 90),(R (R (R Z510 u66 66) u78 78) u90 90)⟩,⟨(R Z1754 u38 38),(R Z6767 u16 16),(R Z1754 u38 38),(R Z1754 u38 38)⟩,Z2659,Z3810⟩,⟨⟨(R u72 Z823 72),Z5361,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z2057,(R (R Z7291 u64 64) u128 128),Z2057,Z2057⟩,Z2856,Z4234⟩,⟨⟨(R Z1041 u92 92),(R (R Z5555 u23 23) u87 87),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u43 Z2243 43),Z7440,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3080,Z4702⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z5064 u78 78),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u93 Z1500 93),Z5870,(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u113 Z2509 113),(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3521⟩,⟨⟨Z565,(R (R Z5225 u23 23) u87 87),Z565,Z565⟩,⟨Z1847,Z6824,Z1847,Z1847⟩,Z2678,Z3864⟩,⟨⟨(R (R (R Z934 u66 66) u86 86) u90 90),Z5411,(R (R (R Z934 u66 66) u86 86) u90 90),(R (R (R Z934 u66 66) u86 86) u90 90)⟩,⟨(R u102 (R u72 Z2091 72) 102),(R (R Z7322 u16 16) u92 92),(R u102 (R u72 Z2091 72) 102),(R u102 (R u72 Z2091 72) 102)⟩,(R Z2892 u128 128),(R (R Z4388 u23 23) u87 87)⟩,⟨⟨(R Z1223 u23 23),(R (R Z5580 u23 23) u87 87),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R u107 Z2275 107),(R (R Z7478 u64 64) u128 128),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u109 (R u93 Z3150 93) 109),(R Z4919 u78 78)⟩⟩,⟨⟨⟨(R (R Z352 u69 69) u87 87),(R (R (R (R Z5088 u23 23) u78 78) u86 86) u87 87),(R (R Z352 u69 69) u87 87),(R (R Z352 u69 69) u87 87)⟩,⟨Z1591,(R Z6312 u92 92),Z1591,Z1591⟩,⟨(R u49 Z2532 49),(R (R (R Z7796 u30 30) u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3620⟩,⟨⟨Z618,Z5271,Z618,Z618⟩,⟨Z1889,(R Z7176 u16 16),Z1889,Z1889⟩,Z2749,(R (R Z4068 u23 23) u87 87)⟩,⟨⟨Z993,(R Z5449 u86 86),Z993,Z993⟩,⟨Z2199,(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),Z2199,Z2199⟩,Z2984,Z4492⟩,⟨⟨(R u26 Z1316 26),Z5699,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u109 Z2317 109),(R Z7569 u30 30),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3211,(R Z4954 u86 86)⟩⟩,⟨⟨⟨(R u72 Z396 72),(R Z5152 u78 78),(R u72 Z396 72),(R u72 Z396 72)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R (R Z6598 u30 30) u64 64) u128 128),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,(R u113 Z2604 113),Z3719⟩,⟨⟨(R Z749 u16 16),Z5310,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z2009,Z7223,Z2009,Z2009⟩,Z2821,(R Z4165 u78 78)⟩,⟨⟨Z1009,(R (R Z5525 u23 23) u87 87),Z1009,Z1009⟩,⟨(R u43 Z2224 43),(R (R Z7410 u64 64) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u107 Z3033 107),Z4584⟩,⟨⟨Z1400,Z5778,Z1400,Z1400⟩,⟨(R u109 (R u102 Z2357 102) 109),Z7639,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,Z3352,(R (R Z4978 u23 23) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z5000,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1411 u92 92),Z5783,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7653 u30 30),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3432⟩,⟨⟨(R u65 Z434 65),(R Z5159 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1665,(R (R Z6669 u64 64) u128 128),Z1665,Z1665⟩,(R u113 Z2617 113),Z3759⟩,⟨⟨Z774,(R (R Z5333 u23 23) u87 87),Z774,Z774⟩,⟨Z2022,Z7242,Z2022,Z2022⟩,(R Z2838 u87 87),(R Z4176 u78 78)⟩,⟨⟨Z1022,(R (R Z5530 u23 23) u87 87),Z1022,Z1022⟩,⟨(R u107 Z2229 107),Z7421,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u107 Z3044 107),Z4616⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5049,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1430,Z5859,Z1430,Z1430⟩,⟨Z2483,Z7682,Z2483,Z2483⟩,Z3489⟩,⟨⟨(R u43 Z531 43),Z5199,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1784,(R Z6784 u30 30),Z1784,Z1784⟩,Z2665,Z3821⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5385,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u102 Z2078 102),(R (R Z7297 u16 16) u92 92),(R u102 Z2078 102),(R u102 Z2078 102)⟩,Z2870,Z4252⟩,⟨⟨(R (R (R Z1091 u69 69) u86 86) u87 87),(R (R Z5568 u23 23) u87 87),(R (R (R Z1091 u69 69) u86 86) u87 87),(R (R (R Z1091 u69 69) u86 86) u87 87)⟩,⟨(R u43 Z2248 43),(R Z7448 u92 92),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R (R Z3103 u92 92) u128 128),Z4720⟩⟩,⟨⟨⟨(R u72 Z184 72),(R Z5071 u78 78),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u93 Z1513 93),(R Z6172 u16 16),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u113 Z2515 113),(R (R (R Z7767 u64 64) u92 92) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3550⟩,⟨⟨Z589,(R (R Z5232 u23 23) u87 87),Z589,Z589⟩,⟨Z1858,(R Z6850 u30 30),Z1858,Z1858⟩,(R u49 Z2694 49),Z3875⟩,⟨⟨Z970,(R (R (R Z5419 u23 23) u86 86) u87 87),Z970,Z970⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7332 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2946,(R (R Z4408 u23 23) u87 87)⟩,⟨⟨(R u72 Z1246 72),(R (R Z5585 u23 23) u87 87),(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R u45 Z2299 45),(R (R Z7488 u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R (R Z3181 u30 30) u64 64),Z4932⟩⟩,⟨⟨⟨(R u72 Z384 72),(R (R (R Z5108 u23 23) u78 78) u87 87),(R u72 Z384 72),(R u72 Z384 72)⟩,⟨Z1605,Z6356,Z1605,Z1605⟩,⟨(R u113 Z2553 113),Z7837,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3654⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5281,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u102 (R u70 Z1976 70) 102),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u102 (R u70 Z1976 70) 102),(R u102 (R u70 Z1976 70) 102)⟩,Z2771,Z4108⟩,⟨⟨Z998,(R Z5478 u86 86),Z998,Z998⟩,⟨Z2204,(R Z7383 u16 16),Z2204,Z2204⟩,(R Z2995 u90 90),Z4506⟩,⟨⟨(R u26 Z1327 26),Z5756,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u109 Z2326 109),(R Z7593 u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3237,(R Z4963 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5018,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u26 Z1416 26),Z5787,(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7657 u30 30),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3439⟩,⟨⟨(R u26 Z471 26),(R Z5180 u78 78),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R (R Z1676 u92 92) u128 128),(R (R Z6708 u64 64) u128 128),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,Z2647,Z3763⟩,⟨⟨Z809,(R (R Z5338 u23 23) u87 87),Z809,Z809⟩,⟨Z2044,(R Z7254 u92 92),Z2044,Z2044⟩,Z2843,(R (R Z4200 u23 23) u87 87)⟩,⟨⟨Z1031,(R (R Z5545 u23 23) u87 87),Z1031,Z1031⟩,⟨(R u107 Z2234 107),(R Z7425 u30 30),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3067,Z4676⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5054,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1493 93),Z5863,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2490 49),(R (R Z7687 u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3498⟩,⟨⟨(R u107 Z548 107),Z5205,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u107 Z1819 107),(R Z6796 u92 92),(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2671,Z3854⟩,⟨⟨Z883,Z5398,Z883,Z883⟩,⟨(R u72 Z2084 72),(R Z7307 u16 16),(R u72 Z2084 72),(R u72 Z2084 72)⟩,Z2879,Z4280⟩,⟨⟨Z1108,(R (R Z5573 u23 23) u87 87),Z1108,Z1108⟩,⟨(R u43 Z2252 43),(R Z7454 u30 30),(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R u109 Z3134 109),(R Z4904 u78 78)⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z5078 u78 78),(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u93 Z1518 93),(R Z6252 u16 16),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u113 Z2519 113),(R Z7777 u30 30),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3575⟩,⟨⟨Z602,Z5249,Z602,Z602⟩,⟨Z1877,(R (R Z6877 u64 64) u128 128),Z1877,Z1877⟩,(R u113 Z2714 113),Z3880⟩,⟨⟨(R Z985 u87 87),(R (R (R Z5425 u23 23) u86 86) u87 87),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7341 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u26 Z2962 26),(R (R Z4416 u23 23) u87 87)⟩,⟨⟨(R u93 Z1292 93),Z5667,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2309 45),(R Z7526 u92 92),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3203,Z4936⟩⟩,⟨⟨⟨(R u72 Z388 72),(R (R (R Z5112 u23 23) u78 78) u87 87),(R u72 Z388 72),(R u72 Z388 72)⟩,⟨(R u93 Z1614 93),(R Z6456 u92 92),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u113 Z2557 113),(R (R Z7847 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3690⟩,⟨⟨(R (R (R Z695 u6 6) u16 16) u30 30),Z5302,(R (R (R Z695 u6 6) u16 16) u30 30),(R (R (R Z695 u6 6) u16 16) u30 30)⟩,⟨(R u102 (R u70 Z1985 70) 102),(R Z7192 u92 92),(R u102 (R u70 Z1985 70) 102),(R u102 (R u70 Z1985 70) 102)⟩,(R Z2782 u86 86),(R (R (R Z4134 u23 23) u78 78) u87 87)⟩,⟨⟨Z1002,(R Z5496 u86 86),Z1002,Z1002⟩,⟨(R u43 Z2211 43),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u43 Z2211 43),(R u43 Z2211 43)⟩,Z2999,Z4556⟩,⟨⟨Z1360,Z5770,Z1360,Z1360⟩,⟨(R u45 Z2330 45),(R Z7601 u30 30),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3263,(R (R Z4970 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5028,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1420,Z5813,Z1420,Z1420⟩,⟨Z2435,(R (R Z7672 u64 64) u128 128),Z2435,Z2435⟩,Z3456⟩,⟨⟨Z489,(R Z5184 u78 78),Z489,Z489⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6764 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z2652,Z3794⟩,⟨⟨(R u72 Z820 72),Z5357,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z2049,Z7270,Z2049,Z2049⟩,Z2850,Z4220⟩,⟨⟨Z1038,(R (R Z5549 u23 23) u87 87),Z1038,Z1038⟩,⟨(R u107 Z2240 107),(R (R Z7433 u64 64) u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3076,Z4692⟩⟩,⟨⟨⟨Z141,(R (R (R Z5059 u23 23) u78 78) u87 87),Z141,Z141⟩,⟨(R u93 Z1497 93),Z5867,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2506 113),(R (R (R Z7704 u30 30) u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3506⟩,⟨⟨(R u107 Z557 107),(R Z5219 u86 86),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1837,(R Z6809 u30 30),Z1837,Z1837⟩,Z2675,Z3861⟩,⟨⟨(R (R (R Z930 u66 66) u86 86) u90 90),Z5408,(R (R (R Z930 u66 66) u86 86) u90 90),(R (R (R Z930 u66 66) u86 86) u90 90)⟩,⟨(R u102 (R u72 Z2088 72) 102),(R Z7318 u16 16),(R u102 (R u72 Z2088 72) 102),(R u102 (R u72 Z2088 72) 102)⟩,Z2889,(R (R Z4376 u23 23) u87 87)⟩,⟨⟨Z1216,(R (R Z5577 u23 23) u87 87),Z1216,Z1216⟩,⟨(R u107 Z2272 107),Z7464,(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u109 Z3143 109),(R Z4912 u78 78)⟩⟩,⟨⟨⟨(R u72 Z331 72),(R Z5085 u78 78),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1578,Z6296,Z1578,Z1578⟩,⟨(R u49 Z2526 49),(R (R (R Z7790 u30 30) u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3616⟩,⟨⟨(R Z615 u92 92),Z5256,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1886,(R (R (R Z7144 u30 30) u64 64) u128 128),Z1886,Z1886⟩,(R u113 Z2726 113),Z3885⟩,⟨⟨Z990,(R (R (R Z5429 u23 23) u86 86) u87 87),Z990,Z990⟩,⟨Z2178,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2178,Z2178⟩,Z2975,Z4476⟩,⟨⟨(R u26 Z1310 26),Z5679,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u109 Z2313 109),Z7558,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3208 u128 128),Z4949⟩⟩,⟨⟨⟨(R u72 (R u70 Z393 70) 72),(R Z5148 u78 78),(R u72 (R u70 Z393 70) 72),(R u72 (R u70 Z393 70) 72)⟩,⟨(R (R Z1646 u16 16) u30 30),(R (R Z6536 u30 30) u92 92),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,(R u49 Z2588 49),Z3713⟩,⟨⟨(R Z746 u16 16),Z5307,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u102 Z1990 102),(R (R Z7201 u64 64) u128 128),(R u102 Z1990 102),(R u102 Z1990 102)⟩,Z2815,(R Z4150 u78 78)⟩,⟨⟨Z1006,(R Z5507 u86 86),Z1006,Z1006⟩,⟨(R u43 Z2221 43),(R Z7401 u92 92),(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u43 Z3018 43),Z4572⟩,⟨⟨Z1372,Z5775,Z1372,Z1372⟩,⟨(R u45 Z2336 45),Z7628,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3328,(R (R Z4975 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨Z88,Z5045,Z88,Z88⟩,⟨(R u26 Z1426 26),Z5855,(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7677 u64 64) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3463⟩,⟨⟨(R (R (R Z511 u66 66) u78 78) u90 90),(R Z5191 u78 78),(R (R (R Z511 u66 66) u78 78) u90 90),(R (R (R Z511 u66 66) u78 78) u90 90)⟩,⟨(R u102 Z1768 102),(R (R Z6769 u16 16) u92 92),(R u102 Z1768 102),(R u102 Z1768 102)⟩,Z2661,Z3811⟩,⟨⟨(R Z826 u78 78),Z5362,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z2066,(R (R Z7292 u64 64) u128 128),Z2066,Z2066⟩,Z2859,Z4240⟩,⟨⟨Z1042,(R (R Z5556 u23 23) u87 87),Z1042,Z1042⟩,⟨(R u43 Z2244 43),Z7442,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R Z3099 u128 128),Z4704⟩⟩,⟨⟨⟨Z165,(R Z5066 u78 78),Z165,Z165⟩,⟨(R u93 Z1501 93),Z5972,(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u113 Z2510 113),(R (R (R Z7747 u64 64) u92 92) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3525⟩,⟨⟨Z579,(R (R Z5226 u23 23) u87 87),Z579,Z579⟩,⟨Z1849,(R (R Z6828 u64 64) u128 128),Z1849,Z1849⟩,Z2679,Z3866⟩,⟨⟨Z936,Z5413,Z936,Z936⟩,⟨Z2092,(R Z7325 u16 16),Z2092,Z2092⟩,(R u113 Z2921 113),(R (R Z4396 u23 23) u87 87)⟩,⟨⟨(R (R Z1224 u8 8) u23 23),(R (R Z5581 u23 23) u87 87),(R (R Z1224 u8 8) u23 23),(R (R Z1224 u8 8) u23 23)⟩,⟨(R u107 Z2276 107),Z7480,(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u109 (R u93 Z3151 93) 109),(R Z4920 u78 78)⟩⟩,⟨⟨⟨(R u72 (R u70 Z380 70) 72),(R (R Z5098 u78 78) u86 86),(R u72 (R u70 Z380 70) 72),(R u72 (R u70 Z380 70) 72)⟩,⟨(R u93 Z1599 93),(R Z6316 u30 30),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u113 Z2549 113),(R (R Z7814 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3632⟩,⟨⟨(R u45 Z622 45),Z5274,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1890,(R (R Z7178 u16 16) u92 92),Z1890,Z1890⟩,(R Z2757 u38 38),Z4076⟩,⟨⟨Z994,(R Z5451 u86 86),Z994,Z994⟩,⟨Z2200,(R (R Z7368 u16 16) u30 30),Z2200,Z2200⟩,Z2986,Z4494⟩,⟨⟨(R u26 Z1317 26),Z5700,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u109 Z2320 109),Z7570,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3232 u64 64),(R Z4957 u86 86)⟩⟩,⟨⟨⟨(R u72 Z397 72),(R Z5153 u78 78),(R u72 Z397 72),(R u72 Z397 72)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z6600 u30 30) u64 64) u128 128),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,(R u113 Z2605 113),Z3722⟩,⟨⟨Z750,Z5312,Z750,Z750⟩,⟨Z2017,(R (R Z7226 u64 64) u128 128),Z2017,Z2017⟩,Z2834,(R Z4166 u78 78)⟩,⟨⟨Z1016,(R (R Z5526 u23 23) u87 87),Z1016,Z1016⟩,⟨(R u43 Z2225 43),Z7412,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u107 Z3035 107),Z4586⟩,⟨⟨(R Z1407 u92 92),Z5779,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2358 109),(R (R Z7642 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3353,Z4992⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22566 ok22566)
