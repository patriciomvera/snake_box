import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s38723 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 17114816755) (lf 8707800041680603316260) (lf 155653)) (node (lf 86441664369572064459407374) (lf 14228676692) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 864792845495992472) (lf 9371756731943835041836) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1826967) (lf 828737102253850632) (lf 1826967) (lf 1826967))) (node (node (lf 110511187370119) (lf 3375385) (lf 1044932977064640562) (lf 110511187370119)) (node (lf 10994736873683535806474) (lf 8265069165716397735952) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 106115624272048) (lf 9298086860234290741312) (lf 106115624272048) (lf 106115624272048)) (node (lf 778271) (lf 1071933684510588940) (lf 778271) (lf 778271))) (node (node (lf 711647915559436422) (lf 3424585) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 11142328850567661928462) (lf 9372080980121890029592) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 5302231115) (lf 14161133582) (lf 5302231115) (lf 5302231115)) (node (lf 16040911015) (lf 1044916484390223892) (lf 16040911015) (lf 16040911015))) (node (node (lf 954862087250813060) (lf 3441023) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 134702591025331) (lf 8264916051025648255006) (lf 134702591025331) (lf 134702591025331)) (node (lf 5436465169) (lf 1071979318806954034) (lf 5436465169) (lf 5436465169)) (node (lf 7449976913) (lf 13153894460) (lf 7449976913) (lf 7449976913)))) (node (node (node (lf 1597587) (lf 16980599029) (lf 8707691956389057855526) (lf 1597587)) (node (lf 1351717) (lf 7600743184681767469072) (lf 1351717) (lf 1351717)) (node (lf 35738221977629) (lf 9371873825534146887724) (lf 35738221977629) (lf 35738221977629)) (node (lf 15101272217) (lf 91268860657676) (lf 15101272217) (lf 15101272217))) (node (node (lf 80396297311661228071944203) (lf 3490079) (lf 1044949469739221052) (lf 80396297311661228071944203)) (node (lf 26941055082509) (lf 1143997876691763224) (lf 26941055082509) (lf 26941055082509)) (node (lf 125907571875973) (lf 138551887888456) (lf 125907571875973) (lf 125907571875973)) (node (lf 942187) (lf 107761669537806) (lf 942187) (lf 942187))) (node (node (lf 10035389090457605734408) (lf 3539285) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 3288702993) (lf 138546786926620) (lf 3288702993) (lf 3288702993)) (node (lf 100344827939109294114897932) (lf 14966669354) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449960523) (lf 127554355527716) (lf 7449960523) (lf 7449960523))) (node (node (lf 12282159251) (lf 810737553727979550) (lf 12282159251) (lf 12282159251)) (node (lf 34638441930791) (lf 112160789856286) (lf 34638441930791) (lf 34638441930791)) (node (lf 123709085573265) (lf 1071979319612260414) (lf 123709085573265) (lf 123709085573265)) (node (lf 16577896691) (lf 129756331606096) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 11074117765) (lf 17114718399) (lf 8560118005998136262698) (lf 11074117765)) (node (lf 6912548903) (lf 86871082516496) (lf 6912548903) (lf 6912548903)) (node (lf 8523358271) (lf 8265069185507607035956) (lf 8523358271) (lf 8523358271)) (node (lf 1810587) (lf 6789140486433576091660) (lf 1810587) (lf 1810587))) (node (node (lf 42334217707533) (lf 3162419) (lf 8560226106682844512324) (lf 42334217707533)) (node (lf 130304007577765) (lf 6641602569237720039448) (lf 130304007577765) (lf 130304007577765)) (node (lf 13490512007) (lf 9372081009808703979598) (lf 13490512007) (lf 13490512007)) (node (lf 8929278100447367282850) (lf 8781587005880947834894) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 936845489248239752) (lf 3162467) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12282405043) (lf 1144014369366392860) (lf 12282405043) (lf 12282405043)) (node (lf 8707854109071898132620) (lf 1004396186398179364) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315497005) (lf 11408998442) (lf 7315497005) (lf 7315497005))) (node (node (lf 119307280490633) (lf 139651063988264) (lf 119307280490633) (lf 119307280490633)) (node (lf 101717107859607) (lf 1144013269854748712) (lf 101717107859607) (lf 101717107859607)) (node (lf 1744981) (lf 96766150443016) (lf 1744981) (lf 1744981)) (node (lf 139104664576213) (lf 6789167521225479897124) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 13355835527) (lf 3514795) (lf 1044931877553012784) (lf 13355835527)) (node (lf 57728185999399) (lf 8264952072126085890064) (lf 57728185999399) (lf 57728185999399)) (node (lf 1144019871287656606) (lf 113261912113206) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 6241820749) (lf 6789194529629104635916) (lf 6241820749) (lf 6241820749))) (node (node (lf 918828891648401540) (lf 3375425) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 7449600049) (lf 105563317338136) (lf 7449600049) (lf 7449600049)) (node (lf 110514274869385) (lf 122604673794056) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906676933) (lf 738671706776043540) (lf 15906676933) (lf 15906676933))) (node (node (lf 46731190542357) (lf 3277173) (lf 46731190542357) (lf 46731190542357)) (node (lf 64325524299827) (lf 1144030862041055260) (lf 64325524299827) (lf 64325524299827)) (node (lf 131405532684431) (lf 1071979318001647654) (lf 131405532684431) (lf 131405532684431)) (node (lf 1957999) (lf 134152230699056) (lf 1957999) (lf 1957999))) (node (node (lf 1269899) (lf 12886237248) (lf 1269899) (lf 1269899)) (node (lf 35737953558553) (lf 1144026463994478632) (lf 35737953558553) (lf 35737953558553)) (node (lf 974931) (lf 8707601867903835865096) (lf 974931) (lf 974931)) (node (lf 8523800631) (lf 8781451909986754379812) (lf 8523800631) (lf 8523800631))))) (node (node (node (node (lf 1138821) (lf 2056427) (lf 765703200144965670) (lf 1138821)) (node (lf 999903581552459926) (lf 16912449571) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12819259563) (lf 100067101294636) (lf 12819259563) (lf 12819259563)) (node (lf 9076798002143725928598) (lf 1044909887320457224) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 110511187435657) (lf 3490073) (lf 1044936275599523896) (lf 110511187435657)) (node (lf 1417261) (lf 123154966773776) (lf 1417261) (lf 1417261)) (node (lf 1630403) (lf 138551351017536) (lf 1630403) (lf 1630403)) (node (lf 1826975) (lf 8707800028486463782924) (lf 1826975) (lf 1826975))) (node (node (lf 927828394321764486) (lf 3490125) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 3288702993) (lf 819741997224149020) (lf 3288702993) (lf 3288702993)) (node (lf 13893197963) (lf 1004396184921784334) (lf 13893197963) (lf 13893197963)) (node (lf 1908841) (lf 9002866873271107174420) (lf 1908841) (lf 1908841))) (node (node (lf 1677910023) (lf 107212047712272) (lf 1677910023) (lf 1677910023)) (node (lf 101716973625493) (lf 7379508364282998194206) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510223437) (lf 1004417078461595704) (lf 6510223437) (lf 6510223437)) (node (lf 7449747505) (lf 15972810812) (lf 7449747505) (lf 7449747505)))) (node (node (node (lf 1409359877) (lf 16980549853) (lf 8707718977986822127654) (lf 1409359877)) (node (lf 88255274378863047984037892) (lf 9371630615761105649680) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 33538661785629) (lf 139649520484396) (lf 33538661785629) (lf 33538661785629)) (node (lf 1007709) (lf 101164465455116) (lf 1007709) (lf 1007709))) (node (node (lf 13624254603) (lf 3227941) (lf 1062977062656868412) (lf 13624254603)) (node (lf 59926672416781) (lf 7822131139562495524888) (lf 59926672416781) (lf 59926672416781)) (node (lf 125908377182341) (lf 116561923440716) (lf 125908377182341) (lf 125908377182341)) (node (lf 1990885) (lf 130851414065166) (lf 1990885) (lf 1990885))) (node (node (lf 97316511015049) (lf 3539287) (lf 97316511015049) (lf 97316511015049)) (node (lf 4362477585) (lf 954857684640038940) (lf 4362477585) (lf 4362477585)) (node (lf 130305886871749) (lf 14966784056) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726059) (lf 93469628776486) (lf 15906726059) (lf 15906726059))) (node (node (lf 6715326495144419672198) (lf 10603749406) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 93694038668630720082395158) (lf 9298113863140357341214) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 123709085524113) (lf 76974940848136) (lf 123709085524113) (lf 123709085524113)) (node (lf 16846315699) (lf 134155988795496) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 13221798021) (lf 17114603713) (lf 1098971775351881770) (lf 13221798021)) (node (lf 126456052375714) (lf 864770297587630096) (lf 126456052375714) (lf 126456052375714)) (node (lf 69823216672799) (lf 9298113875234985246772) (lf 69823216672799) (lf 69823216672799)) (node (lf 1728715) (lf 8707601870102859120652) (lf 1728715) (lf 1728715))) (node (node (lf 95117487743115) (lf 3408183) (lf 8781713142954398154832) (lf 95117487743115)) (node (lf 1062946280693907620) (lf 6715425574329711493144) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8486430125394151096454) (lf 9372081013107238862932) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047258181) (lf 93468420816916) (lf 7047258181) (lf 7047258181))) (node (node (lf 3422773267) (lf 3178861) (lf 3422773267) (lf 3422773267)) (node (lf 16308936883) (lf 1008916274136809500) (lf 16308936883) (lf 16308936883)) (node (lf 61028197556239) (lf 1004407181514620964) (lf 61028197556239) (lf 61028197556239)) (node (lf 139104127639725) (lf 127554758180906) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 972878684850667668) (lf 11543273516) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 135802505322663) (lf 1008906378532012072) (lf 135802505322663) (lf 135802505322663)) (node (lf 102762974726248130400632852) (lf 104462731952136) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104664461493) (lf 8707628904894762926116) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 1122313) (lf 3293449) (lf 7674701315354766327856) (lf 1122313)) (node (lf 57727649128485) (lf 8264961079325340647440) (lf 57727649128485) (lf 57727649128485)) (node (lf 35738356228145) (lf 9298113876334496874550) (lf 35738356228145) (lf 35738356228145)) (node (lf 6241755165) (lf 7674638245168773726220) (lf 6241755165) (lf 6241755165))) (node (node (lf 2080514063) (lf 3506497) (lf 2080514063) (lf 2080514063)) (node (lf 7449436199) (lf 112160387203096) (lf 7449436199) (lf 7449436199)) (node (lf 128107668906181) (lf 1071979315988381704) (lf 128107668906181) (lf 128107668906181)) (node (lf 15369543845) (lf 6494019607249497178132) (lf 15369543845) (lf 15369543845))) (node (node (lf 83418980732527781374738436) (lf 3187075) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 33538930286629) (lf 810734797835272222) (lf 33538930286629) (lf 33538930286629)) (node (lf 8781650092566125265038) (lf 1004407181917274154) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1040495) (lf 114361155321906) (lf 1040495) (lf 1040495))) (node (node (lf 33537050976269) (lf 927851487487967304) (lf 33537050976269) (lf 33537050976269)) (node (lf 31339638497305) (lf 1144027563506122792) (lf 31339638497305) (lf 31339638497305)) (node (lf 974871) (lf 747672308961034248) (lf 974871) (lf 974871)) (node (lf 17114783927) (lf 8560118002699601379364) (lf 17114783927) (lf 17114783927))))) (node (node (node (node (lf 1138823) (lf 68727329366077) (lf 7010555472807673069606) (lf 1138823)) (node (lf 303139) (lf 17046986878) (lf 303139) (lf 303139)) (node (lf 16845791403) (lf 109962706092076) (lf 16845791403) (lf 16845791403)) (node (lf 5973385241) (lf 8781587002582412951560) (lf 5973385241) (lf 5973385241))) (node (node (lf 900803497552822404) (lf 3440925) (lf 8707908139066776682552) (lf 900803497552822404)) (node (lf 59926672416811) (lf 83565568294936) (lf 59926672416811) (lf 59926672416811)) (node (lf 46734412128261) (lf 8265060189303468556360) (lf 46734412128261) (lf 46734412128261)) (node (lf 1585320401457348696) (lf 81373390077966) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 26939175854093) (lf 3457359) (lf 26939175854093) (lf 26939175854093)) (node (lf 401449) (lf 1144001175226662940) (lf 401449) (lf 401449)) (node (lf 59928820162629) (lf 1044957718626762766) (lf 59928820162629) (lf 59928820162629)) (node (lf 128108541542600) (lf 93469494558756) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 2080563207) (lf 107212584583192) (lf 2080563207) (lf 2080563207)) (node (lf 828761849185206420) (lf 9297969747952281223198) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 53331750363153) (lf 122608297689148) (lf 53331750363153) (lf 53331750363153)) (node (lf 1657385143260479568) (lf 127556100358206) (lf 1657385143260479568) (lf 1657385143260479568)))) (node (node (node (lf 4630618117) (lf 14093884496544902529118) (lf 8707908129171172032550) (lf 4630618117)) (node (lf 125906229436549) (lf 819734300642738192) (lf 125906229436549) (lf 125906229436549)) (node (lf 11658630518499183001628) (lf 105565196386356) (lf 11658630518499183001628) (lf 11658630518499183001628)) (node (lf 1007691) (lf 114358605185036) (lf 1007691) (lf 1007691))) (node (node (lf 11476885643) (lf 3162407) (lf 1099008059235991612) (lf 11476885643)) (node (lf 59927477723149) (lf 819738698689347608) (lf 59927477723149) (lf 59927477723149)) (node (lf 8412670170696942895236) (lf 139651667968076) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990887) (lf 8560027918612425900046) (lf 1990887) (lf 1990887))) (node (node (lf 114908697043081) (lf 3318163) (lf 114908697043081) (lf 114908697043081)) (node (lf 105564995944592) (lf 864790088797028380) (lf 105564995944592) (lf 105564995944592)) (node (lf 130306960662733) (lf 14161526846) (lf 130306960662733) (lf 130306960662733)) (node (lf 16846250155) (lf 104464745218086) (lf 16846250155) (lf 16846250155))) (node (node (lf 10330573011789929414664) (lf 109964249595944) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 93696104730989123407757334) (lf 138549069316126) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1008921229322158224) (lf 6789032397843495747592) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 68727329415221) (lf 6494001601647080685604) (lf 68727329415221) (lf 68727329415221)))) (node (node (node (lf 4764803079) (lf 139654889996480) (lf 801737494722134064) (lf 4764803079)) (node (lf 26940786663461) (lf 9664004112) (lf 26940786663461) (lf 26940786663461)) (node (lf 17114341567) (lf 139650057355316) (lf 17114341567) (lf 17114341567)) (node (lf 1663131) (lf 6494019602851450667020) (lf 1663131) (lf 1663131))) (node (node (lf 112709673787525) (lf 3178809) (lf 112709673787525) (lf 112709673787525)) (node (lf 3288686631) (lf 9371756720948718764056) (lf 3288686631) (lf 3288686631)) (node (lf 57729796874309) (lf 1004379691844468744) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852564549) (lf 9932603412) (lf 7852564549) (lf 7852564549))) (node (node (lf 12013707411) (lf 3375473) (lf 12013707411) (lf 12013707411)) (node (lf 8929043885775664726162) (lf 13690830876) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 100949364644900102929432590) (lf 1071979317867429924) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 130307497500845) (lf 97868346441776) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1269787) (lf 12080930868) (lf 1269787) (lf 1269787)) (node (lf 9076626847213796245654) (lf 12885426216) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9003002018649834406084) (lf 130851011411976) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1135041812513980596) (lf 7010555471708161441828) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 22541666230281) (lf 3375377) (lf 8707800048277673082928) (lf 22541666230281)) (node (lf 31339370061833) (lf 7527136352371890192400) (lf 31339370061833) (lf 31339370061833)) (node (lf 1441187619047702584) (lf 138550679928886) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16980386013) (lf 828739301277106188) (lf 16980386013) (lf 16980386013))) (node (node (lf 5301854223) (lf 3195205) (lf 5301854223) (lf 5301854223)) (node (lf 4228177935) (lf 113259898847256) (lf 4228177935) (lf 4228177935)) (node (lf 128107132035209) (lf 1004403881369075724) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449927751) (lf 8560081965106489327636) (lf 7449927751) (lf 7449927751))) (node (node (lf 99516071190661) (lf 3416479) (lf 99516071190661) (lf 99516071190661)) (node (lf 64325255864357) (lf 927828389891735582) (lf 64325255864357) (lf 64325255864357)) (node (lf 53331750412365) (lf 116010288382000) (lf 53331750412365) (lf 53331750412365)) (node (lf 140203773452495) (lf 104465953177656) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10478164998020038606860) (lf 13690830883) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 11511056563710617616408) (lf 1144037459110920232) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1777863) (lf 8707610875103090622472) (lf 1777863) (lf 1777863)) (node (lf 8523849851) (lf 936838887815741476) (lf 8523849851) (lf 8523849851))))) (node (node (node (node (lf 1204363) (lf 14020088513050675347516) (lf 8781442903887011250214) (lf 1204363)) (node (lf 1351843) (lf 6641512492847125954576) (lf 1351843) (lf 1351843)) (node (lf 137451705548954) (lf 9371864818334892130348) (lf 137451705548954) (lf 137451705548954)) (node (lf 15101272277) (lf 6272559594774731063308) (lf 15101272277) (lf 15101272277))) (node (node (lf 2885787659) (lf 3359007) (lf 1071961172301299772) (lf 2885787659)) (node (lf 33538124898317) (lf 900803493189877784) (lf 33538124898317) (lf 33538124898317)) (node (lf 117111747322053) (lf 113263120072776) (lf 117111747322053) (lf 117111747322053)) (node (lf 1013431976714764496) (lf 96766553096206) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 44531361882121) (lf 3391829) (lf 44531361882121) (lf 44531361882121)) (node (lf 26941055115281) (lf 112155286634524) (lf 26941055115281) (lf 26941055115281)) (node (lf 100344827939109294114947140) (lf 950363984912433172) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638233288) (lf 11006345252) (lf 15638233288) (lf 15638233288))) (node (node (lf 10671562903) (lf 123158389325852) (lf 10671562903) (lf 10671562903)) (node (lf 1098979476296204436) (lf 9297978755151535980574) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 123709085573325) (lf 130856044576828) (lf 123709085573325) (lf 123709085573325)) (node (lf 1657384043480219696) (lf 129755526299716) (lf 1657384043480219696) (lf 1657384043480219696)))) (node (node (node (lf 10000343173) (lf 115457101795695841518534718) (lf 8560081977201117233194) (lf 10000343173)) (node (lf 1026919682161262724) (lf 1143993478645252112) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 4362592311) (lf 8265060178308352278580) (lf 4362592311) (lf 4362592311)) (node (lf 1827037) (lf 134149814779916) (lf 1827037) (lf 1827037))) (node (node (lf 15944059559947) (lf 3244331) (lf 8707800055974254477374) (lf 15944059559947)) (node (lf 95119232770189) (lf 1008889885857480728) (lf 95119232770189) (lf 95119232770189)) (node (lf 4899528711) (lf 123159127523406) (lf 4899528711) (lf 4899528711)) (node (lf 1925315) (lf 936826793187835918) (lf 1925315) (lf 1925315))) (node (node (lf 936828446616682632) (lf 3473761) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 11289650596080848748562) (lf 1135006070465789980) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 130306960629901) (lf 15571083368) (lf 130306960629901) (lf 130306960629901)) (node (lf 8389501035) (lf 130853024677926) (lf 8389501035) (lf 8389501035))) (node (node (lf 84122774184073) (lf 548904) (lf 84122774184073) (lf 84122774184073)) (node (lf 101717107957911) (lf 819754091852234792) (lf 101717107957911) (lf 101717107957911)) (node (lf 1745107) (lf 81372987424776) (lf 1745107) (lf 1745107)) (node (lf 68727329169461) (lf 7674593222366639472676) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 11208302727) (lf 3227907) (lf 8707691961886615994416) (lf 11208302727)) (node (lf 31339370061863) (lf 94567664025616) (lf 31339370061863) (lf 31339370061863)) (node (lf 12819292319) (lf 112162400469046) (lf 12819292319) (lf 12819292319)) (node (lf 6510321749) (lf 7231889365801174908940) (lf 6510321749) (lf 6510321749))) (node (node (lf 918813498284261508) (lf 3178813) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 4228259879) (lf 7822239225953552613400) (lf 4228259879) (lf 4228259879)) (node (lf 99135164195684672269221896) (lf 1004393985495842824) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443580645) (lf 134150351650836) (lf 16443580645) (lf 16443580645))) (node (node (lf 1220629) (lf 3482023) (lf 1220629) (lf 1220629)) (node (lf 31339638579221) (lf 13825064988) (lf 31339638579221) (lf 31339638579221)) (node (lf 131405666967695) (lf 1004403883113906214) (lf 131405666967695) (lf 131405666967695)) (node (lf 1067481769849749676) (lf 114361021104176) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10671579283) (lf 12215148598) (lf 10671579283) (lf 10671579283)) (node (lf 35737953558581) (lf 1144024264971190312) (lf 35737953558581) (lf 35737953558581)) (node (lf 9003002017000365523092) (lf 6789140484234552836104) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1135041811574325428) (lf 8707655926492527198244) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 79790579942186610048679940) (lf 3522833) (lf 9003074054247129382960) (lf 79790579942186610048679940)) (node (lf 89462576903014139050622984) (lf 109960827043856) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 106115691389105) (lf 109964048269376) (lf 106115691389105) (lf 106115691389105)) (node (lf 1135030266232471756) (lf 882782497342455820) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 113809185431687) (lf 3342661) (lf 113809185431687) (lf 113809185431687)) (node (lf 11142112670088564097038) (lf 9371900836136794882072) (lf 11142112670088564097038) (lf 11142112670088564097038)) (node (lf 8560262138234951729288) (lf 1044951121422778380) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257863) (lf 9002812830075578630164) (lf 15638257863) (lf 15638257863))) (node (node (lf 810731505810817156) (lf 3539325) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 64325524299797) (lf 1144001175226744862) (lf 64325524299797) (lf 64325524299797)) (node (lf 5436465225) (lf 1062972119417978928) (lf 5436465225) (lf 5436465225)) (node (lf 139654017663182) (lf 129754720993336) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 10551960965571011592206) (lf 13826023502) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 101717107974297) (lf 7527082324569524437036) (lf 101717107974297) (lf 101717107974297)) (node (lf 2023635) (lf 6789194527430081380360) (lf 2023635) (lf 2023635)) (node (lf 8523833451) (lf 1098968476816998436) (lf 8523833451) (lf 8523833451)))))) (node (node (node (node (node (lf 155655) (lf 17114816747) (lf 8707908128071660404772) (lf 155655)) (node (lf 87421577519247) (lf 1135023667417153620) (lf 87421577519247) (lf 87421577519247)) (node (lf 101717040857240) (lf 7379517379178834346028) (lf 101717040857240) (lf 101717040857240)) (node (lf 2023623) (lf 7010591485112017682440) (lf 2023623) (lf 2023623))) (node (node (lf 84122371432581) (lf 3408153) (lf 1071954575231516722) (lf 84122371432581)) (node (lf 11611234443) (lf 113259361976336) (lf 11611234443) (lf 11611234443)) (node (lf 565315) (lf 116561118134336) (lf 565315) (lf 565315)) (node (lf 1843423) (lf 1098955282677465100) (lf 1843423) (lf 1843423))) (node (node (lf 7600770206283894702214) (lf 3375437) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1450033) (lf 86864103194652) (lf 1450033) (lf 1450033)) (node (lf 13893214411) (lf 14966439950) (lf 13893214411) (lf 13893214411)) (node (lf 16577781927) (lf 1062930883168141332) (lf 16577781927) (lf 16577781927))) (node (node (lf 1237015) (lf 3473791) (lf 1237015) (lf 1237015)) (node (lf 99517816152213) (lf 94568603549726) (lf 99517816152213) (lf 99517816152213)) (node (lf 53331750395977) (lf 122607895019576) (lf 53331750395977) (lf 53331750395977)) (node (lf 7449976881) (lf 13959299132) (lf 7449976881) (lf 7449976881)))) (node (node (node (lf 7158066364012550996100) (lf 16980599021) (lf 855775192826740774) (lf 7158066364012550996100)) (node (lf 29140078370853) (lf 8264825971336519286800) (lf 29140078370853) (lf 29140078370853)) (node (lf 68723839311925) (lf 116559775957036) (lf 68723839311925) (lf 68723839311925)) (node (lf 14564270233) (lf 93467883945996) (lf 14564270233) (lf 14564270233))) (node (node (lf 9597722763) (lf 3522847) (lf 1062963868517138492) (lf 9597722763)) (node (lf 59926672416805) (lf 711652306692849688) (lf 59926672416805) (lf 59926672416805)) (node (lf 125908377247941) (lf 139651399532616) (lf 125908377247941) (lf 125908377247941)) (node (lf 106994141370981130044981282) (lf 114358739402766) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 79724190736521) (lf 3359063) (lf 79724190736521) (lf 79724190736521)) (node (lf 35737416572945) (lf 139646432772124) (lf 35737416572945) (lf 35737416572945)) (node (lf 114912724082885) (lf 14161412144) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040960235) (lf 129753378816036) (lf 16040960235) (lf 16040960235))) (node (node (lf 10671546503) (lf 878300893987373086) (lf 10671546503) (lf 10671546503)) (node (lf 31339772698647) (lf 9298077834343338311710) (lf 31339772698647) (lf 31339772698647)) (node (lf 123709085556937) (lf 1044957723055947856) (lf 123709085556937) (lf 123709085556937)) (node (lf 16846332147) (lf 130855843250256) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 13221601413) (lf 9408965512754617893054) (lf 855777391849996330) (lf 13221601413)) (node (lf 88859811120682653817520134) (lf 9297870661063897497616) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 69823350956063) (lf 113261777895476) (lf 69823350956063) (lf 69823350956063)) (node (lf 1827019) (lf 738667308729532428) (lf 1827019) (lf 1827019))) (node (node (lf 42334217805837) (lf 3227955) (lf 8707800059272789360708) (lf 42334217805837)) (node (lf 130304007577741) (lf 6715389545532692463640) (lf 130304007577741) (lf 130304007577741)) (node (lf 15503843527) (lf 123159530176596) (lf 15503843527) (lf 15503843527)) (node (lf 1876069) (lf 8781695092272004923406) (lf 1876069) (lf 1876069))) (node (node (lf 1204243) (lf 3309923) (lf 1204243) (lf 1204243)) (node (lf 100617462112403) (lf 954868679756480540) (lf 100617462112403) (lf 100617462112403)) (node (lf 8707854107422429315212) (lf 1004399484933111844) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68726792233005) (lf 104465013653546) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 119309428007049) (lf 918841537910636588) (lf 119309428007049) (lf 119309428007049)) (node (lf 135802102669479) (lf 900819985864507432) (lf 135802102669479) (lf 135802102669479)) (node (lf 64327135043605) (lf 97865662087176) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664576181) (lf 765702100633337892) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 11208417415) (lf 3547567) (lf 1062946276330930224) (lf 11208417415)) (node (lf 57727112241161) (lf 98965710602256) (lf 57727112241161) (lf 57727112241161)) (node (lf 1581121) (lf 9298086854736732602422) (lf 1581121) (lf 1581121)) (node (lf 8389369941) (lf 792710504258076684) (lf 8389369941) (lf 8389369941))) (node (node (lf 1171471) (lf 3408193) (lf 1171471) (lf 1171471)) (node (lf 7449485327) (lf 109961363914776) (lf 7449485327) (lf 7449485327)) (node (lf 128107132035271) (lf 1004417075240370184) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906676901) (lf 9002749779680795328532) (lf 15906676901) (lf 15906676901))) (node (node (lf 46732801155093) (lf 3309941) (lf 46732801155093) (lf 46732801155093)) (node (lf 29140480991253) (lf 15033171996) (lf 29140480991253) (lf 29140480991253)) (node (lf 8781650092566125297862) (lf 1004399485335765034) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8523735147) (lf 101167015591986) (lf 8523735147) (lf 8523735147))) (node (node (lf 15944730714125) (lf 13087801408) (lf 15944730714125) (lf 15944730714125)) (node (lf 31339772715033) (lf 954876376337989672) (lf 31339772715033) (lf 31339772715033)) (node (lf 778263) (lf 6494001586253917896712) (lf 778263) (lf 778263)) (node (lf 17114783987) (lf 9002812838871671652388) (lf 17114783987) (lf 17114783987))))) (node (node (node (node (lf 1204357) (lf 2072701) (lf 8560054953404329705510) (lf 1204357)) (node (lf 999903581552459918) (lf 16912769148) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12819194011) (lf 9297978762848117375020) (lf 12819194011) (lf 12819194011)) (node (lf 1777753) (lf 7674701293364533772296) (lf 1777753) (lf 1777753))) (node (node (lf 684626317392527492) (lf 3522841) (lf 1062950674377441336) (lf 684626317392527492)) (node (lf 26941055131685) (lf 9371954874934276915216) (lf 26941055131685) (lf 26941055131685)) (node (lf 1663171) (lf 139650862661696) (lf 1663171) (lf 1663171)) (node (lf 1843297) (lf 8707908114877520871436) (lf 1843297) (lf 1843297))) (node (node (lf 927828394254614662) (lf 3359055) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 401453) (lf 900806791724777500) (lf 401453) (lf 401453)) (node (lf 8634004080183119200394) (lf 1004399483456716814) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7047258185) (lf 8707800032884510294036) (lf 7047258185) (lf 7047258185))) (node (node (lf 3691192343) (lf 10939924496) (lf 3691192343) (lf 3691192343)) (node (lf 134702591025317) (lf 7822230222052832739358) (lf 134702591025317) (lf 134702591025317)) (node (lf 53331750395921) (lf 1044957721445335096) (lf 53331750395921) (lf 53331750395921)) (node (lf 7315726417) (lf 16375513148) (lf 7315726417) (lf 7315726417)))) (node (node (node (lf 2483101701) (lf 16980484317) (lf 8781505954281794551846) (lf 2483101701)) (node (lf 88255274414894044026257412) (lf 711647907975233552) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 68723570810925) (lf 9372080991117006307372) (lf 68723570810925) (lf 68723570810925)) (node (lf 761883) (lf 9395732492) (lf 761883) (lf 761883))) (node (node (lf 10403045515) (lf 3260709) (lf 1071984262045827132) (lf 10403045515)) (node (lf 33538124849165) (lf 86871619387416) (lf 33538124849165) (lf 33538124849165)) (node (lf 8412670172896167502018) (lf 123158993305676) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876163) (lf 134149948997646) (lf 1876163) (lf 1876163))) (node (node (lf 114908697059465) (lf 3359067) (lf 114908697059465) (lf 114908697059465)) (node (lf 106114751766673) (lf 11543085084) (lf 106114751766673) (lf 106114751766673)) (node (lf 130305886871693) (lf 1728572) (lf 130305886871693) (lf 130305886871693)) (node (lf 16846282987) (lf 96768163708966) (lf 16846282987) (lf 16846282987))) (node (node (lf 1253401) (lf 13087522846) (lf 1253401) (lf 1253401)) (node (lf 93696104730989123407855654) (lf 9371900839435329765406) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1008921229322191048) (lf 6051162634893771505672) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 9224480056519836713138) (lf 130857722298476) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 7231862348606289805445) (lf 16980385985) (lf 8707718980185845383210) (lf 7231862348606289805445)) (node (lf 126455045701766) (lf 918813493921382416) (lf 126455045701766) (lf 126455045701766)) (node (lf 8523341855) (lf 123157382692916) (lf 8523341855) (lf 8523341855)) (node (lf 2056403) (lf 6494001588452941152268) (lf 2056403) (lf 2056403))) (node (node (lf 112709673787531) (lf 3424567) (lf 9003074071839315427408) (lf 112709673787531)) (node (lf 1062946280693907596) (lf 8264952076524132401176) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1646665) (lf 138553498501216) (lf 1646665) (lf 1646665)) (node (lf 7047258149) (lf 96766955749396) (lf 7047258149) (lf 7047258149))) (node (node (lf 82814444134824463330082835) (lf 3244397) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12282388627) (lf 13422362652) (lf 12282388627) (lf 12282388627)) (node (lf 100949364644900102929465414) (lf 1044951123033391140) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 130307900154029) (lf 129753781469226) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7969822186296669536392) (lf 13087637548) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 7010591510958326464662) (lf 12214255656) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134704738771093) (lf 114358336749576) (lf 134704738771093) (lf 134704738771093)) (node (lf 139104664330421) (lf 6567833613938326896676) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 13745036271623) (lf 3391755) (lf 8781505959779352690736) (lf 13745036271623)) (node (lf 31338833158153) (lf 100065222246416) (lf 31338833158153) (lf 31338833158153)) (node (lf 35738222010417) (lf 9371900852629469298742) (lf 35738222010417) (lf 35738222010417)) (node (lf 8389369885) (lf 8560081960708442816524) (lf 8389369885) (lf 8389369885))) (node (node (lf 43432789811215) (lf 3522881) (lf 43432789811215) (lf 43432789811215)) (node (lf 4228210703) (lf 9298077831044803428376) (lf 4228210703) (lf 4228210703)) (node (lf 128106595131529) (lf 14161117196) (lf 128106595131529) (lf 128106595131529)) (node (lf 1892455) (lf 765693304540315668) (lf 1892455) (lf 1892455))) (node (node (lf 99516071190675) (lf 3219847) (lf 99516071190675) (lf 99516071190675)) (node (lf 33538930286613) (lf 819741997224230942) (lf 33538930286613) (lf 33538930286613)) (node (lf 8781650092016033906830) (lf 1044957720505810986) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 909391) (lf 129754318340146) (lf 909391) (lf 909391))) (node (node (lf 10478020865789331144716) (lf 13423370312) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 35737953443865) (lf 14227767336) (lf 35737953443865) (lf 35737953443865)) (node (lf 103367511432038938879508502) (lf 7010510420318724866056) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16577781943) (lf 8707691955289546227748) (lf 16577781943) (lf 16577781943))))) (node (node (node (node (lf 1204359) (lf 68727329235005) (lf 7674638259462424887334) (lf 1204359)) (node (lf 319523) (lf 17047249022) (lf 319523) (lf 319523)) (node (lf 104465551409306) (lf 7600977387255553949740) (lf 104465551409306) (lf 104465551409306)) (node (lf 6510288969) (lf 8707908112678497615880) (lf 6510288969) (lf 6510288969))) (node (node (lf 900803498022609030) (lf 3473693) (lf 882809985133166652) (lf 900803498022609030)) (node (lf 33538124898341) (lf 774702701744455704) (lf 33538124898341) (lf 33538124898341)) (node (lf 97926681079912863791333380) (lf 112163608428616) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401457348688) (lf 90169483231246) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 44531361898509) (lf 3490127) (lf 44531361898509) (lf 44531361898509)) (node (lf 4362477585) (lf 98959536488476) (lf 4362477585) (lf 4362477585)) (node (lf 44535388872717) (lf 1071979316391034894) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638249700) (lf 96768029491236) (lf 15638249700) (lf 15638249700))) (node (node (lf 3691241495) (lf 10939990040) (lf 3691241495) (lf 3691241495)) (node (lf 1098979476296319140) (lf 9371756724247253647390) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 5436416017) (lf 122608700391484) (lf 5436416017) (lf 5436416017)) (node (lf 1657385143260479536) (lf 129755123646526) (lf 1657385143260479536) (lf 1657385143260479536)))) (node (node (node (lf 4630683653) (lf 14093884496544902398014) (lf 8781713119864653971494) (lf 4630683653)) (node (lf 810742502000967812) (lf 864770297587531792) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 11658900736126696718380) (lf 7600959377255090946100) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 614427) (lf 127552744914956) (lf 614427) (lf 614427))) (node (node (lf 13624500363) (lf 3424553) (lf 7674728344649111994430) (lf 13624500363)) (node (lf 97318390292645) (lf 900803493189976088) (lf 97318390292645) (lf 97318390292645)) (node (lf 8412670172895966150788) (lf 9372081008709192351820) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892547) (lf 6789149494732342476814) (lf 1892547) (lf 1892547))) (node (node (lf 114910844559501) (lf 3375457) (lf 114910844559501) (lf 114910844559501)) (node (lf 12886352016) (lf 900818886352863260) (lf 12886352016) (lf 12886352016)) (node (lf 130306155323533) (lf 12751462462) (lf 130306155323533) (lf 130306155323533)) (node (lf 15772246187) (lf 114360350015526) (lf 15772246187) (lf 15772246187))) (node (node (lf 10330573028832560988180) (lf 123156241842216) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 93696104730988573316399126) (lf 139648580960286) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1008921229187940496) (lf 8559919828922833928200) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 64329148440629) (lf 6789149506826970382372) (lf 64329148440629) (lf 64329148440629)))) (node (node (node (lf 2617368583) (lf 17047486656) (lf 828759092486406192) (lf 2617368583)) (node (lf 31338833174565) (lf 1134986279256391696) (lf 31338833174565) (lf 31338833174565)) (node (lf 106115691372703) (lf 9372080995515052818484) (lf 106115691372703) (lf 106115691372703)) (node (lf 2056347) (lf 6789167508031340363788) (lf 2056347) (lf 2056347))) (node (node (lf 112711552868493) (lf 3211577) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228259883) (lf 7379517368183718068248) (lf 4228259883) (lf 4228259883)) (node (lf 44535120437257) (lf 1004380791356112904) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852564517) (lf 104463537258516) (lf 7852564517) (lf 7852564517))) (node (node (lf 12013723795) (lf 3408241) (lf 12013723795) (lf 12013723795)) (node (lf 1482805) (lf 1135019264605519900) (lf 1482805) (lf 1482805)) (node (lf 100949364644899552838074382) (lf 1099000915631702052) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104127393965) (lf 101166881374256) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 2080612379) (lf 12080144436) (lf 2080612379) (lf 2080612379)) (node (lf 9076653869361651826838) (lf 1008916274136809512) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8117540287063797563540) (lf 6125057697579801018376) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1135041812513849524) (lf 7231916400593078714404) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 40133852274697) (lf 3408145) (lf 8781587024572645507120) (lf 40133852274697)) (node (lf 57728186064937) (lf 105562780467216) (lf 57728186064937) (lf 57728186064937)) (node (lf 1441187619047702576) (lf 139650191573046) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 14832804045) (lf 8560117989505461846028) (lf 14832804045) (lf 14832804045))) (node (node (lf 87420906365067) (lf 3227973) (lf 87420906365067) (lf 87420906365067)) (node (lf 7449600039) (lf 8265096191712208519192) (lf 7449600039) (lf 7449600039)) (node (lf 8560262142083443769540) (lf 122604942229516) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 6912794663) (lf 8707655917696434176020) (lf 6912794663) (lf 6912794663))) (node (node (lf 117108257235077) (lf 3441021) (lf 117108257235077) (lf 117108257235077)) (node (lf 64325255864341) (lf 1008893184392364062) (lf 64325255864341) (lf 64325255864341)) (node (lf 5436465229) (lf 122607358148656) (lf 5436465229) (lf 5436465229)) (node (lf 1144045712696983758) (lf 107764488110136) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 85837127663780156267462668) (lf 13690830915) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 11511025036863824265240) (lf 16912449576) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 2023641) (lf 9002758780282980319240) (lf 2023641) (lf 2023641)) (node (lf 8389615731) (lf 1044925280483246116) (lf 8389615731) (lf 8389615731))))) (node (node (node (node (lf 1335435) (lf 14020088513050675216444) (lf 828753594928267302) (lf 1335435)) (node (lf 1368227) (lf 6715299469142098378768) (lf 1368227) (lf 1368227)) (node (lf 137450900242586) (lf 8265069181109560524844) (lf 137450900242586) (lf 137450900242586)) (node (lf 14564368585) (lf 6493920523659648335884) (lf 14564368585) (lf 14564368585))) (node (node (lf 5033271307) (lf 3408159) (lf 1098982770468175932) (lf 5033271307)) (node (lf 59927477723179) (lf 954846689523630104) (lf 59927477723179) (lf 59927477723179)) (node (lf 112713432342661) (lf 116561655005256) (lf 112713432342661) (lf 112713432342661)) (node (lf 876645) (lf 101164599672846) (lf 876645) (lf 876645))) (node (node (lf 10035244958226898321416) (lf 3424597) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 3288703017) (lf 113254932480028) (lf 3288703017) (lf 3288703017)) (node (lf 100344237589254090412032012) (lf 14161313828) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449976939) (lf 104464611000356) (lf 7449976939) (lf 7449976939))) (node (node (lf 10268893319) (lf 1335324) (lf 10268893319) (lf 10268893319)) (node (lf 1499191) (lf 105563719991326) (lf 1499191) (lf 1499191)) (node (lf 114912858316945) (lf 130856849883196) (lf 114912858316945) (lf 114912858316945)) (node (lf 1990771) (lf 130855037943876) (lf 1990771) (lf 1990771)))) (node (node (node (lf 11074084997) (lf 17114816759) (lf 8707655929791062081578) (lf 11074084997)) (node (lf 8412526040113556504708) (lf 711647908646338576) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 35738356211743) (lf 112162266251316) (lf 35738356211743) (lf 35738356211743)) (node (lf 1810643) (lf 6125057699778824273932) (lf 1810643) (lf 1810643))) (node (node (lf 15944059559941) (lf 3359023) (lf 8781587032269226901566) (lf 15944059559941)) (node (lf 130303739125925) (lf 10200875032) (lf 130303739125925) (lf 130303739125925)) (node (lf 98531217785703672605851654) (lf 9371954909019137376334) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925283) (lf 1071934784022216718) (lf 1925283) (lf 1925283))) (node (node (lf 7674638247921714299016) (lf 3490145) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 11289920813158069854242) (lf 1144013269854748700) (lf 11289920813158069854242) (lf 11289920813158069854242)) (node (lf 8707854109071898132676) (lf 15839518828) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315742797) (lf 96768432144426) (lf 7315742797) (lf 7315742797))) (node (node (lf 101715094462613) (lf 1597480) (lf 101715094462613) (lf 101715094462613)) (node (lf 135802102669491) (lf 1008905279020367912) (lf 135802102669491) (lf 135802102669491)) (node (lf 1728707) (lf 90169080578056) (lf 1728707) (lf 1728707)) (node (lf 64328208916533) (lf 8560036937906308562980) (lf 64328208916533) (lf 64328208916533)))) (node (node (node (lf 13355786375) (lf 3293443) (lf 855780690384879664) (lf 13355786375)) (node (lf 26940786663433) (lf 9297933711458680799248) (lf 26940786663433) (lf 26940786663433)) (node (lf 17114325175) (lf 9298077847537477845046) (lf 17114325175) (lf 17114325175)) (node (lf 6510321741) (lf 8560054939110678544396) (lf 6510321741) (lf 6510321741))) (node (node (lf 7527046280383705464964) (lf 3244349) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288653839) (lf 100065759117336) (lf 3288653839) (lf 3288653839)) (node (lf 99135754527527676485877768) (lf 1004396184519131144) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638241477) (lf 6493992585651732906004) (lf 15638241477) (lf 15638241477))) (node (node (lf 46731190509587) (lf 3506545) (lf 46731190509587) (lf 46731190509587)) (node (lf 64325255864371) (lf 1144027563506122780) (lf 64325255864371) (lf 64325255864371)) (node (lf 131405532717255) (lf 122606687060006) (lf 131405532717255) (lf 131405532717255)) (node (lf 1135037413930401964) (lf 127555160834096) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 10671579275) (lf 12214362166) (lf 10671579275) (lf 10671579275)) (node (lf 31339772813353) (lf 1008918473160097832) (lf 31339772813353) (lf 31339772813353)) (node (lf 729159) (lf 738665109706276872) (lf 729159) (lf 729159)) (node (lf 2023543) (lf 9002803831672416895012) (lf 2023543) (lf 2023543)))) (node (node (node (lf 79791760605864921497911300) (lf 3391763) (lf 828760191998033970) (lf 79791760605864921497911300)) (node (lf 89464347826477860678582308) (lf 7600977371862391160848) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 12953575609) (lf 112163071557696) (lf 12953575609) (lf 12953575609)) (node (lf 794719) (lf 936825693676208140) (lf 794719) (lf 794719))) (node (node (lf 113810124972175) (lf 3162439) (lf 113810124972175) (lf 113810124972175)) (node (lf 11142328850567661961254) (lf 123155503644696) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 8560262142083443769480) (lf 1044957718492545036) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638257831) (lf 828743699323617300) (lf 15638257831) (lf 15638257831))) (node (node (lf 954846693886673028) (lf 3359103) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 64324987297813) (lf 6641602572536254922782) (lf 64324987297813) (lf 64324987297813)) (node (lf 44535523123217) (lf 1071979318672736304) (lf 44535523123217) (lf 44535523123217)) (node (lf 139654017630414) (lf 130854232637496) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 10551960982613777399830) (lf 14227767331) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 106115288719513) (lf 7600869300864496861228) (lf 106115288719513) (lf 106115288719513)) (node (lf 1728663) (lf 792708305234821128) (lf 1728663) (lf 1728663)) (node (lf 17114833147) (lf 8560145024297365651492) (lf 17114833147) (lf 17114833147)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 2089211) (lf 8781695104366632828964) (lf 77978150488493595035746308)) (node (lf 105014032031887) (lf 1144030866671910996) (lf 105014032031887) (lf 105014032031887)) (node (lf 105565532897432) (lf 7527091331768779194412) (lf 105565532897432) (lf 105565532897432)) (node (lf 1630359) (lf 8560117987306438590472) (lf 1630359) (lf 1630359))) (node (node (lf 110510650499205) (lf 3424537) (lf 1098976173398392882) (lf 110510650499205)) (node (lf 15772000427) (lf 9298086833846011674640) (lf 15772000427) (lf 15772000427)) (node (lf 581699) (lf 9298113881832055013440) (lf 581699) (lf 581699)) (node (lf 1827023) (lf 8707718963693170966540) (lf 1827023) (lf 1827023))) (node (node (lf 927820697673220230) (lf 3391821) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 3288703017) (lf 774706000279355420) (lf 3288703017) (lf 3288703017)) (node (lf 15772262603) (lf 1004392886386851854) (lf 15772262603) (lf 15772262603)) (node (lf 15503777959) (lf 1098959680723976212) (lf 15503777959) (lf 15503777959))) (node (node (lf 1677910035) (lf 3506559) (lf 1677910035) (lf 1677910035)) (node (lf 134702322573477) (lf 9297933719155262193694) (lf 134702322573477) (lf 134702322573477)) (node (lf 5436448841) (lf 950363987328352312) (lf 5436448841) (lf 5436448841)) (node (lf 7449944145) (lf 15570108476) (lf 7449944145) (lf 7449944145)))) (node (node (node (lf 1089541) (lf 139105067245805) (lf 1044926379994873894) (lf 1089541)) (node (lf 88253503491431971867082756) (lf 83572547584016) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 35738221912093) (lf 123156845821996) (lf 35738221912093) (lf 35738221912093)) (node (lf 1008925627771322520) (lf 96766418878476) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 10403029131) (lf 3178789) (lf 1071971067906097212) (lf 10403029131)) (node (lf 33538393350157) (lf 6641539518842936737816) (lf 33538393350157) (lf 33538393350157)) (node (lf 117111747289221) (lf 8265069198701746569292) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892581) (lf 127552879132686) (lf 1892581) (lf 1892581))) (node (node (lf 97316511015053) (lf 3424599) (lf 97316511015053) (lf 97316511015053)) (node (lf 4362477609) (lf 810742494416699420) (lf 4362477609) (lf 4362477609)) (node (lf 130306155323595) (lf 14966718512) (lf 130306155323595) (lf 130306155323595)) (node (lf 16846266603) (lf 130852890460196) (lf 16846266603) (lf 16846266603))) (node (node (lf 12282224791) (lf 10603487262) (lf 12282224791) (lf 12282224791)) (node (lf 65424767508519) (lf 113260301500446) (lf 65424767508519) (lf 65424767508519)) (node (lf 114912724066449) (lf 1062977070374420584) (lf 114912724066449) (lf 114912724066449)) (node (lf 16443662515) (lf 129757942218856) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 11074183301) (lf 17114833121) (lf 1044928579018129450) (lf 11074183301)) (node (lf 127005875298439) (lf 810727101253877776) (lf 127005875298439) (lf 127005875298439)) (node (lf 4228309023) (lf 9371873829932193398836) (lf 4228309023) (lf 4228309023)) (node (lf 2056415) (lf 7674584201973245181964) (lf 2056415) (lf 2056415))) (node (node (lf 81000834017446539126980612) (lf 3309875) (lf 8707908152260916215888) (lf 81000834017446539126980612)) (node (lf 130303739076749) (lf 94568200896536) (lf 130303739076749) (lf 130303739076749)) (node (lf 13893165191) (lf 138552693194836) (lf 13893165191) (lf 13893165191)) (node (lf 7315726437) (lf 90169885884436) (lf 7315726437) (lf 7315726437))) (node (node (lf 3422724115) (lf 3211625) (lf 3422724115) (lf 3422724115)) (node (lf 133602945179827) (lf 12885426204) (lf 133602945179827) (lf 133602945179827)) (node (lf 8707854109071898083468) (lf 1004403882979688484) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 110016824868412175078228012) (lf 107763548586026) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 828746454143238280) (lf 11543085091) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 105015642841255) (lf 918834384642424872) (lf 105015642841255) (lf 105015642841255)) (node (lf 102762974726248130400632900) (lf 101164197019656) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 134706483601589) (lf 7010528450110397169700) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 13356032135) (lf 3178761) (lf 1071953475719888944) (lf 13356032135)) (node (lf 31339370061861) (lf 9297969740255699828752) (lf 31339370061861) (lf 31339370061861)) (node (lf 35738356260921) (lf 9371873831031705026614) (lf 35738356260921) (lf 35738356260921)) (node (lf 6241820701) (lf 7010555458514021908492) (lf 6241820701) (lf 6241820701))) (node (node (lf 1140973579) (lf 3440961) (lf 1140973579) (lf 1140973579)) (node (lf 4228210727) (lf 7600977376260437671960) (lf 4228210727) (lf 4228210727)) (node (lf 128107132035269) (lf 1044957718224109576) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443547845) (lf 6494001592850987663380) (lf 16443547845) (lf 16443547845))) (node (node (lf 46731190509573) (lf 3252619) (lf 46731190509573) (lf 46731190509573)) (node (lf 64324987412517) (lf 16912449564) (lf 64324987412517) (lf 64324987412517)) (node (lf 8191291231262545068174) (lf 1004403883382341674) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 909415) (lf 11945869362) (lf 909415) (lf 909415))) (node (node (lf 33537051025429) (lf 1135014321366990912) (lf 33537051025429) (lf 33537051025429)) (node (lf 35737953542185) (lf 1008919572671741992) (lf 35737953542185) (lf 35737953542185)) (node (lf 974919) (lf 6567788562548890320904) (lf 974919) (lf 974919)) (node (lf 16577880247) (lf 828752495416639524) (lf 16577880247) (lf 16577880247))))) (node (node (node (node (lf 1335429) (lf 68727732084797) (lf 6789194543922755797030) (lf 1335429)) (node (lf 999903581552427150) (lf 16912449603) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 16845889707) (lf 9371765739143089799212) (lf 16845889707) (lf 16845889707)) (node (lf 6510288981) (lf 8560145008904202862600) (lf 6510288981) (lf 6510288981))) (node (node (lf 7379382255801213173892) (lf 3375389) (lf 1071957873766400056) (lf 7379382255801213173892)) (node (lf 33538393350187) (lf 138548129792016) (lf 33538393350187) (lf 33538393350187)) (node (lf 1613893) (lf 9372081002112122585152) (lf 1613893) (lf 1613893)) (node (lf 12986944728738600517712) (lf 8781713105571002810380) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1187857) (lf 3408207) (lf 1187857) (lf 1187857)) (node (lf 4362477609) (lf 918821190502694940) (lf 4362477609) (lf 4362477609)) (node (lf 1679437) (lf 1004403881503293454) (lf 1679437) (lf 1679437)) (node (lf 7047028777) (lf 9003074038853966594068) (lf 7047028777) (lf 7047028777))) (node (node (lf 2080563219) (lf 13087408144) (lf 2080563219) (lf 2080563219)) (node (lf 134702591025301) (lf 8264952079822667284510) (lf 134702591025301) (lf 134702591025301)) (node (lf 5436448785) (lf 1062972119954849848) (lf 5436448785) (lf 5436448785)) (node (lf 7315726385) (lf 107764890763326) (lf 7315726385) (lf 7315726385)))) (node (node (node (lf 4630585349) (lf 1139548161054703836) (lf 9002866883166711824422) (lf 4630585349)) (node (lf 99517413499013) (lf 79167521783824) (lf 99517413499013) (lf 99517413499013)) (node (lf 68723570810909) (lf 8264961099116549947444) (lf 68723570810909) (lf 68723570810909)) (node (lf 680011) (lf 104463000387596) (lf 680011) (lf 680011))) (node (node (lf 11476787339) (lf 3309861) (lf 1099005860212703292) (lf 11476787339)) (node (lf 59927477723173) (lf 9297870665461944008728) (lf 59927477723173) (lf 59927477723173)) (node (lf 7822338331541218279556) (lf 9371954907919625748556) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876131) (lf 6493992582353198022670) (lf 1876131) (lf 1876131))) (node (node (lf 114910844559503) (lf 3391835) (lf 114910844559503) (lf 114910844559503)) (node (lf 12886352044) (lf 1144008871808172060) (lf 12886352044) (lf 12886352044)) (node (lf 130306155323589) (lf 1826876) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040943819) (lf 101166210285606) (lf 16040943819) (lf 16040943819))) (node (node (lf 31337759285257) (lf 105564055535656) (lf 31337759285257) (lf 31337759285257)) (node (lf 93696104730989123407855638) (lf 123155906297886) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 941365585509941392) (lf 6124949611188743929864) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2007157) (lf 134156257230956) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1006706695) (lf 17047716064) (lf 8781695107665167712298) (lf 1006706695)) (node (lf 1035927981061849222) (lf 927820693310341136) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12953575607) (lf 9298167918430513791028) (lf 12953575607) (lf 12953575607)) (node (lf 1728667) (lf 6789149493632830849036) (lf 1728667) (lf 1728667))) (node (node (lf 112711552835723) (lf 3506487) (lf 8781713156148537688168) (lf 112711552835723)) (node (lf 1062944631225090188) (lf 98966247473176) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 40136939708425) (lf 139653010145376) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693637) (lf 97866467393556) (lf 7315693637) (lf 7315693637))) (node (node (lf 10134659219) (lf 3342701) (lf 10134659219) (lf 10134659219)) (node (lf 16308953267) (lf 1144024264971190300) (lf 16308953267) (lf 16308953267)) (node (lf 100948774286038799349235726) (lf 1044957720103157796) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104127590605) (lf 130853293113386) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 972878684850667656) (lf 1135014320024813612) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 9076653869361651925158) (lf 1135007169977434152) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134705007206549) (lf 127552476479496) (lf 134705007206549) (lf 134705007206549)) (node (lf 134705544077493) (lf 6789194542823244169252) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 22541666164743) (lf 3244301) (lf 8707746005082144538672) (lf 22541666164743)) (node (lf 57728185999397) (lf 9297978747454954586128) (lf 57728185999397) (lf 57728185999397)) (node (lf 11806208975238779568176) (lf 123157516910646) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15101305045) (lf 8707655913298387664908) (lf 15101305045) (lf 15101305045))) (node (node (lf 5301739535) (lf 3547567) (lf 5301739535) (lf 5301739535)) (node (lf 7449600043) (lf 9371864807339775852568) (lf 7449600043) (lf 7449600043)) (node (lf 128107668971721) (lf 14966423564) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449944167) (lf 792714902304587796) (lf 7449944167) (lf 7449944167))) (node (node (lf 117108257235091) (lf 3375485) (lf 117108257235091) (lf 117108257235091)) (node (lf 64325524332597) (lf 900806791724859422) (lf 64325524332597) (lf 64325524332597)) (node (lf 1712209) (lf 1071979318270083114) (lf 1712209) (lf 1712209)) (node (lf 8523735119) (lf 134152364916786) (lf 8523735119) (lf 8523735119))) (node (node (lf 10478164980977407000588) (lf 1135017070347386952) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 94298575369917379513745432) (lf 15033172008) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1777875) (lf 7674593206973476683784) (lf 1777875) (lf 1777875)) (node (lf 1144050111280365750) (lf 8781478931584518651940) (lf 1144050111280365750) (lf 1144050111280365750))))) (node (node (node (node (lf 1335431) (lf 68726792364093) (lf 8560081975002093977638) (lf 1335431)) (node (lf 352291) (lf 5829855753602429288464) (lf 352291) (lf 352291)) (node (lf 137451705614506) (lf 112161729380396) (lf 137451705614506) (lf 137451705614506)) (node (lf 6510288921) (lf 78074720927756) (lf 6510288921) (lf 6510288921))) (node (node (lf 900803498022609028) (lf 3490077) (lf 1044939574134423612) (lf 900803498022609028)) (node (lf 24741897609229) (lf 810731499300290584) (lf 24741897609229) (lf 24741897609229)) (node (lf 97926681115941660810297348) (lf 9298077857433082495048) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1585320401457315920) (lf 91268994875406) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 26939175854089) (lf 3539279) (lf 26939175854089) (lf 26939175854089)) (node (lf 532529) (lf 100059182333980) (lf 532529) (lf 532529)) (node (lf 59928820162573) (lf 1004392886789505044) (lf 59928820162573) (lf 59928820162573)) (node (lf 128108541542600) (lf 97867541135396) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 3691175943) (lf 13087473688) (lf 3691175943) (lf 3691175943)) (node (lf 1098979476296319124) (lf 7822239229252087496734) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 6510223377) (lf 127558314950716) (lf 6510223377) (lf 6510223377)) (node (lf 1657385143260282928) (lf 130854635290686) (lf 1657385143260282928) (lf 1657385143260282928)))) (node (node (node (lf 4630814725) (lf 14093884496544365527102) (lf 792726996932493354) (lf 4630814725)) (node (lf 1026919682631049378) (lf 927820693310242832) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 95509714830349899516968988) (lf 8265042163909842763828) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1007643) (lf 129751768203276) (lf 1007643) (lf 1007643))) (node (node (lf 7453250302387237781643) (lf 3522857) (lf 8707746012778725933118) (lf 7453250302387237781643)) (node (lf 97318390292621) (lf 918817891967893528) (lf 97318390292621) (lf 97318390292621)) (node (lf 1630279) (lf 116562057658446) (lf 1630279) (lf 1630279)) (node (lf 1892515) (lf 8707610878401625505806) (lf 1892515) (lf 1892515))) (node (node (lf 114910844559497) (lf 3408225) (lf 114910844559497) (lf 114910844559497)) (node (lf 105564995944592) (lf 954862082686615580) (lf 105564995944592) (lf 105564995944592)) (node (lf 130306960629957) (lf 14966833214) (lf 130306960629957) (lf 130306960629957)) (node (lf 9224444023324234301610) (lf 127554489745446) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10330573028832560988168) (lf 327715) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 105015777091763) (lf 9372080983420424912926) (lf 105015777091763) (lf 105015777091763)) (node (lf 696403) (lf 78074452492296) (lf 696403) (lf 696403)) (node (lf 68727329300565) (lf 747687702123823140) (lf 68727329300565) (lf 68727329300565)))) (node (node (node (lf 9597689991) (lf 16913268928) (lf 7010591507102250238000) (lf 9597689991)) (node (lf 22542605918217) (lf 1143993478645350416) (lf 22542605918217) (lf 22542605918217)) (node (lf 140200686117047) (lf 105565330604086) (lf 140200686117047) (lf 140200686117047)) (node (lf 9224371956932425629850) (lf 765688906493804556) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 112711552835717) (lf 3227961) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288686607) (lf 7527091320773662916632) (lf 3288686607) (lf 3288686607)) (node (lf 57729259970569) (lf 14966390792) (lf 57729259970569) (lf 57729259970569)) (node (lf 6778560549) (lf 114359142055956) (lf 6778560549) (lf 6778560549))) (node (node (lf 12013756563) (lf 3441009) (lf 12013756563) (lf 12013756563)) (node (lf 33538930286643) (lf 1144026463994478620) (lf 33538930286643) (lf 33538930286643)) (node (lf 114912858300559) (lf 1004396186532397094) (lf 114912858300559) (lf 114912858300559)) (node (lf 1135037413930598604) (lf 11811651632) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1946378259) (lf 13087703092) (lf 1946378259) (lf 1946378259)) (node (lf 9076653868811560468630) (lf 13422362664) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9003002018649834406036) (lf 6272631650169745866760) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1103514964915290292) (lf 7674638258362913259556) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 40134926016521) (lf 3440913) (lf 8707908134668730171440) (lf 40134926016521)) (node (lf 57727649128457) (lf 7527172381168909221904) (lf 57727649128457) (lf 57727649128457)) (node (lf 1441187619047669808) (lf 9372080996614564446262) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16980353237) (lf 8707691942095406694412) (lf 16980353237) (lf 16980353237))) (node (node (lf 113809185431691) (lf 3260741) (lf 113809185431691) (lf 113809185431691)) (node (lf 7449403407) (lf 116558433779736) (lf 7449403407) (lf 7449403407)) (node (lf 7969930299079227113608) (lf 950363984375562252) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040927463) (lf 9002803822876323872788) (lf 16040927463) (lf 16040927463))) (node (node (lf 117110136316053) (lf 3473789) (lf 117110136316053) (lf 117110136316053)) (node (lf 33538661720085) (lf 10603528222) (lf 33538661720085) (lf 33538661720085)) (node (lf 44535523155985) (lf 1004407182319927344) (lf 44535523155985) (lf 44535523155985)) (node (lf 139654017663206) (lf 114361557975096) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 10478164998020038557708) (lf 13691805772) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 11511056563710483300376) (lf 17046683688) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1777815) (lf 6789167505832317108232) (lf 1777815) (lf 1777815)) (node (lf 8389615723) (lf 1062939679261163556) (lf 8389615723) (lf 8389615723))))) (node (node (node (node (lf 1597579) (lf 14020088513050138345532) (lf 7010591501604692099110) (lf 1597579)) (node (lf 1400995) (lf 7379382255796850196496) (lf 1400995) (lf 1400995)) (node (lf 1126004372394033306) (lf 113261241024556) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 14564368537) (lf 666609714691473420) (lf 14564368537) (lf 14564368537))) (node (node (lf 2885804043) (lf 3440927) (lf 1062957271447273532) (lf 2885804043)) (node (lf 59926403964941) (lf 10200776728) (lf 59926403964941) (lf 59926403964941)) (node (lf 125908377215173) (lf 123158724870216) (lf 125908377215173) (lf 125908377215173)) (node (lf 942181) (lf 9529950222) (lf 942181) (lf 942181))) (node (node (lf 10035389090457605750796) (lf 3473749) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 35737416605713) (lf 123151745089564) (lf 35737416605713) (lf 35737416605713)) (node (lf 100344827885064449117683724) (lf 14966620196) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7315742795) (lf 107763145932836) (lf 7315742795) (lf 7315742795))) (node (node (lf 12282175639) (lf 1597468) (lf 12282175639) (lf 12282175639)) (node (lf 34638441930803) (lf 109961766567966) (lf 34638441930803) (lf 34638441930803)) (node (lf 123709085573321) (lf 134154579509308) (lf 123709085573321) (lf 123709085573321)) (node (lf 8255348851) (lf 134153572876356) (lf 8255348851) (lf 8255348851)))) (node (node (node (lf 13221568645) (lf 17114816751) (lf 9002803834970951778346) (lf 13221568645)) (node (lf 1368103) (lf 6641539514444890226704) (lf 1368103) (lf 1368103)) (node (lf 69823350956087) (lf 9298077846437966217268) (lf 69823350956087) (lf 69823350956087)) (node (lf 1810635) (lf 6272631652368769122316) (lf 1810635) (lf 1810635))) (node (node (lf 24740957921293) (lf 3457327) (lf 8707908142365311565886) (lf 24740957921293)) (node (lf 130303739125901) (lf 1134990677302902808) (lf 130303739125901) (lf 130303739125901)) (node (lf 13893181639) (lf 138552290541646) (lf 13893181639) (lf 13893181639)) (node (lf 1990851) (lf 7674701296663068655630) (lf 1990851) (lf 1990851))) (node (node (lf 936845489248256140) (lf 3514795) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 92487031301390908245950482) (lf 927841584031383580) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8117504253868195217548) (lf 15973736558) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8389501005) (lf 97867943788586) (lf 8389501005) (lf 8389501005))) (node (node (lf 101715094462601) (lf 138546786926627) (lf 101715094462601) (lf 101715094462601)) (node (lf 105015777091751) (lf 12080021544) (lf 105015777091751) (lf 105015777091751)) (node (lf 1990867) (lf 91268592222216) (lf 1990867) (lf 1990867)) (node (lf 13724936101522781798452) (lf 8707610890496253411364) (lf 13724936101522781798452) (lf 13724936101522781798452)))) (node (node (node (lf 10134610055) (lf 3326211) (lf 882802288551755824) (lf 10134610055)) (node (lf 57727649128487) (lf 9371720687753653223440) (lf 57727649128487) (lf 57727649128487)) (node (lf 17114325151) (lf 9371864823832450269238) (lf 17114325151) (lf 17114325151)) (node (lf 8389402717) (lf 8707628891700623392780) (lf 8389402717) (lf 8389402717))) (node (node (lf 918828891648401546) (lf 3277117) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 7449485351) (lf 9297978751853001097240) (lf 7449485351) (lf 7449485351)) (node (lf 99135754527527676485861384) (lf 1004399483054063624) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638241445) (lf 6567779561946705330196) (lf 15638241445) (lf 15638241445))) (node (node (lf 15944596496389) (lf 3178869) (lf 15944596496389) (lf 15944596496389)) (node (lf 33538661834789) (lf 14227767324) (lf 33538661834789) (lf 33538661834789)) (node (lf 113813078204559) (lf 1004407181648838694) (lf 113813078204559) (lf 113813078204559)) (node (lf 9298226494919463764140) (lf 129754184122416) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1302683) (lf 13087719478) (lf 1302683) (lf 1302683)) (node (lf 31339772813337) (lf 13690830888) (lf 31339772813337) (lf 31339772813337)) (node (lf 974937) (lf 7010501413119470108680) (lf 974937) (lf 974937)) (node (lf 8523800691) (lf 6789203550022498926628) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 84122371432583) (lf 3424531) (lf 8781478939281100046386) (lf 84122371432583)) (node (lf 89464347826477860678582280) (lf 112159850332176) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 12953575601) (lf 8265069192104676802624) (lf 12953575601) (lf 12953575601)) (node (lf 778319) (lf 1044912086343712780) (lf 778319) (lf 778319))) (node (node (lf 113810124955787) (lf 3375433) (lf 113810124955787) (lf 113810124955787)) (node (lf 11142328842870677880846) (lf 138548666662936) (lf 11142328842870677880846) (lf 11142328842870677880846)) (node (lf 8560262142083443753096) (lf 1062972117002059788) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16577847527) (lf 9002839851673342902292) (lf 16577847527) (lf 16577847527))) (node (node (lf 954862087250813074) (lf 3383707) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 101716973740197) (lf 6715389548831227346974) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510223439) (lf 1004403883919212594) (lf 6510223439) (lf 6510223439)) (node (lf 1144045712696983758) (lf 134152767569976) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10551960982613777399822) (lf 14228414548) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 106115288703129) (lf 98967589650476) (lf 106115288703129) (lf 106115288703129)) (node (lf 1827015) (lf 8560081958509419560968) (lf 1827015) (lf 1827015)) (node (lf 16980599027) (lf 8781505953182282924068) (lf 16980599027) (lf 16980599027)))))) (node (node (node (node (node (lf 1106053) (lf 2056435) (lf 6494019617145101828134) (lf 1106053)) (node (lf 999886538786652302) (lf 15033983072) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 105565532881048) (lf 7822239236948668891180) (lf 105565532881048) (lf 105565532881048)) (node (lf 2023575) (lf 8707691939896383438856) (lf 2023575) (lf 2023575))) (node (node (lf 110511187370117) (lf 3473689) (lf 855785088431390776) (lf 110511187370117)) (node (lf 1053936882281627786) (lf 116557896908816) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1614019) (lf 123158187999296) (lf 1614019) (lf 1614019)) (node (lf 2089183) (lf 8707745985290935238668) (lf 2089183) (lf 2089183))) (node (node (lf 927828394321764490) (lf 3457357) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 4362477613) (lf 810734797835190300) (lf 4362477613) (lf 4362477613)) (node (lf 13758980235) (lf 1004393985898496014) (lf 13758980235) (lf 13758980235)) (node (lf 9076870068535266164902) (lf 8781505944386189901844) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 2080579607) (lf 3539327) (lf 2080579607) (lf 2080579607)) (node (lf 134702322573461) (lf 9371720695450234617886) (lf 134702322573461) (lf 134702322573461)) (node (lf 44535388905489) (lf 1004407182856798264) (lf 44535388905489) (lf 44535388905489)) (node (lf 7449944113) (lf 15838576700) (lf 7449944113) (lf 7449944113)))) (node (node (node (lf 872488965) (lf 16980549869) (lf 1062940778772791334) (lf 872488965)) (node (lf 88255274414894044227608610) (lf 9297843639466133225488) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 68723839311901) (lf 138550008840236) (lf 68723839311901) (lf 68723839311901)) (node (lf 761931) (lf 97865930522636) (lf 761931) (lf 761931))) (node (node (lf 11476770955) (lf 3195173) (lf 1098992666072973372) (lf 11476770955)) (node (lf 59927477755949) (lf 6715326495137909162008) (lf 59927477755949) (lf 59927477755949)) (node (lf 125907840311429) (lf 113263388508236) (lf 125907840311429) (lf 125907840311429)) (node (lf 1925349) (lf 129751902421006) (lf 1925349) (lf 1925349))) (node (node (lf 114908697059469) (lf 3490135) (lf 114908697059469) (lf 114908697059469)) (node (lf 3288670225) (lf 918828887084204060) (lf 3288670225) (lf 3288670225)) (node (lf 114912724082829) (lf 14161477688) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906726091) (lf 134151425392676) (lf 15906726091) (lf 15906726091))) (node (node (lf 12282159239) (lf 10940039198) (lf 12282159239) (lf 12282159239)) (node (lf 34638307680295) (lf 116558836432926) (lf 34638307680295) (lf 34638307680295)) (node (lf 123709085556881) (lf 1071984269629177960) (lf 123709085556881) (lf 123709085556881)) (node (lf 16577880243) (lf 130857453863016) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 13221666949) (lf 17114833089) (lf 1062942977796046890) (lf 13221666949)) (node (lf 100066766635142) (lf 819734300642836496) (lf 100066766635142) (lf 100066766635142)) (node (lf 8523341879) (lf 116560312827956) (lf 8523341879) (lf 8523341879)) (node (lf 1826971) (lf 8560027917512914272268) (lf 1826971) (lf 1826971))) (node (node (lf 81000834017453136196747268) (lf 3359031) (lf 8781695128555888640080) (lf 81000834017453136196747268)) (node (lf 792728653582860428) (lf 9371720692151699734552) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 15503777927) (lf 139652204838996) (lf 15503777927) (lf 15503777927)) (node (lf 7852597349) (lf 91269397528596) (lf 7852597349) (lf 7852597349))) (node (node (lf 3422740499) (lf 3342697) (lf 3422740499) (lf 3422740499)) (node (lf 12148170899) (lf 927851479636181020) (lf 12148170899) (lf 12148170899)) (node (lf 1695823) (lf 122606552842276) (lf 1695823) (lf 1695823)) (node (lf 139104127639757) (lf 114360618450986) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 972861642219094152) (lf 11544059948) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 100617327796375) (lf 927841584031383592) (lf 100617327796375) (lf 100617327796375)) (node (lf 102762089264516544363790356) (lf 9127297032) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104664461525) (lf 8560054952304818077732) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 7305658333200028598407) (lf 3211529) (lf 1098975073886765104) (lf 7305658333200028598407)) (node (lf 26940786647049) (lf 9371756716550672252944) (lf 26940786647049) (lf 26940786647049)) (node (lf 35738356260913) (lf 116560447045686) (lf 35738356260913) (lf 35738356260913)) (node (lf 8389369933) (lf 7231916387398939181068) (lf 8389369933) (lf 8389369933))) (node (node (lf 1140973575) (lf 3473729) (lf 1140973575) (lf 1140973575)) (node (lf 2886000655) (lf 8265060162915189489688) (lf 2886000655) (lf 2886000655)) (node (lf 114912455598217) (lf 1062972116733624328) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443547813) (lf 6789149498030877360148) (lf 16443547813) (lf 16443547813))) (node (node (lf 46732801187861) (lf 3449251) (lf 46732801187861) (lf 46732801187861)) (node (lf 64324987412501) (lf 17046683676) (lf 64324987412501) (lf 64324987412501)) (node (lf 8781650092566125297806) (lf 122606955495466) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8523735119) (lf 104465550524466) (lf 8523735119) (lf 8523735119))) (node (node (lf 33537051025421) (lf 918844288233209928) (lf 33537051025421) (lf 33537051025421)) (node (lf 35737953542169) (lf 13825065000) (lf 35737953542169) (lf 35737953542169)) (node (lf 581655) (lf 6789149491433807593480) (lf 581655) (lf 581655)) (node (lf 17114783975) (lf 7010591500505180471332) (lf 17114783975) (lf 17114783975))))) (node (node (node (node (lf 1597573) (lf 68727732019261) (lf 792724797909237798) (lf 1597573)) (node (lf 8191210140077751713934) (lf 16913031292) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12013887643) (lf 105564659515436) (lf 12013887643) (lf 12013887643)) (node (lf 5973385289) (lf 8560226073697495678984) (lf 5973385289) (lf 5973385289))) (node (node (lf 900799099506311300) (lf 3391773) (lf 1098979471933276216) (lf 900799099506311300)) (node (lf 26941055131661) (lf 139647641436176) (lf 26941055131661) (lf 26941055131661)) (node (lf 46734412161093) (lf 7600977402648716738632) (lf 46734412161093) (lf 46734412161093)) (node (lf 12986944728738600517712) (lf 9003074034455920082956) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 9346855575561) (lf 3440975) (lf 9346855575561) (lf 9346855575561)) (node (lf 3288670225) (lf 10603446300) (lf 3288670225) (lf 3288670225)) (node (lf 42336231399437) (lf 1004407180038225934) (lf 42336231399437) (lf 42336231399437)) (node (lf 13282128667113555558440) (lf 91270471270436) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 3691175955) (lf 1135014318145765392) (lf 3691175955) (lf 3691175955)) (node (lf 134702322458773) (lf 98966650126366) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510223433) (lf 1071979319209607224) (lf 6510223433) (lf 6510223433)) (node (lf 7047094321) (lf 114361960628286) (lf 7047094321) (lf 7047094321)))) (node (node (node (lf 2483134469) (lf 2089087) (lf 8560226090190170095654) (lf 2483134469)) (node (lf 125906229502117) (lf 774698303697944592) (lf 125906229502117) (lf 125906229502117)) (node (lf 68723570745373) (lf 100067638165556) (lf 68723570745373) (lf 68723570745373)) (node (lf 679963) (lf 107761535320076) (lf 679963) (lf 679963))) (node (node (lf 13624270987) (lf 3326245) (lf 1071986461069115452) (lf 13624270987)) (node (lf 59926403915789) (lf 810731499300388888) (lf 59926403915789) (lf 59926403915789)) (node (lf 8412634141899923931268) (lf 138552156323916) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925351) (lf 7010501416418004992014) (lf 1925351) (lf 1925351))) (node (node (lf 97316510998665) (lf 3440987) (lf 97316510998665) (lf 97316510998665)) (node (lf 11879678096) (lf 819754091852234780) (lf 11879678096) (lf 11879678096)) (node (lf 114912724033677) (lf 12751364158) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040943787) (lf 11140562982) (lf 16040943787) (lf 16040943787))) (node (node (lf 10330428896601853558792) (lf 107215269134376) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 93696104703966975552176150) (lf 9371954882630858309662) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1008921229322190992) (lf 6493884492663606050824) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 68727329415253) (lf 6272640672762163413028) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 2617319431) (lf 17047716032) (lf 8781713122063677227050) (lf 2617319431)) (node (lf 1035927981061849222) (lf 1008885487810969616) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12953575583) (lf 138550545711156) (lf 12953575583) (lf 12953575583)) (node (lf 2056395) (lf 8560036924712169029644) (lf 2056395) (lf 2056395))) (node (node (lf 95117487743109) (lf 3522871) (lf 95117487743109) (lf 95117487743109)) (node (lf 1062946280693858444) (lf 9297969744653746339864) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 57729259986953) (lf 139654889193596) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315693605) (lf 101165002326036) (lf 7315693605) (lf 7315693605))) (node (node (lf 10403094675) (lf 3285391) (lf 10403094675) (lf 10403094675)) (node (lf 16308920467) (lf 954875276826345500) (lf 16308920467) (lf 16308920467)) (node (lf 100949364644900102929465358) (lf 1062972118612672548) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104127590573) (lf 134151828045866) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 972878684850651272) (lf 12080021539) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 9076653869361651925142) (lf 1144014369366392872) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134704470204565) (lf 129751499767816) (lf 134704470204565) (lf 134704470204565)) (node (lf 1135041812513980628) (lf 792723698397610020) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 13745036271621) (lf 3293453) (lf 8560226095687728234544) (lf 13745036271621)) (node (lf 57727112224777) (lf 9371765723749927010320) (lf 57727112224777) (lf 57727112224777)) (node (lf 11806208975238779568176) (lf 9371954895824997842998) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15101305037) (lf 9002803818478277361676) (lf 15101305037) (lf 15101305037))) (node (node (lf 2080497675) (lf 3178821) (lf 2080497675) (lf 2080497675)) (node (lf 7449436175) (lf 7822347312344609701912) (lf 7449436175) (lf 7449436175)) (node (lf 119311039013001) (lf 1004392886252634124) (lf 119311039013001) (lf 119311039013001)) (node (lf 7047274535) (lf 7010555462912068419604) (lf 7047274535) (lf 7047274535))) (node (node (lf 117110136283283) (lf 3391869) (lf 117110136283283) (lf 117110136283283)) (node (lf 31339638464533) (lf 918821190502776862) (lf 31339638464533) (lf 31339638464533)) (node (lf 44535523156041) (lf 1004403883784994864) (lf 44535523156041) (lf 44535523156041)) (node (lf 140203773485263) (lf 12348522552) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10478164998020038606868) (lf 927853686511222860) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 11511056563710617616424) (lf 1135030259721961512) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1827033) (lf 8560036922513145774088) (lf 1827033) (lf 1827033)) (node (lf 2056315) (lf 9002839860469435924516) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 1597575) (lf 14020088513050675347548) (lf 8707655927592038826022) (lf 1597575)) (node (lf 417827) (lf 6346364587667236257808) (lf 417827) (lf 417827)) (node (lf 137451705614490) (lf 9298077842039919706156) (lf 137451705614490) (lf 137451705614490)) (node (lf 5973286937) (lf 81373255860236) (lf 5973286937) (lf 5973286937))) (node (node (lf 1006739467) (lf 3522845) (lf 1062953972912341052) (lf 1006739467)) (node (lf 59926403964965) (lf 819738698689249304) (lf 59926403964965) (lf 59926403964965)) (node (lf 97926681115943859833552900) (lf 8265069196502723313736) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15101305041) (lf 93468018163726) (lf 15101305041) (lf 15101305041))) (node (node (lf 26939175837705) (lf 3375445) (lf 26939175837705) (lf 26939175837705)) (node (lf 401425) (lf 109955994943516) (lf 401425) (lf 401425)) (node (lf 59928551661581) (lf 122605479100436) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638249672) (lf 101166076067876) (lf 15638249672) (lf 15638249672))) (node (node (lf 10268893331) (lf 10939072540) (lf 10268893331) (lf 10268893331)) (node (lf 1098977826827436180) (lf 100066161770526) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 114912858317001) (lf 129757338239036) (lf 114912858317001) (lf 114912858317001)) (node (lf 1657385142991847472) (lf 134153170223166) (lf 1657385142991847472) (lf 1657385142991847472)))) (node (node (node (lf 9463472261) (lf 14093884494345342271550) (lf 7231916403891613597738) (lf 9463472261)) (node (lf 1026915284114751620) (lf 9663905808) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1564735) (lf 109963242962996) (lf 1564735) (lf 1564735)) (node (lf 104576584825608356753915930) (lf 130851279847436) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 1155085) (lf 3162411) (lf 8560226103384309628990) (lf 1155085)) (node (lf 130304007577771) (lf 927825091356852248) (lf 130304007577771) (lf 130304007577771)) (node (lf 5302198343) (lf 9371900865823608832078) (lf 5302198343) (lf 5302198343)) (node (lf 1990891) (lf 8781442890692871716878) (lf 1990891) (lf 1990891))) (node (node (lf 792713258540826760) (lf 3440993) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1466419) (lf 12080021532) (lf 1466419) (lf 1466419)) (node (lf 130305886822541) (lf 14161674320) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941613) (lf 129753513033766) (lf 1941613) (lf 1941613))) (node (node (lf 10330573028832560971784) (lf 1335336) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 101717107957927) (lf 11543085096) (lf 101717107957927) (lf 101717107957927)) (node (lf 679955) (lf 8781289765007005958152) (lf 679955) (lf 679955)) (node (lf 68727329300533) (lf 7010510435711887654948) (lf 68727329300533) (lf 68727329300533)))) (node (node (node (lf 10134560903) (lf 3162371) (lf 8560118009296671146032) (lf 10134560903)) (node (lf 57727112241189) (lf 7527046280379342618640) (lf 57727112241189) (lf 57727112241189)) (node (lf 140200686117023) (lf 109963377180726) (lf 140200686117023) (lf 140200686117023)) (node (lf 1810525) (lf 7010528436916257636364) (lf 1810525) (lf 1810525))) (node (node (lf 774698310208405636) (lf 3277113) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7449485355) (lf 7600878297068635340824) (lf 7449485355) (lf 7449485355)) (node (lf 99135754527527676485877828) (lf 1004392885984198664) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906709733) (lf 129752305074196) (lf 15906709733) (lf 15906709733))) (node (node (lf 7748434236364146507923) (lf 3457393) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339638579237) (lf 1008919572671741980) (lf 31339638579237) (lf 31339638579237)) (node (lf 131405666967751) (lf 1004399485067329574) (lf 131405666967751) (lf 131405666967751)) (node (lf 1135037413930598572) (lf 104465416306736) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1946378251) (lf 12214255651) (lf 1946378251) (lf 1946378251)) (node (lf 1515577) (lf 1135017065582231592) (lf 1515577) (lf 1515577)) (node (lf 9002984002601856041108) (lf 6493992579054663139336) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9298262528114529304756) (lf 8560081973902582349860) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 40134926082057) (lf 3457297) (lf 8781713125362212110384) (lf 40134926082057)) (node (lf 57728185999369) (lf 7600959357463881646096) (lf 57728185999369) (lf 57728185999369)) (node (lf 1441187618913452080) (lf 7600959383852160712768) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 16980353229) (lf 855760899175579660) (lf 16980353229) (lf 16980353229))) (node (node (lf 87420906365063) (lf 3293509) (lf 87420906365063) (lf 87420906365063)) (node (lf 7449600015) (lf 9298113859841822457880) (lf 7449600015) (lf 7449600015)) (node (lf 8560226109437932765320) (lf 1004407179904008204) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577798375) (lf 801722101559345172) (lf 16577798375) (lf 16577798375))) (node (node (lf 117110136283269) (lf 3506557) (lf 117110136283269) (lf 117110136283269)) (node (lf 64325524299813) (lf 1134993975837786142) (lf 64325524299813) (lf 64325524299813)) (node (lf 53331750412361) (lf 1044957720908464176) (lf 53331750412361) (lf 53331750412361)) (node (lf 131407344877774) (lf 127555697705016) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1302559) (lf 1135019269370642508) (lf 1302559) (lf 1302559)) (node (lf 106115288719541) (lf 1144052852273938472) (lf 106115288719541) (lf 106115288719541)) (node (lf 1728711) (lf 8560054936911655288840) (lf 1728711) (lf 1728711)) (node (lf 8523833459) (lf 1071946878650122276) (lf 8523833459) (lf 8523833459))))) (node (node (node (node (lf 1335443) (lf 14020088509751603462204) (lf 8560118003799113007142) (lf 1335443)) (node (lf 1466531) (lf 7526956208386795044880) (lf 1466531) (lf 1466531)) (node (lf 35738221977645) (lf 9298086849239174463532) (lf 35738221977645) (lf 35738221977645)) (node (lf 15101272265) (lf 90169349013516) (lf 15101272265) (lf 15101272265))) (node (node (lf 5033517067) (lf 3473695) (lf 1098986069003108412) (lf 5033517067)) (node (lf 33538393350181) (lf 1134990677302804504) (lf 33538393350181) (lf 33538393350181)) (node (lf 117111478853765) (lf 9371954905720602493000) (lf 117111478853765) (lf 117111478853765)) (node (lf 942183) (lf 104463134605326) (lf 942183) (lf 942183))) (node (node (lf 10035389090457605750792) (lf 3490133) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 4362477613) (lf 327708) (lf 4362477613) (lf 4362477613)) (node (lf 100344827939109294114947084) (lf 14966636582) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315742763) (lf 114360215797796) (lf 7315742763) (lf 7315742763))) (node (node (lf 10671546515) (lf 107212987236382) (lf 10671546515) (lf 10671546515)) (node (lf 31339772796967) (lf 9298059819944828796958) (lf 31339772796967) (lf 31339772796967)) (node (lf 114912858284177) (lf 134155384815676) (lf 114912858284177) (lf 114912858284177)) (node (lf 7852679219) (lf 127557308317776) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 10000375941) (lf 17114783983) (lf 7010591503803715354666) (lf 10000375941)) (node (lf 3691323431) (lf 6715326490739862650896) (lf 3691323431) (lf 3691323431)) (node (lf 4362592287) (lf 9371864822732938641460) (lf 4362592287) (lf 4362592287)) (node (lf 2056413) (lf 6493992581253686394892) (lf 2056413) (lf 2056413))) (node (node (lf 42333143965709) (lf 3522863) (lf 8781713133058793504830) (lf 42333143965709)) (node (lf 97318390243469) (lf 1143997876691861528) (lf 97318390243469) (lf 97318390243469)) (node (lf 15503794375) (lf 139651802185806) (lf 15503794375) (lf 15503794375)) (node (lf 1990819) (lf 8781532962685419290638) (lf 1990819) (lf 1990819))) (node (node (lf 936845489248256136) (lf 3539297) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 11289920812058490978322) (lf 12214255644) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 8707800064226900869260) (lf 1004393987374891044) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8389500973) (lf 101166478721066) (lf 8389500973) (lf 8389500973))) (node (node (lf 101715094446217) (lf 138546787147816) (lf 101715094446217) (lf 101715094446217)) (node (lf 135802505339063) (lf 1135006070465789992) (lf 135802505339063) (lf 135802505339063)) (node (lf 1728659) (lf 93467615510536) (lf 1728659) (lf 1728659)) (node (lf 13724936101521842143284) (lf 6494019616045590200356) (lf 13724936101521842143284) (lf 13724936101521842143284)))) (node (node (node (lf 11208351879) (lf 3350935) (lf 936845484885508144) (lf 11208351879)) (node (lf 31338833174537) (lf 6715425569931664982032) (lf 31338833174537) (lf 31338833174537)) (node (lf 140200551833759) (lf 7822347328837284118582) (lf 140200551833759) (lf 140200551833759)) (node (lf 6510321693) (lf 9002776796880513089548) (lf 6510321693) (lf 6510321693))) (node (node (lf 918828891447050372) (lf 3350935) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 4228259855) (lf 9371765728147973521432) (lf 4228259855) (lf 4228259855)) (node (lf 128106595147973) (lf 1004403881100640264) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443613413) (lf 6789140490831622602772) (lf 16443613413) (lf 16443613413))) (node (node (lf 29139004497941) (lf 3195253) (lf 29139004497941) (lf 29139004497941)) (node (lf 33538661834773) (lf 1135023662652096540) (lf 33538661834773) (lf 33538661834773)) (node (lf 131405532717199) (lf 1044957720237375526) (lf 131405532717199) (lf 131405532717199)) (node (lf 1135037413527748780) (lf 130853695766576) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1269907) (lf 1008913531800387648) (lf 1269907) (lf 1269907)) (node (lf 35737953558569) (lf 1135019264605519912) (lf 35737953558569) (lf 35737953558569)) (node (lf 729111) (lf 8560027915313891016712) (lf 729111) (lf 729111)) (node (lf 8523800679) (lf 801730897652367396) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 110510650499207) (lf 3178773) (lf 9002839868166017318962) (lf 110510650499207)) (node (lf 1400875) (lf 9298077826646756917264) (lf 1400875) (lf 1400875)) (node (lf 12953526449) (lf 113262583201856) (lf 12953526449) (lf 12953526449)) (node (lf 1040479) (lf 1062926485121630220) (lf 1040479) (lf 1040479))) (node (node (lf 113810124955783) (lf 3408201) (lf 113810124955783) (lf 113810124955783)) (node (lf 11142328850567661961230) (lf 139648178307096) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 1663051) (lf 1071979316256817164) (lf 1663051) (lf 1663051)) (node (lf 16040911047) (lf 855765297222090772) (lf 16040911047) (lf 16040911047))) (node (node (lf 954862087049461892) (lf 3408255) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101716973740181) (lf 7527046288075924013086) (lf 101716973740181) (lf 101716973740181)) (node (lf 53331750412305) (lf 1044957721042681906) (lf 53331750412305) (lf 53331750412305)) (node (lf 7449976937) (lf 12751192124) (lf 7449976937) (lf 7449976937))) (node (node (lf 10551960982613777367054) (lf 14227767363) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 105565532897460) (lf 9297969755648862617644) (lf 105565532897460) (lf 105565532897460)) (node (lf 2023647) (lf 6789203534629336137736) (lf 2023647) (lf 2023647)) (node (lf 2072827) (lf 8560226089090658467876) (lf 2072827) (lf 2072827)))))))
set_option maxRecDepth 524288 in
private def p38723 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23b4451525d9ede3e2c1b88f18a4b719bc2d38698a4b30eb492bc9671195495632f861523ee06cc929c93724a3259c442524f882a47ea4b7c97112de2072926c7f1084e47ca925c8e111d225f449e8899127607ec3158690a3e710f48f991fca38347044bd5217a42e2262924c80310021b02923c03f02f2491600c80dea48716f440087aaa41322849048472a4831a1c402845d108548fe07d8564a47b16e433985d4a47716e42ea52398932174291bc5030a7948d647491c903f948ce36b875688d73dc42358f56a4630cb47a9522f816e04da916c31508ed48ae2dc85d0a45324f449d522783de48964478882a373074c0c391b903f543ee87d81b2812b130430440938126001c04a5223862611ca910c68101d207fa90fc5df0d21487618a8474a3a316d48e8521b8682104a90cc341082d475633f91d4a42f25f449952158d12114c909c1a504114756348893312fa22644bd91d4a423076c0798206a3b318442da91d8919f23b4467520fa1c24836238920b9276482649e88e8a40f065c0cd8022a40b24cc901c97d12f548061a083cea3ff043c0f651fd8cfe1f8421e8832a3c7059c8f151fb8cfe1f842248832a3f311640d290e8a3ef185434851f5906647ce4bd897d11c211c28f8c43f062a3d5a8f7c769106947b618a8472a3d712f427d51e992e225ba8f3c973123617228f2c91f127a25dc40d491989ba23fe48c897111fd442e88590e09237259c48d51e38cca47862da860d0b92477e88b90e0a3bb19fc3f891bd1066476e4b7897112fd47662e481b323af24644b88882a3ab07ec2f48832a3a724644b8889aa3a317248e7c91b12ce22440f7510ba21625ba8e6c19d0391472e3d6881aa39324f445051c7886e07ea447c971111d471621d90ed08e2470e44c91c192fa23828dfc19d0fd20f3a8dec7f1103546ee0e990ed237307bc8dbc89912fa22328dac19921d11d7e341875ea367076c1044229806a08a28d8c6730932174a8d7c50921fd46b60539134a3571c143818608a3531cbc3ba424d84361c1412651a78d761abc02c824aa34b00fc06f4889927a22228d1c0a701ad468646088a4a33f1b942e787d8a2c71b5c38940e18db21c4a06ec0dd00120382454d1631151467636b915ca3371b943e851998e460b328cbc6fb12994656080919380ba18228c8c8ab086623764a788dca31f19b42ea518d815a0a1a8c5c71b0e8946262418517092d461e10f83810f4a0d4247bc93111ed461606f852b0a7219528c1c03f02f1460637b86c0a2ff11e4199517d8982008a8bdc4830b8612528bcc15102fd45de10886d306ee089a8bac811086545ce30d8608a2e3011c2e7817e849b0194126511d808e44728b7c7230ead45b60f081df004545ae0a88178a2d31adc3ba485790ae00128b3c1df082d45963718756a2c7259446d494b92ca252a8b0c61b0ba914a629a85290ca923064b488c0911706d4431c8631115457e327854092931a8c4a489691281457637d87128967121c259515b80ca18228acc8f512c3253c4b048d991b210ca4a6c05f0495217e42f894c916325a44585157843201243748238a2ab1bd43894561891201842b086ff0991454e3aa91518e4a1c9c32a514f8e461dd28a6c6c10046091436080230fd6069c1e9514b84321b9c3d2823b00160d428a4c7a50fa144f610c9147046e1a94353913ca28f001c004824b0d5e0a1a8a2c8c112d225728a1c729050d236645b88d8a283121c02486e9095d44fe24380490dd212c245bc969116d13f639487588007085c130839f09fa000c19e513d8496004414345458bea0f4a29fc5450c7a14fa437c93110dd44ee10c80490dd208da89cc965115144de05691358e5e0a1a3afc66d0c321a623adc75b0d4e1d7a899c871021325f444c4107820e00440844a778f4a0e143ea4a7594ee164c2c28a7494ef44cc53a857314ed44ce2c68581191d29ee5318a870f722a3253aca7b0af229d2898cbb70e1a3042897c0b30ca91c6638c8b9ca25b1a0c30f85a90d311c663868b748e2f1c643528716a2571a0c2dc86190c1144a612e82511bbd449e34185990a061592880c685220144961098211042a3eba274c0a7056a035a26fc4e909be182267bc72f0eed33d667a8cf70c111cc63988286a247106c890c809100e1b0288fc1db004513f6377824289ef13f42f884f6a23b121c2e786e509651cae396872b0ca9446e31181caa233188c0e65117926a44564b88918a22719942e381ed2223246c4b38890a21f197c0f6868f221b223c885c9711269244e280851a90c3218448951099082440a883c6f50ee9178e2f485e31065441634284bd0a06165c2b251038d061674880c4bd0ad143fe25e86830b3a159287ec7ff10591dee6f18df904c237f23bcc77b0d5e1de287dc89912fa220287cc833082b228449e8984839f1ccc32a41c5839e17d40e24413882a194c20950f7846e002414350f5833e076410750f38db21c42878c7470e9a1b02877c3290b1a02fc08e50ed8d02074c87350eb8e921d3c36050e983ba0822873c43b21b543963c287812151438e1ff81c8a1c319ec30686590d21437e86f90dda1ba31541ee8c30a1bf2b8456d83d9159943761f383e1185d436e0c981faa1b319ec2ca86150d29435e30a868ca1ab02940548654a1a705441a850d1842208a2867c03f01b1) (ReplayFast.packedGroup 6 0x4a229a1c66b085a4c42348c67b0d214d060e99288a67f181427d5227a44e06ba99ec66f0b3214ea99dc68323694ce61fc8175255d4cde340818703f549b610c926ca66b470423a533382b248ea998c8e108e54cbe2cd853aa65b1904329882ca657259c4805329a4a606ba442c88512ce2394238489791da225a993c1990112071a4bdc97d0cfe25ec41948c392ca230a8e8c6650c1e47428f7c67f23dd47568ea85df264b177487c5323817e38c291fc689097a167c91f531f861e4c2611f8f2aa43f187490f5307921623f297dc0d10045171e2da85c6918f02fc0f848a19142231c607930903a62edc42292fb185117462e89239093a1d62976c42102be4bb423b52fba5f6110c19292a3030e2b1297dc3eb15894aa60b091d891434c2442288a118514a8e34092a8a4cf223c47148a1a612231c607867103a61a04221931f066a4a8c2ef85dd03f6228449e898524cd4a8e5db8325088619c40e9868114b24c8c951897d11324c940fe859d01d63072951c9c70ffe2edc470891708ea4c1c1eb83df17fa30241a0819d25f61eb43e58c230b6a19942e481592546446a992c681113225ec0fe81fb01c603ac2f48c1d106e1d8488053238e2e44c47ad531fa25a1c5c98f532192a21e5a98fcbb7064a44c41968f5a919722744b388cb25ad4c767788e6b03d2418243ac90112ce21d298dc4b709b54c664858870a5f720b41c98395008a4bea95fc669257d25564b38954a62f0f7c1928474a62b08641c95313904e14fa988c16723a14c3e022817aa61b059c0f75309984a231c6078bb7064a4c3c5fe9309087e4c3242dc0051262216a986c65f03a61a04932930b08ea2b141ef8c0925a3116c9685309a61e2ff432f81d30d0230a4221930d26160f5c1ef8ac518124c240ce8341126625f444c897b238e499a987c3250cbe074c34083e5084211dc21f9264a61b110c340865f03a64994945530b8cbe074c92fc68124bd4c2634890e10c16308c90fc7cb243d4c1e1f292b6a60b104c981c1e1226b087489a5301830e06ca2eac5b90cea17528e3c681238d4bfe2838654a38f1f6c2f491c7079d4bf60ac81eea1b71a0422490daa5f71b8c11b52f98b6a05642e443ff838a071c0ce83fea5131a0494452f78c4602240a0813f0146037c021803f09ea48c630281c6a287223c43948c7918e450c5c1491f927a247a43cc8ed10f1242e4be890aa287303c0ee8bb722860f7c1f28c0917fa116497a5143a28648c460752f58ffe4862918d1f9080a48c296dc03701ad48c65db830d2461450e60781dd0ce21a0c3ff8bb70c4206648fc91b50d32081c21b856d01c60cb4186914314b23d4c691847507fe195447380af0aaa25640828877002a015408f92db038e09541c48f12a28747e40cc812b039a0ffc0cc81dd0ffe04ac07981c7039a0e341bf882d083606de10e9142835f06dc2ef81aea5e7111c96b52f1a4062542977c6350c5207ba976c1b325d7494447252398b7248e2974c0bf0aea04728d8c5b923614b9e49f88eb08ed4b9621c846c92af25644ab52e183164952463c8c725c22e0a968c34125a14b8e24e85d0a5c3303c3ff845d03ba105c10f913725be10145db8c0907be0c3421c832d20a94b7e22e868723694b66253804aa2c316e433a87cb22c144de3f491372481231e6148c0f118e2e0a945c30d088211d2463d1f9184a2edc32f8c0907be10f4463527f8c224a2a90fc5b90cea49fa49dc1990d12081c0e681c901e64b62463c67f18121f84186823f08ea2384474897d127a231c49d921f07614b7622392dc8ef7405413b877aa5bb08fc1879010a5b71a241038f2b00be091a96cc16b253922fe47688bea5af08fc1d852d5930622f64ac88bca5a705840f752d187f246fa967c5b924fd48d6340831301d248d423952cda3d2238a965c66b02be49cc91281b2a26f201422d81dd226e4b1287cc67f21f147d633f91f4a5934b1c1ca87c50f9a1b02963c17702de008a962c689034a077410752c38c0a180c1e752c18cea20b295fc0bf03d94af62818654a57719442a152b982da008a95bc42108e14a0e33d865d0fe24a0a95ac88d03e10f36197848087970f2c30383cca567225449e8976a56319940b0818723b143e687c81faa55f0674956c61d03914aae31f8641082d47e634491f8a55307ec8e18474a54f156408352a5a38211ca951d2a3068200ec1c852a386820e541c887c9046d484e320863924254a8622d9200a53f022488c529d810601f4011529b8b6a123c2e2529992fa231a94bc4b7124725f449185eaa52b1f8c3f386c0a52718d48fd45d58c3a1752948c35d1e2d23ae47688eaa51f260c488c95912214a3603981b4a51705840d9524f8d0211249275289888a436a943c0bf1c694a161fe81c4a50720cc9028690a26f44dc20c414787560ec40a3833ea5031a2422e90e8a4ff05d42ea527d8cfe112c8f7468d8c26163c346527b8b7a195293cd0d5004549de3bc8d3ca4eb1fc48fd527382be10b40f752718bce06c2937c073036149b636e8234a4d31a24934524f8fe2493c86d45918c261644347526b8bfe181c934c44f21d1499e3b48836a3ef197c8fb526591c223a44be893d113224ec90f81faa4c7110c33f8769062a11cc470897d113225ec0fd85e9106d49863b48796a31f16e48c7525fa3ee061c49f81fb1147)) (q (ReplayFast.packedGroup 6 0x5056901890b0fe21d9c41885e50aa1504e44781eca7eb061c0e993f4a823117c104540f8c9e20b2a06c911130620da48cc48f0cc224642e3540b808612baa04c7a921a5501e48f881690d719fc0c587e110d6261441853d5a7aa260aa02c54b251e20c2a01c97f222a17229b9d3730b9149c626e84db0b8649c2a00c631102d4ffe24681590ba54ff62f381b4a7f7193c2a153f9807a02329fbc7e908be210a9fac0e903f14fce28f93f1920e224a9f7c08d27db004c0bc53eb9222227a04ac05d01294be63d692f8a7d31fc441853e7807a00dc29f53e58a76010c25853e38cd2223c48281ed27c318cc28d53df807e035a1a2c7e5068a1eaa9eec63110614f6e24f84f4a7b304249019293a526436a9ebc1dd06824b14404c417082620248c653d59222153a9e9c0e9089607fc20a8832a7a300640bc53cf806e14f29e6c6b10f9d4e260d09388a797242c2a853c9815a44d29e3c90512a61e529e2c76d106d4cce3d69332a7871cac2af850aa78312f42b253bf8a2e1e529d9c7ad27654ef6283853ca77712dc2a652498e0e49229dcc03d09594ede18b811ea76b1b7c3ab53b3891a171287bc1a721ed4ec68e481fea62748e424c9312a75f112c98553ad830e074c0fc53aba22e17129d4c65f0d22074c9d3c933021207e29d2d115126a1a429d1d28f0a954e8624785c70a32241c48e539f81c6153a9cec551251e20d29cdc5c7222a24d434748ff8cc2123c47f85c6a7331dac9cbc54b0f222186430895aa72b067c01153938fe220ca9c8c1dd040d4e3e977881aa71b1cf43ca538b8c2a1a529c4c34302ad4e1e37284aea70b140c2b153838ec2038c25b85508fb31dac2a847d38fb21aa43e953818a0215329bfc85b12494df699b937ba39226149bcc769106d4dde36d84aea6eb1dfc2a55373a3ae06c29b8c0a701bd4dbe39e879090ff215c43f536980921ba411d535f8a02152a9a5c88f125d4d2632f9368a6230d041e552f3a45648ec0bb84aea5db011c25751e1a3c20312939c769088e20da932c09710ae234292ac5250ca9492e3b3854aa3c3216443651b987c64d7a8c4c039007a174a8a3c1a72253016c30451138ed61e52887c0450bad43de0d0802292fb15cc39e89718a32152c4b5c90b120525a630e93488ba316e42e8496787ce4bb24b2c6652621257e33d925492b319ec92546818d0246e24a7c67b24c9251e2da9112928719ec8874941865643da49ec7e125e524c632c91e0925f19ac939492d86f24d2a2c8c67b0b2108a636a822892571b348c4492984b644a2476c21d228d07f634081fc8d2b19ec34a433d842e0cf219dc21706750cfe10b833e8673085c19c4281842a0a02249c483092512562418494892f120c24b42278422089a115c2110455153633e854c8b9316d42e445c58b6a1712349c67b0d2520ce33f883284031a0410041f98d0207e20ffc68103fd20d633f8834906319fc41848398cfe20e22a9c67d0aa5154633e85508a9719f42a5454f8cfa153a112c211044922d647688b490d724f44354895927a225242cc96510b123564b288d4924f25ac4af48f192d623c2453c96b114d241e4ac890690ef256443b487b92ce21ea0a5c967029522ce4b388b290fb25c443e485d92e22172050c971014124164b8890491f725f447d48bb92fa22ea46fc8df128d23e646f88f890d324c443448d7929e235a351c9690d4512ee4b484ba90af25a442b46a392821a8a492c9430d4518de497863691f724ac31b487d925a18da2f5c9290bd521ee49285ea90d7249c2f544bb91f612ea0a5c87d0295217643d814a814321ac050400590ba001242cc85900094db637782438426090a346c67b0d194dae0c981fb8d0207ea9b4c6150d1f19ec347415387021e940a983b906a148e630d8673247120de33f8836a1cf1a0487352e38cea4b8a92dc68324b54c9e3119326a3671a248d951b58d1246d28c6c21d2319253610d894ca35b08748d64a778dce29da8a5c38522954d9e3808cf68e630874398423b843208ea11cc219047112ae24384aa8963121c25847ab8b7a1eaa0abc5bf02ad08d610c8234846f086411b4233843208ca127c21b049d1a6634186988497086c125424984360922123c21b048d17662dc85d88ba716e42e945d78b72175a285c48b0a1512b624384ac895f121c25745658d0a1592264c48909910a1e10e82868acf1a142b345638d0a158a2b4c6850ad115ae342856a90871a1c4214351843e0d42869c21f21a50836344820c840f1a2410350e98d1243a2104c6890411082e344820aa5c3187c97052c588b24b12921c7e32485465e10d9196a27b0acc89e50f58d1243d29b2c197038d083e344820ea6c712fc3045361897a167c27d535f8316435e30a867b036a494c86b535d8c2a222c870535b8a061502445c88b127d4d669088022a6af00dc0455355847e379a9a9c5a509e94d4636c87cf269f1ac438952e38b721f1c971534d8d0a12f43045283888e4a0a9a5c37306f63f929a4c1c9039a05b494e52118d1248429a3c4ff016e15028f3c7b923cd4b86341866f0b461a624a5c67b07c64b82479c94b11e54d0e3dc934292ab074c92749018f2e2554480534592ee242649e8908a3cf16d4335842d23cd247e48f8976a3cf206c0b391e691ff23fc26b51f78cf647da079c0f301ee008a44cc97d1132) (q (ReplayFast.packedGroup 6 0x55ce05f8120aae31b9c11a556f9c460a4c70f4fc3855e3f0aab6c041046555ae86a93deaad3098c7d85567847e3cb2ab2c31b04463c4aab1c01902fd558686a952101ad557e915817eaabb1b8c11a555b807e05fa0fac669018607ca0f5c1eb0c5607d237bc6f70fd9287e2ca8589143d20260ee8808aab3011c01155578a9e189c34755558cb61a3aaa9c45701e5554632d85890d1d03fe07f80fd0045553e021954d81460362aa5c7ad2471552605380d8aa8f01142ec5545808a01242e955438d661ae43bb55418d5a003435f81790fa248eaa9fc6f50e2254f63538776a92b093c3f38701108530f6a4a8690842f11147ab42138426085c1d74bff97fe1cfc39e8bf897ff30f43a08bfeaa7710bc0f85413913602fc3349412aa7318c42a555378c3219b4a9887a521a654ca404c809041554d636f87d0aa5f48aca97923aaa671f4437285d2aa6348ec91581512a5f011c0bc552d8c7e190420c547d889251f486d552ba356093aa94c5b1236216baa93c509004546c630d91b09cd3163405f8e689ccb39940f4905aaa4b0b6c79c55238d5e1c42a90c03f0086174a9d1c76d096e14049d1883881e7067c07954098832502420940f381e6447e0cf820d0416068c88f551f81460412a8ec3211eb9546e30a8690aa33113c0ee8416aa2f077410555158bea181427c547fa8fe4daaa89c1872955544626280f90ac9543e35b87d4a9bf543ca6f836306be3c62a87cecd1eca0dd478a419f83b2067c104550d8f7224c29d2c6592749542e1b083acaa13519c2495507889e082aa82c19f24d152ce0c394b2800b02ec00255038316257aa80c03701b153fe2b894fd8a02153aa7dc351082d53e60b38f04a3b3058c8ec54f78ffe105aa7ac0e9062e0472a79c1df06a153160c594c4a9e3058c54e53a18f520d429cac1a32729492e2c28501096e492a9bac5850a024dd49d054ef98e21ee461750fb82c218440e990faa9db1db47544b098316061c58454eb8ed632da94bc67d252d4aa6332818b255153a60e99336a9cf1adc3ac54e58a161952a71d1c9119953863dc8f08a9bf3b441ae8ec4a3b3198c8ec50fb832643ec9b551e5a3ca1722a6ec10b0b420402401c803108540d6a6e94e129be40d41558e50a9c30a2c150829f1ca9537e14982951cc55376a6e8fcf1c7e0a647df54dda9ba38f41528fc2a9bb0a3c1468e42a9b705340d4503da0ce39bc14c903ca9b30114a6bc6e7047553560c390fb266d534e02384b2a9a31f8456d5205906e481434754cf8326062c55544e389da138c30454c38df21bdc30454c18b0a2462454caf50c2a330a21ac8a9086952fea5f94c2a95b52b434754bfa97e0d84a6041b3831606caa61cf8b29863db2a66c47b1efd532e24785c6923f247c8de50b58e86123c85a54c98cc6199c6544731882e1cc420954c780120a1aa62c187172d530e1ae8f26a9830ddc78a54bf9eca0d9478c54bd857a06daa5dc03f059d52e614286c0919f233c4c352598fc249644c054b7831649fa70ace151b6a045c74c54b58b2a1a4aa47d48f09e54b2e1ee92caa967057c4af549982be5262a58c44d06824aaaa3bc19328ed52be928927ea95b25ec499418180e206ba0bec181001605f24a1c58b017e250aa55c16112bd4df6a108550a6e7112c9be51ff830e074c30881610cca4dcc2e489171242042444b91ff03f152a647d888ca94f436c8e4898508921f849bc54a58c1e4e8247cc84918511d8e42d8762800b02fc05c849311f20012a51c04101ad498618b9260a94302fc70d53d788a64f5a492c7f123cd1d8e3b1892491332264499530386822014a3787e908264c0c42151658e524592a4fc1d32512042449991f6a93b4fac2a8549ba4a206c2a4cc3dd0365525e0538286a92b4f644995493a5322202a48c05926ad523e01e84b2a91b122c32a548b8dce1f3aa44c0f103f1521e03a811ea90b24fc43c811ea443112c91054838cb21a3aa40c10912661642a3fd21721c151f620a8836a8f70c5c074811ea5071f8494154798e121e5aa3bc445244151d639980b3050d48062fa85f3089a4802949c8cd24ae47244c09292a8e7077497a530f86824bd41ca8393029e4c3aa38c6e3008208eaa37c34128db201420b541781d6505c2a7546b81d607e2a34c73d164d46e603891b8a8cf23e445754658ee21dbc36054638dc212baa30c48f02ce251a0edc1db01fa081a86dc1d321b550563b387f12406505441a80e3086e0832a2fc1d303f55176264860892d725ac28f545b8fa651663dc8167085a3c1243dc19324ea1f8443d8980a83b50740fc5457a5d21e0c28f545581d207f2a29c66503a6171c4a38917021e04240fe50f38db243cca28c6b10fa1513ea1b944da21a1a42a25d2290d2151263d187d0a88f066c04754458146035aa21c8051085510630184faa87f06740e6543d897a158aa1dc935271f223c8f4938ea87318c428f54018e7a500428c543783a607baa1ad2290d2550ce30381c8a86319442a0542f896e4d7a9cdc6590c1a160c247939aa85b03e401153a5a74a1722a15c4b10dc2150238ec71d11f550a690b868e929325243a25427869a1eaa9c9c7e127251f6625b87d88dd31ba425954259f3e3ccc12b8f1ea847181c0e65421922224e2a0fc199039950762f3854ca83715c49af5419a1e220b2a0bc63303f1) (ReplayFast.packedGroup 6 0x17fe6d382731b1d0ce628a8d3d061a21442ff839b191a08bc11682190a2a0c0c6c38d3d05120d4c67092192b7e102414182852b7a10cc46d88c306720914af3879b0f560cec3e18c811b010ce612586b30df6008c0a183391afa09cc6bf48518bfe3234323864506fa0ef420b45ff90a217fc30083d307a21024adf4851991a19142ff86870d06180431c837d07160f5442895be991b145469e95c7191a33a412895f099d334f428a8d1f191b323412482470df601646748d4d19af09d466b4ce984d2099caea4c8d860638341de92188a2b1454aeb4c818d0a1a1c646876d1901145634286870a2a49da673c7010491145628a8d250d0a1a241958479020e340c671c2f71a6914566928d070436360c6c38d3d06a61a1432386430d0e0cac3bc851519c6339c6c78d51045a0afc67880b51b4e09dc6748059048e092c04586b3004605ac9c44cf18df608bc3894ce79b06340c1a98d3d1b0e341c28a82ef1a41338e1a98d3d1b0e145434286870ef208846698ce319ce33c413682ef1ad5339e69e86850d0e1de467186fb04960164673826b19e30bbc6b24ce785de336a671cce31b1d145634286870ef20cac14482b3056e0ad428a8d8f1aa2338e136826b1b4e3346afa8ce88a2b3474342868319a23634678871b0d9e00bc11588af10be1d1428685150b5e3622668c6850d0609b41358cd100b2092c37d8cfb1b4a00bc38d86cf045622bc42f87450a1a14542d78da299a31a143418cd119ce00bc38d86cf045622bc42f87450a1a14542d78ce299a73434682826d04d63444afa8cd29a0f360c69e86850d0e58043bc96031a0e344c6b082e71ad9341e68382f505d23422683cd0705de3552b01c2b32c06581468382f708fa3572b02c2f51a1a094c68256039ac2363c1298d50ac03360c69e8d0b1ade355c1308d7705ea0b9c6bd95c31ac5360e3428689020e0cac6924d5b9a3e09646944ce19ae633846ad8d82abff017c12347ab8c8a17fc1a487aaaba33494ae895ff1a221bec124824b07ee0164686827119a557fe13982751a1a334c1fb8d94aba3017c4a682470df60fdc69c82731a51336666c8d5719ba09546a14cd999b2094412d8cd699b333641338d3e9b0f202cae84d759aea361c12c827104e657546ae52198c8e191490c55fdabfa09dc1358d4cabfb33941368cd6abf700e404755f98df6579a706ce0d2bfa57ec6b7825304d657e2afece0d1a86351412c82711a7e57d466b55fb84a209941338d592bea337aafcce0d1aae57d466e55f780b2092aaeac249048e1bec02c8ce49b2b016412342d785ae57526adc2591ab533866b98d8304e209cc6708d952beb016437d824aabe757ccafa8d3f04d2357aafac25d04a23532af9cd431aee095c6ab4d3d8d0a1a1c3bc8d3d17d31a143438be8abe334fc16e8d5097d31dac5f44079821e013403c55efabde2de42228bceabdf112c2238b6aabdb03b40748b70abd70bbc6d055e98da61e7c3de4be98ed22fa2428c2bb105a2142af3c24b002e1b02af2c7f123a9578e12283d0abc30164aefc7010495577634286890252041aaedc39d067557660278242abaf1a1c3418852abab35b416a8d12aba7571c69e42d78d0a1a2416b82dd05c63554684805f0146042aae8c6870d062132ae7c47d2b7f1a1c34495bf08c15736405884cab97049408355c987f20732ae3c6850d0e1de2ae2c74b0d8156f634286870e5e56f2ae1c6850d0e1cbc37a877cab83074c32f81ecab7f191c32295bea9071834a4155bf8682106aadec7010ef956ee4088a52ab731c044a655b7805e0892a70c6850d125382adac6850d120b4c16f8d6d1a265386056805f021538367068d8b1ade09a46a243b38326112494983b29ff70dac1b78ff89c1b38346bb826d1a85383613282731a9937766ee826d04d638326eecffb04ee37721d5c16729c10ea61d585e9075156ce1c985cf0721434601590d0ab63019402f8564ab5f1ca415b918cab5b00bc868495f82be0fa44af55ab8c42496aad4c76d1069569e3b595a58afa153aad1c621039156863d28350aa9b00dc091954c991f16246474c918ae615e46484c8f8afa163c647559f8e461d52acec5630ad604ac2d9559b80ae06e47e15599891e161486144eb89d61b6c01e84b0ab2f053c0558022ab2b184c34a559380be5252ac8c5db0bce1a3c90b81faab1f0694229820cab1b50842a5558b9306261448892290a96176c347540d8ece492c3f0940cab1318740418173038d52b6309858f2959561e7318fcf055e418aac2c03d0db613ac25755838e521b8c15d8758ab033eac7af878d1f4d55fe15c804101bd55f61ee8c6caaf705844a55569aad23fa47dd825f1bbd55a6ab4825304d637baab4ce0504aa407a6f1c9571271375e6eb826904ba09d46e94dd79bae09bc12b8de29baf55a46eb5039a07241147f9828b20c140e681c828d053e3f1a81ccfd7052640e2abcd5791fe639f41509060aaf355e4735829f1c8d55e615582a51fad411e6e68f3504aa3c827e1c039012139568238fc31caa0a5c7214fc3853a3f0a823ce7f1fea0a54823504ba0960a641558fc8a09739741498e48a087002400c817a9d0b001c009817a9cef095c12e8fce9caf39dc72b904b05323a1272bc29b0562395a73bd09720860a7473b5295802a005c94a55778dc608daabac879127d)))) (q (q (ReplayFast.packedGroup 6 0x11be23792cd1031579e3b595dd10c21e52af2c58d0ed657744308d3aabbb1daca7e55d5a59a11ca8f5c00700120402865c61f0b3a47aa861d3eb0a993c2e8658f0b0b86430aae8d4391039573e4a889532406241441994398c5250e2ae5c73d1031572624485bb0c11570e3a08794ab7f03240678022a6cb18740b69364ab7b458c36b8c80ab6b019c26285aaaaff0d1cabb4e6f8bda17ec0e34e1b9cde170c70d5577832e055aa9cc5ed0bf60722a19c5f32865549e0cd8066a137417483385c31dd9424e77f90930b86426a918c5f12461536626080669adb02246c48d6ca99713ec27a86db0965530602a8037011d52f631190e2a93316d4330887ca9230674ae454738ece51be41b928f29f9513e0cd8081038d4f062cf93c0a86f187c2ce8698a823083410585f50c821a629e1c5f10d314e362d086990be217d42b28651040d4e2633094caa6eb086caf3533d843657e28ecc7b923b1231e33488c6a5c7062ca4c52a18c1e53026d0c63d1b4124663078918a46b10fc91a4941843a25026a0c7291a8132462be8c90a4ef1b648aa52738fc249ca7fdc3731ff5217622d946e8b6f197ca1b414b8b6e052a25dc5b710b9121624284ba9a531b9469452438fe247f2900c6f522c54796053957ea34300ec119519787ee4802495c1a5282108a622c94728423084411447a9806224aa3d3c7a70d6e1ac43bb87a9108545ce0cc92689a6b186469a508d871e5362841c61b25c541f61a492429fef0fec0ce95a29fdb1d9ca9c88349b17059c6c54fe1a41207f26ebc5690ace1314a934da78d1a163c49c89570f3136962dc91729b4719546d0c0af2785367e3f492a089c3016c27084c892e314044b8497d8a02199c4be4d618b1614846b094829b2f4d0c31a91e69b27077434487ff0cee19526c7c073276d36360cc81cd24224a726c5c6590c1a513a235c46b08ca119c7a94d798ad616aa4e6c48709121acc355861b1af1270e4e189cd0e8227da6c4c6b30d561c4a6c3c7b923c9270e39e873f1385360e1fe84809b03121c245933c9aff1864336922a9ae7122c35c84890d6616846b94d7d890e122c33785a70a7535ee24384890d661aac30f85a91af31c4c2794d77891e1d0c7434d75890e1af4355861d0ba648ac0ba87d09ae71dd42b14d6f8c0207326a8c7750ad524a66eb8d5112523eec1338dee9adb121c2448d6b8c4613e26b4d5152231359e2f481fa9ac7088472a82ad2095102e20586549a9f1a1c2dd848913df1fa46a749e98ffe19524f3c9e70ae2160c4f449e793de15dc4f34d61920e24e26afc48709123576044862309e935466eb8dfd1fae095480a4d4f833a18226a1c1a507a5350615b87589a7b34f46a08fed06ba42326a0c35706aa3fda69ecfe120fa0da4841450981ea14242b248ff896e19a430b848f02c2171c47f891712164dd269dc58d271934d633685d29a5b02f405f8b7e9a53173c2584c1b800e05e240fc3211835206640c8629103d306e39f879497031a143418689170203c460d4d2583a65792690c693242e07f268fc8a3130e4f12685c6290c6a497a16bc2d71ac635ec1778d0a9a2f0e6436f83910f4a1f3a689cd131a2e359c14f8d409a2f0a3469e4d139ae6350c1498d629a1f344c687829f055a35e2687cd43054e353a681cce50a2933b668b8d9f0b86364a5becd251a5a0a9467644798c8e19145be8479086e106267fc00719ab0024085447996fa348467f847919aa35846814cd599aa33b414c8d2c99ab0b4c6818d292bba33545db827704be34e48cb8d1e88f334d45be84792b7d33fe5be8cff1ad2571caf54cffab9e2df61698d5f1a7656bc39495c7050e48640088b7d1a1e368417a82471ab933a667f82ab1aa12df669d8d5f16fa0b4c3948287001255dc0538ce89a77357c1698d2d1a6a34ec5be8d5b056233b46b2c0a70082341e683828696fb0b4c6b2921916f9359616986870896111490c8c0c99fb0e0c20b4b7d8d0e1a245c3844716f933ce6458cef8eda31fa450c8a119e633bc1568cfc9ac31a1434495ca9abf11f4aeb4d5b9a5a34ec1568d1c9ab30a1c20d4d57843e087420d4d55814e52f21d9c7e1076535366928d2d053e34726a3d1a1067d351614384188f3704bca4845158f36145269fc6af050d25664ac84749a7b0a2c6a34d139b2e35cc1518d469a2334446898d4d04a6357a689c26104da34fa688cd591b16095c6a24d0d8dba08da684c0412aed341e35382369a0b1b74678c041046d33a66768d1d055634b2672c6fb049133863cf833e99bf09a41508bb699bb00441434cdb8dba335e01d82369143228415782ab1b2d33461a08460991b57f46a28cdf04de362a640c6af0eb122866a382b11a9d21464508b2a8f57347468f82531a511e6e3cd8ce504ce35323cdc26919ad17fe1f190fa8a2b350c66e826f1aed0ce619c8d6f1a86094c6ab4339867234fc1328d58867309641288d4485c3016412742d3991a0b4c1be83390d0e1a242ff82d58c8e191420b42d3867214541818d3d05aa35d417082d905a61e6c6ac8d611aaa09ccae18d5e8f370b8467395b485ab34f428a830306721a1c344846105aa34f46ad85148bff11ec23043398a2a0c0c69e833907ee1e6c16ad5d105c60b542ff95bd0e023594125827100b2336a2ffcd8f0bfe09c4668479b9a7a145419c83f71ab5) (q (ReplayFast.packedGroup 6 0x5dde86a80deaeeb48ec2ec861b22815dce37084b2aee30a5c7a051f5a3ea5d54238576f8ed23d7a694c0471a515db62b6875eab2b23a49149594a60b1fa4982576b929e11cabb4c58f0d295d9e3458852aecb174c9c3923aa83712dcaca89331216506aa25d44b11d15d8e33b80d30ea65beabb0c045046555fe0b5957eaebf04dc0a0859f02155d76311817300955d6e3f485bf029e05449a693668ab706743f4845b2eae510c34387ff0b7219d430e8d4f0c1245b437f84c90ab61952bacc34b02fd5d5e10f821b07a95d56471888f25dd5d4e6f18796aea31f2c8c7574f8f5a463aba6c7c1284d11a623284691ea95d2e0788ab6ae9321047c7574781c64412ba2c46b1efd5d0e10f821d08255b862d296e0a5831f2c960574183a65b32b9fc43f24395af60c396bcae7b0d041cb573baa2245b2b9cc44b03f94d9e3f4845b28860f549b3841cae6f12dc2b784d8a5af064c22292d6ae6b1b8436f922a9197064c22288cb25115cce2bc84b72e6303c4430572f807e05eab96c915114607e2b72c45b2dc94c1622d885d06824c14a21572b8e7e3e1a9f8d7252e0e4fc4a1c57258cd65c92b94d64f2acd5c9e8d8838d24715c9621787432e0e5c8e959881cae431a2c42a571f8d5e1d5ab8ec19304015a7639f969d0d195c6e35d8756ae33455c2a157178ed60bfab78c4a50a7910ae21596f09b0f198c6c357158b4a126429e57138f8a0d1292fc65d24bd494e32e9252a803199ca00571188e65c3e93381f0ae1b061c0c98adcaaff077cabf542ba85614f2951c43b03264a8ab85c5a70ebd5c26351895cae0f19a406181f09a0f010405382b91a0d5c16899811ead235a440fe570380fa56fc09e57018d56008ab7fc43f26155bf63e684a30bb15bee281859b0a815be6365822aad3b5a7449a51cd87f24732b7bc28308351a7619f869d04555bd60e98427246921863b58860ade7118c42756f18e7e2062b77c05f02015bb6a9080d8ad1b1464b4688168097127c8c495212a8a012ab75c315241348240fd55d18e7a19ac05f858d03e2224c44b890712f25742a17c56f285d5ba621f80f1062a3f82b73c50127e2146ab72c34110ba104c10e916cadc7126430d917d00fe13d2b70c0d302815b7e4a791eca78719bc2cc93c327094bfe87b916d25fd5b762cc8698adb716a43af56d98c421a62b6bc4ff0a955b568b68654ada7128c6bf56d18c561a42b67c65d0d21563631884b70aee5632430c79710c21542b66c43f062a4a8ab65c6870fd20674a2185570c11466e2e9919b24755b2621f81fcad8f118c42a56c58cce20743188518ad87255c4ba56c18ac21822b5fc1d324695af60e9843f03f55aee1928476a7e702fc9f988c6a70315c49c056b990f22482b5bc19b2c855ad6b538654acd3245c48e9203120e59a441953638fd64d8ab02c4ff2c095ace3f4845b2885430686084ab8dc212aab58d17d0c115abe25e859f29955ab696a82fead5712f42ce861f291e13cc372969710595aa63a08e34ad374504b4d84aead4f201489784190e671ccc28556a5865211dab51c31302395a863b09442a31f18648c7569f8c3e12f42ce84f4a2fb12248be569da3d220622c3c58702415a6e37082c8ad3321c408f548f8b3a12f430f948f21955a5e37086d709e55a56384806921955a4e4728474ad2344cc08e568f8b425442b46c48d0f5a35fab45c5a10ebd361e0b18d8699a3106c6688418ad131f9c42156878f8e48ea880c59f22015a162b980f12bb95a0e2b980f104024facaee56818d5a1afc3e8567f8282156409b567d8082583aa28c6a528a159ee84783751fdd59e635586bd0fa158be352962eac3b400cb0e9090acef1acc35e87ed2b9159d635586b30e2159cea618710ace31acc1254d518d66122435c848b1aa159be35686b50e2559b6a87882cacd7028cb3156698c62146ab33c44518dd599615b875aacc7015408046e980921ba2b30c31b1eb9597e35386af0e2559761c4965b808a08e2b2cc7410f3113c627887168477011411d565781460402b2ac7eb0fca43aab29d4c322c559463d087d10d4a1fb2b27c2470492018c8d544e38dee138ab26c619231e4e1c69a564b8496018c1e7564989ce462425756478ffe11ec20b5645a40649cab21c4c11b49539e35494e68a43087c1a5914c8a3b14743138520ac8311f47b8563f89021144426563d89021154426537789ca4ddab1dc15106fe0d42b1cc151082d58de2aa8654ac6b1b8c11c56338e521d52b18c6d928a21c4ab17c6af0ea958b62f985f5079d58ae35386b70fa158a6b0a9534ac4f0154045561fac3e3de2b12c6a70d6e1f3ab11c6e7057e33c2b10d0911fd609bc703561f9dae06b46e7561d84ca41d2b0dc2c30eb517be2f78654ac331e94b0156178dbe1b842ec56158d521adc3aa558b8a0215c43b6958b106d55562b8955484771b8c11d542d81f204fa07ac0f52859584e1418418ac231d0c2158818ac1f1b9c11c560d8d0a12f46d2560b8ae2244ab04c7d31df915162f98544ac0f09cc13b811e861303a4184811cac0b038c2b553ab897a14222c1c583091e4eac34756038dce1f42b00c5670ad612f42d955fd8dbe200eacf88030ea944be3438805225e1062afcc5b30ac5543e353950eabe308641c845d1905a186c2e85253a602494ca8d55eb8c6a07f2966d189038d) (ReplayFast.packedGroup 6 0x49c07c84f50ebe1234466959719b25ecc464559798b231b463085711e3e3d641338dca919b2fcc5de8bdd17ce2c7c5f686670ae210b4b7385b69193064c22292d71192233448291c9040218ac0e98b5916c6582c5a84ded8d1203dcb2795269a07066c94f83fb0b7202243118b75172e2e8411f8ded1a06593a6f6d4d9024e03e43af8ba5175a15c46f68fb904ce404a4f4c08926ca0cacb708623026e27a4acb83fd2c625f8c056917d2ca60b3c3948755093a58bc8b184f8aca7455c11c86dd09f158c60448623093e56240b985d72c625452acbc9e901120cac0a085a92c7d34860e98d2093d3022419581410b3e16a42b681370b725b8431190830cea5d74b299119038a6074300819b0216565c05789e8aca7487c07193650b720fec11c82cf058e09fc0569173108e008c0cd805f2ca6610c5ee8bed17ea196c77e565399b2594c4945843967e31845e58b9718e61d9c188979583a6112cbca58418112188c27a84f9024e1c4c37d9526a50b0224942583fb03655d6aba811ca397472c8c7583d900a4af428185f90a821564a2155d991622304aec869f067960ee1889010b07307340e480550072565ab80c2192e0208e2c1bc6dd047160d62df85b902fd60cea1983cea59b18740b992ccb06303440a0582f871e596a7fac055011a00240824e439fea390aac9c45d03ba201434396b489b7177c2f384daa92b0774402924127921062967d4952b26068c107508f8c3a4b3a025c61b009541fe4bc881a9fdf3fbc7f1908506d241fa7f7cfef1ff20d5c8474fef86aa0d747f7497b8fe2110c0e98427241211cc2f4897ab05b242c90193dcb057198c21397f2ae9f0564ba755338c3a19cca99923cb05308fc18047258e521c9420c58278e020cacc12d1350022092a062c38b2c1d025e04b80c49f9b3f347f4825d1f65561e1f48ac49feb3fd4ac3829f054239faac3cff51cda0aacac34ff5855a0abc1518e629c873fd47218e3f0562561a721c2a71c853fd67ec8e49054a3fd2c11cf271d8a170c78e5821a3565172c0fc46321bd0ec63f083b090ff057c340416990fe05a2c0ec1992231507648581092839606e32d858b0d2560664a8895b121648a434986950c4e176c2a558178a0215d4076854f25d34c649745815829e05e2c09c44126f160460cc93909b1f164c6c7521d88724872c07c7e910854f762a8854f0bca4f72c06c0fb271a18f432085650c0a081ac05c3fb253d5cb60ff81fd0bce17a431986350aa64a3c41c54578a0215d40758669017e074c0fc972d1136227c482887728ad60260cc820ca057111c11f902aa86b009c362851709aa124a77ed43524e53b7e77d8efd06ee3b7ac03c43d254a490ac02c43b0326074c904493b927607646c6580386524b9ca5a58018e7a3e1a8eec5dd23b95ffe394918caffb0584a6a548ba9160e52bfdd5f703995fe632f8690afef0374943564b87961ac43f2964aafeb069c1e757f382c21a02bc9c1ff03fa177cbc9541792160424a0b5557913e555c48885db0aa15eae32e8692abbb15ccaee4da18ca23682bd1c1df2f55558630697a2a84f1f94a1353898c1e4e22a60c1232981513e311944ea4e3185c93855418b72558200fc01f2a814e8e2b793a2a597062c965487b8cfe21eaa30c60f28c123fe2b988feafe324cc2f1c44b0bc55f9622587692fc95fbe22187671acd5f1638091a8abd7064cbe245e3821257ac2f157ed815a5bbabf5c44b24fa57ae07495eaae5b03acb96854eafd310fc8f657e7a7b25f7a4bdc97b11c15f964998d678212480c41a88370c6a359a6d3c70d1b4d5f8e1659635058d178e90181090896178c9104e438552390abf0c7b908555f7e49986929b3751dc90b869299d333a46cd57dd8e521d5abe0c5cf2f815f6e846823b10595f663ff8418afaf205c1b6881c8a430d3429057d594a201cc5ea57d38b7e16f41a857d187be11d2b84d7090f793fb641b85e51fd95f3e0788c42af7303c4bdc57cd8f5a24c29d8d5a9130a03c49d857cba8421532be4c3e3127931de2c78c76af7f01c4bdf51b98b2a46e2685c44b0ed2342c41a898524524724a8d862b266d5f1e30a818708921f8461e8d0b0c5643e2be2c7e121f15f0e39f881ca4a718549295435a86a2612be0d3b50a855efe1f181b4af7b112cad457bb830e07fa37ec6fd0fd95a8e07496a2a757167c9d557b9887e07fabdbc5f928855ed63e3882ca91b16eca4657a1af422612a45d48b07215ece3ed9642af631bfc3bb57af8a8614fc28185b0af5b1aac35e87d4af570d2cabb55f1843e57c2bd4c08122355e9e2818566af4b1d4c416540f8a7e15042e7940eaf4719642e257a1a4521a5295ec68525795e7e25285d2950b03c4542579d81261c5c494494591e22512bcdc505050d505e0759416acb30c84b2c579981d21daca0bd4170bce1542bcbc5030b2e50f2bcac1fd05fe22f444f527b8d82448493d57938c561a3abc8c501283b03aca0e5557913e042448889332aad5e3e1a58156ab8312dc2bc95c0913322643474e0f9c1e3ffc12a902eae6312dcae0c3112e61513632f944d2b8131de2be8c76af1b17ec0cd9278af17130c3045789885207d2bc3d4c30e255e1630294cb2f07011c27a558b8cb6562aa11c5f328455e060b085c8aeff15e42a5577d81a638cabbdc00d003e05e2bbcc44921f5))) (q (ReplayFast.packedGroup 6 0x44ccb51553b817a54eac48c3d70391515621f9454ae2b1104ac55693a4a25a4ab71d8910ca219042d291b12e2a4ef40a7981501965b8c96358938842362ac48c6510c82169424d80d10a79553e297954eb11f15643bc588d908a432c3bc51498dce104c1c29148af2b03a4bca581d83326072bc3c6dd2f0d60be373982ea5d3087c10d83ca9d872c8c2258447160647e458a4e0f83ba201422e8418844308847dc82631c1d0886110826f1c1d3afe28092e90a9936de7618ebf09aa36dab44c24919ce5a22c22c769308a5cfac45c673093214eac44d7d30ca9621e225927d082a517ac42c30f3051620e188876b06014ca69948690b1030d04226931108260e4cc3fd13d0901483690691f6b0fb043c0d8587b9e620ba47ca58798b5e48e42d8587783a64a8ac3ac0a501b161ce10f821d0839146628c877f09ad61c60ce83d3039a0724c37c0592bf521860768860b0db0c5c5394a4986360c84524586b8ed6310ac34d865171d619e0578104b0cb2ec43dc8ba6b0c738940878dc093df1a1c4f758618e1a29e2894c19b2251617e3dc8bf2af630a747df571f8d4a5c7abc6d625276958de6448c830f7230c2872c6090e565ec2855c1972f1908161029636a14b185c0d944df89be1c5a850d0a521ca42843bf90a2a14b4294855878b215d59ee8db930c9dbf09ac12f8fb4925b3b7c496967a9fbb0ddc7ee507b86c23fba7efd07b06b60dc47ef507b9fca0d9483d585d889a434a040c081010e584e011916d2c25616e21083d923894c36332930c928b19dc3a990fc8d8f00a436384d50b8612544a2870eab5b1b3c15795aca7ab1db407693d510616166485920326be17944185857833a0f3ab6ec66f2db95f0e335842f2f8561562c48692b0a700e40bf43db87b64b5a3a1c7431cfd614601d808ab09f1bd43ba86a70e2561360bf81cab0971fc48f752b787b24adab22d6451265512ea258472b09310fcc23c1d3084e4822c22cd6711c147ce21387f123e5610e6d18842b03b1884c0e9808b0831f8421e91f4b0730194125581db0720822c06c8eb24395aee1f296baaf6760b449957918ed2359abaec19b010244628f9c3e123e55d160788eb6a663110c6b39330ac834624bb255258cda4624b264d47819a0354011446bb01e1fa4adc83d488d35d1423584691edd1a867b786a11ea60a3415382a51a8d1a863508f17055a0a4c1558d479ef23cfc6aa8e288d43351c714829905623cfc7bc95af1d361a84b204d47808208dc35386e31ef20a6c1588f3f292e38a2350c2eb05e23cfc89e8f2c8d371a6c3508d4704554566b0b85d9247614dc30d940a86e745647688f8b06e63dba8acd1591d9e0db476c515986d60de47be50858da2170c8bd91590f7d3fe609980dc8d3b22e489c88c30d391c7e38f82809fc7093412780630c113a6674c8f5f2a4a3aa274cce9905c60bd47954e999d320b7474a4ef981ae02941034ef7802200240474edd9dba3b2c76282511d8d3b7676e8f1903d2387a76ec37b03d238941288e2086f73d541288f2e86c73b741b1837b06ee0d7477c4edd9dba3bdc7fc83671fbd3bde1af83791fc53b7676e8ee106c23b8a1bdc3631dee0d94782436386f60dd41b19084a0970044004808a9cab395482582b1053638f2276c4ed0e2d0cf63cf833cabb30e7caec554daa9e553427a41b387c206ca946c6172519592694795a8ac8f1124a064d8d8e7a0c54af341d9833207346c6812b03b2081a2f0c73d0a0219ac3b387f10cfe12dc9259405121a178448291e910fa147c0f3881cab23242c08481d32f21534e2d0980ca18703c421f81fd2b22430aa39c19b01ee081a9dec0890c4619cc24c91b10b4a5d7427a816d22fa032c9de54478392511c0e2544f838a59243af542d8ae651ca8bcc4bf09f1036e00e800f01b5420e372940a93d30e1c86948cd8026006408245158012420a16bc9e9119a35b41fe851505ae0cac23d97b308260a0c66a942d019e45b4b238417100a213266ac007002605fca2749e9919a35b41fd83fd0a2a0b5c044832b2dc2188c8bc8cd5289e071c0cb83510d521ac44f484b3001250b266ac08906560b5c28a88cd07fa35b48bc81410b3e04dc8b983fb2dc2188c0a890d30d521ac438994d309f2130466a817eaf6702242d4912d02824aac8bcc0cf22f20224311944f038e065cadf575f859e5b9eb179162919b0cac0449119032e14540cd8d6d2b7e04dcc0e81c505ae5b84baf8009015602b40bf82c705960e0c1179773119a58bc411841aac631d9cc16560b908e2d9a5a7c6590cb6197c5a754f98f7253e2acbc1d3274e1a4aa16c08922e65d7a841c0ad2fc537b65bb873d16dd340e0e9947e93d302243899514919b02243898d6885af0b5c28ac0890656086410d86b50d5a1c4c49489b685af35b404493650b720cacb70862313d2033c06495bf22fa513c0cd929f07f6145484186753082447487e82bd119a017c16b48cd83364a7c1fd944f02ea02249b285b90c46536409384fb22c61ac4a6183510c8e591a16bd64f19ce0b5a464c59f28591456311808926ca27a4adf944f02ea033c064917d2ca60cacb70819b253e0feca27817502b202dc2dc80890c4637b468188c919ce017cb278249220218e434186fb28a248ac28a848d119923260cd929f07ae513c0ba8159016e022431194d901c6) (q (ReplayFast.packedGroup 6 0x4b84607832901ba305405f990094b7296cc7f8c16964f18d44634a57905e627c8964a2f982263c45179905225a19c4bc28b82945f30446078a2f0ce22114a1b8a5d32063082517cc1131e24b8452b8c0f164e296c51784270eb66002593d2e1320a295c06e8c0f170a2cb461580bf164d2e165958c0f017e2c9c96f8b84964f109c7154a57981e2c9c52b8c17084e0ca4c83c3311ea964169708c15181e64143389906b21310ec0c99846b20f303c970875b1656309c696c4273001307e6968c1eb20b1884a1b912d0d3215b460e8a5916563afe075832928ae179c75f53dd88864f72bc2d2df109d4bdeb6d92e10c4216a497b808908fe0734bc281c4a7bb1d9c9ee80eb2e5963c660898f11589640e194877906621dac7af58fba54a20d2c78d2e131f663c489680dd182a2cac52c8c0f017e0ca4c80c3311c4963c6c7d867131e2309a922c03f248a05eac7fc58d264563c659592e10ce21d6cc7880dd182a1cf4c7f58f1a5c2305434b8b2b181e4b84338875b0cda1cf47d08573183a534c5c198f1184563f62219622b1f730444258c2731fa2cacc7d884918521cf442592e10eb6640cc8094d31839640e39e884b25c21d6c42485470ae61d9cc8085a90ef24322c80c0dd31ff4a1c52c58fda5c23052c7dcb2b158a23e44258b83184e63e63f898f7830e621ac40c1d3249e30143ad8d2d8e7a5fda5bfc10d01ba2e146968b7f0eb61cf471a549d87ee62029d1c7e1088e4e8aa35c4b70ece03aca4e946ab1eb0f9c0b19300b1e7167460f526f8c2e49bac78c43f305563be21f9622b1db12b49dc81c4a9af5514a6b58218cca4b4a8add15b30414aa61f092a8ad73058403993892d7255cabfbc10d2fed5a460e980e92d21073e0e7841c93d31e944f458eb9e6a09b478758e999b6372ac73d225036163960c597c8b1c737146ca8f2ca5233d8c9488f6ea7df00e49f7555981124a7cbae81c5032e556244cc65f03a62262c6ed22524fd5a4618b80bf2d215ff622a83d2a63301cc25b80ed0af6047c98c8550afe7407c134900caf7f3b7c6f4577183f224ccb4cc5df0d1d12b602384acac47074c30897fcabb71854a71c18b2f7d21fe335842d10fd4dde96b94e328ed489eb448f30a2f70924aff82470d66001c88f491980ee058448c508580e2489a7fcd4172d313cf6ab893f704653ca633297f29c47074ca6a496386261db4c0b47bf8e464ed2000c7372ee20004c6d40038a5e4dda000c00300020a6c144913b1f0114460bf8179067b1874915433584c63cb2001c7372ee2636c14e804100020a6c1488f55051208cc68296231f0a000c7688f8b06a60a2419a80330e7e4212001c29b05223d54b118f8b051201046828f8504660d4c1c483831ede3d94001833589961354c6e8dc680071e7c14d82911eaa1b3414480031b8e04bc39f83350f7a11f44ae8f7f1182576a001c6cd005a388c47a89610e7e1ef2000d7710e6e0a24788917b0996638c7a280011e7e0a747a08041054e3cec3df823307123b22000c7372ee23c448bd84cb31c63d1436698e51e9e0a2414e8f4100823414153836d102208dc1198f491e761a943df8ec907063cf43cf87bd12ba258c45888c111ee000c794851109260004016833d1b7e0e6c17045118e6e638c7a28289053a3d041538f3b0a1a14447fc8f468f7f00cc3df58e585121b9c11b80410539638ebb88f112bb30a2489d4145828a57628bdd7711e221cdc144917b1e92341414e517bb1c636fcbb88f11051244ec7a284d522f6011411983891e7e09dc5ea517bb1c636fcbb88f11051244ec7a284d5005a639439b8ec9053a1efe89d8f450d9a0104b1182331e9e0d4c2e1917b11ea25847a088110f7d638ec7198e59e760a9c7a058e3aee23c44144803b0e6e0a74c6ec12f31b9638602b81bd0115637e00880d6b1bb3bdc06b4ce1828a3382711c74109250a7614e8e2b1c460a6c71a58db9e223c8c14d8f18b1b3170c7cc58d7b1ae5dc61569770b1af3d2c1498f86b1ab00f4a3158d3b1a63c441558f40b1a70a6414a8f18b19f633c05e80c116a163467a482991f090a7614e8f4b05323e1a14ec2b1053a3d02c67ca7d018628dac66c28f1e81632e715828d1c456326c6482a9053a3ceac64cf4b051e3d72be8ce251c6a0a44711432386465f42c63c8e52656494426d928caed7074c213865f2ed5631689d85d6b187110c6b353dd9146261c44f891101d61d9c9ee58c1b1365fae20a927ca8cf25fc44d97ea892b1b5424a9467042162fe89495fab16b260c41a5547b16a4e229fbc0492a8d194e495865327ed43ee21d83e121f562f69ca8608b1770fec3f483d2b173178c438947aaf6712dc2bd8550a73b1db49ce5595af66520a13cc23f04f120ceaca84748ffb074c90484730bd223844719203111e4bbc41943458ffa0d12c5bc1610b8d01360268189036162d648b890b285d43e60c381d3088643e2c59d28108ba2014303984304154d169a2881cb1630cac24057818cca5e02975d2eb035d62be2138476b15b1f043ff90d3082d215e05c885711de125ac55c037011a62a600880d8a7eb04249fa58a78cde166429e58a58cca05840f653bb8af64eeac51c6750ca962862318852b13f19c4427589d8c420ff40ba95250389626e0749738b133104c20c81df2b41625e186846cb12b55d434956a3a8aa) (ReplayFast.packedGroup 6 0x522a0f1d42f121a241433485010cfa123caa3949903c6146a4a3cd7d3256251a4c4c9911311490e0e981fca41b10f42139243130e23ac911520b80023d7283bc0c11d11413ea5788e4a0671854c80920b2aa13afec1697de9d4315c432d85dd0bca1a3ca10935e9b6f022488d4d7ba42e5eaa605c7e127d127e640692ee939703c4b9c4891816e038c03481388efb1c3498d45bb8852362a232c935111e52ac23292d285a305840d94103891616ec3be88911356364c5078103133a19ac4fc91f913ba0b440699543128e281c2be8efd1426215422e926b2885251e243848b0b4e19bc29e42d1912226ac081877d128e007435c82871396005c35991f9049e122c2dd8d930d5600043ab8f4b1e6e0b9c1688ea7024a3d724a3c103112226ac00e86b9050e272c00b86b323f2093c24585bb0efa364c50789f9090e1aac3ab95430ed61cfc185853f2066413c83b85a5025a0b9c09a89eb2cea36da448c99d181626540c3877d0206121c007848b0042074c6bd8a070b4e496c337970b25c2182c29e8a0102f627ac05b8161128e629476a889109a6526a6dac65f1b6a34b26bdcc0b132a197c6bd8db5821224cca8d4d7b9816265469689f89adb4d2c49a49e78e1a3e9a3bec77d13ce281c3418621181626ac0cc91f925be59da605c9f91af61ae400e86b3002e07dc08587773249279e00e801713f2040c4fa877d1816042c4f3868b1af63a8c6b685aa981745cc96f89e3142647e460589dc9af7038c078981113551df64fc89f50a02040c4ca877d140e15c44ce9349126604244858d2d135647e44ee95a701c6545c227845d13c6302c5094d2d830e074ca4448ff884e0f8421c920c8efb26744ca89f50efa278c6bd857313d623fc500991f1092283c2f08a128efb26544fa86b90d5635ec4f588ff1402647c50787551a59040e4fc800f003a26343be8995133a3a844f18581020627d406c8ebf017e26ac8fc89dd07c21014714410393f21df49d38ea113c626344ca899d001e007400b866f25c227ac046807328ae26ac0818db4a8af122c2dd91f91b2652344ee8a0f100a47cc5094ea1802e007408289f9131a4e9ca76941713563a844248a129d4320bc4ce81d30efa26540c3898d274e27e435c86b30ee61604a2b876728d63b0475089f4a9db038c07589ab282f0774a8353a7931a27e4076801d002e04149d389ab13f2550ca8b8ea908ba505a9d3c98d0efa265450389f90afe03ac0c3899d03a64e9c9a4477d93f264b43be89ab140e267432f898d0afe03acacb898d133a3aac3b0819313ba5acca0bc76d14253aae32f81d30afe03acaab94172ee11df64c6992d1356005c00e81030ef93a862d189ea8efb27e407586b90d663a84509877d29d93a8631084870d7a16ec24486ab108a27bc4ce8a0f31b627740e9866b14021f3c22292891d423aac74f889b0b86114444781ef084e278ac96c01d002e0414c084db581d636d2969c65f25a564ae0698756b253186c4d8c675090e003c01089b10ba5649e74a8e9705d23aa2c92c76b1d51648e0cc929ea837188c4f749b1936248aa28cc57d290624dc9958935120a196430984b70a02123c28c941ab2431c3426b591f890e003c0108d351afe26c63e58178932326c44c8591d8ce635d2c8dc5bb091218744f759199a6a42346bf49b180e601c44d845838c1a160a72ac6130aee22626b1cd631ca93f767f799171fba3f7ac8bcfef06da3f7aa14d42928bd64563ff948cb22718442118d86b22318742e9548d8d120774a4658db8cda35d2609c61d1825635ec6b98daa05308fc81449658c1e1ee44b24d25889634926afc8270ea9279e2b68d5f13cd504e0e9941328bd192e32586450c11643eaba868eb21b19d491557378fd2214a99fd1190c464cfa4bec4b7091e25f2a1dc42d23ee057ca1d452f8a5e0362a4ac389219e0b1a088c1111b514c1e25b848f0a025cdc983854ca55b0ff40ba92ac98430f740af8ece8e631cc414386b706a1271e4e38bb7073608fc227917b1e622edc8b9844f0736271c8bd990d047e308479650198f4e0d42610c44f1842545c9359494984311fc2238bb7089e0e6c4e3917b047e545c07d8c210ed61de41889018b21b0f8c56257c983165f2492b898124e5642e1889014b20b19dc95e59039fda3092c80c3e1243956562be87672b2963fe18a98faab171f84223958ab1e7239490e570983165c22c78c7e11851627e0c1820cb1031634b48570980e6185c1f0958fad2606d2990c76726414f769019812a60713ec27b849b22f944368a3918901153fe61299056868b1f0c1a24fed984e212c4284c2baf0262dc3689708983f1de47d14c19ab1e56e43294c17817e606c88681ea982705d42eb4c1187f650fa605c7e12e292e161a09311079e2dfe3f597fa94bb11449814a5b8b024f7252bd20312161d9c2c08fec945f63c46088a2f16564b8497b80dd10961d6c52b8a5b14ba212460c4a5d817e38d4424873d1855296e4248a5c94af4bdc52c92e11096295c8b98b7e94af4b8497b80dd109618840e98a5707f606747fb81cd176e05640348c0b170a1674a1b8a5b0c7618f432b87f1269a50f43ed8761106225fc44781ef085a52c45fe4c0b81d61d9c19385811ff12e163ad8c1f1825295e97098811816305c52d819328ae63ca517cc11145e2cac52b8a5914ae))))) (q (q (q (ReplayFast.packedGroup 6 0xb3c16386df0e52357acbfc3fd01253a4674e81e91d2165f604181c4af53066cbd457af8ea619dcbd75057a0ae09ac1388fd6a0af415c1338fe8a937061c8fb93a9289a24dc087949aad3303b49ce53e182ce17229b7c62326c14d162c6873d26894cbe281932e8feb16249b7471d8fea1c7440e51e18b86205a81dc87110ee042449c969903f13f669f492f10f212426402841c80db0a447ec903b052a39b2013c1eb03de06bc01381d703aa01c403691e091e702fc44a890927c2231a3a2c66b0b1a02fc39e9345118d1b36366996b11e61d129c8c1992722364c283810500aa507ab87d70f08d965ee63690e118cd65e60be8e6707256326143947503c219527a8cf511ece119c7b257d1b1925f42cbbcf0f1e360e9c78a5973b2e665928d2d0d5234965d68978286b2e70fac1ef8ada8af716545e9857b17c95a1e33a9686b12f0f94c4b5971a58e46c29c7c66b271d63ce6bf92ed231d4ff61f081b324a263ca888d1112711136630b932b24a24ff426c546d88ba51b2cb7c0550ab204accb4596d870a583acb5c6cd0062124acb4c0ad0209659e7ac8dcb022e38c2cb2cabb17a20f845e544b3800e12ca640c6a51901658e33b8540b2c319cc95e595f8ce250dabc7d16d21ee5e3acaec6dd0e254d163198635268a147acadc7cd247522a6454860d0c222beacacc2e51e5d655e3bf8f84b2ab557478c59538c3254bac5dd8bb0e2d4fb600393eca10b057c1f49084b2a3034c2a0594f8e2e1e0a9a1c60d26854f4600493d0b29b0674ca5d15b07a94d66a399358b29346ac1ea4ebb81da3aeaca3c1632a19361e3088d86b28b1b6c36c922ab2870f7463859418fa658dc782593f8016023ac05c19d301540be8179222abab575440e593d8ff62152c9dc619233564e61f283e7157564de8ab922ab26b1ee4633593389961252999c66b0fde18fc44791e903de4ccc40d53e58b32140c9f2935ab2630db41b58930b25f0fe40e5592d90165bcac26c5bd0b726132c95c399104e345ac26c8270f9d5dce0f484308d3b3f345db469b8e461b7c413875685031a6c34e82808bdb16e42df85fb0bda613201ec03d2ee562ee36d84f4b16f1ee46114fc98e461dda72ece85049539261368bbc8bdf17b42f7429185220a84154828f1f910a461488e4905163972148c291054638f2c1fd141305e48aa3fec4210ff95a461178392a537074c3f898c0a3330fac5de4ffb8d4a1a9c3ba4fef802e00740804fdf8c1e4a6a496c42703a63f822aec6850bee157432a440d925a10347fd8ee106e23c127eecfdd1fbe3fba24fcb37093e30ec5319691171d41ee009801902013f7683d8fdc9dc71dd48d49198881b24b47fd836906da3b8a205c40d081546063f291809ccf05440bd4e1b9c36399abf9c6a70d4a193c2818777301d51b60ee946c950b03a4542579f88866112af2c48f1d0d522e190948a886b10d4115451581461452acbc65f2b2d3fe618b95e4806b00d47fc4079804e01e26bec60d1af9125601a8494abd30674c5d55258c2262da8b2c6192a490d961b295e8919301fc46445838cb6160a24bc6d5092d338615d916486cf0d9c67057998e4648caaa7c1272a9d59ae091966aaf031844bc05445900e51126a8cd51020535ce6b98102a71b03ec9c64da18c923682badc03b0189341615f8d049a130b14684473381661cca6c0cd81020525364a686af23194536974914c8ba319d42e8414d829a5d6ab53c63d2d4d5aae33896aa800b120c002540f8cea503abb4c5812f314d9e4029366ad97116cb6555e78ae6579aaf2c0ed2bc9358632d8d60acb31634b2c512f83c244baa52c66129495d363099768ae47185498054458fca5d3224bc035092d4a3e418928f2f6550a63cb8de32905509e32f9428a7e7162cc1f49758cd225d431986312e46231a4bac669017e147c9f989070c6a25d440e52a383a654ea315c329254611d4315902f91d248a4a5a501f833256240795013806e51127ffc807284d3fe636a950904213f56022838904653ee6420988e9bf33fa41318fb2893f30ec2c68a628937127c24d86789bdf19ccbcf477b8ef637bc7ea825d1ffd37be12b825120dd1dee817901304d23ee212cc2591bf21dec13982711bdd37e612c8de7201a09d480f425984b237e412d825d1c0937e612c8df904c6415a12cc25904c2097c6fe4fcdafe63fe47e6825904c23f5abf9d92b2fe609941369014b2573ecc7d882731f753fe612882571ff1560634486550bf60822573ca1f14461634573511f843a002400e80ad223d434636790d08f075604c9587830f0e3e92c95cf5d0efe3d6ac92c5d70cf1021e3118087038d647e2a0991f0b61293652585731499647e24d8542965f2c4c11f8b2eafbf3e4c7ca87811f1d4d3e354934e9a43197c69057c1a502181c9205771889e5ce607d9516ad931104c255679863a59d62128472aaa305fc011819b12d1550e33280bb02ca07b2a83c0f12d914ec622593b0a9db197ca1d54af8ce65f024a3c6b90d56251aa4cc7cf0fa234d41c68480a18714042b890c2a91702f408e54899a6a0e346bf546ba4560e3c2e9545787060e142ec53a782f217629d2ce43176d4d7e707884ca697121c24484f3025613e298dc487001e00840bc96790bad35f60b093a4932319d4c8a490d8eda110441b467d92661a3a28dc34107ee) (q (ReplayFast.packedGroup 6 0xbd4c9342f390021e84421411380360adc16182c1109211f405582d308fe0cac1cc839302a200e410f94430be617e4301883b0fd2593c707952d083244bc32896630ad6040c0dc811302ea02042d8942b14ea3e3c1798f32822702ac15b82c10fd211fc16182d30bf217ccb27839307320cac2d68e6730f2206c7108e9502263cca40dc2f51d3e0b9474b41b99e9a3ce41738ea880af46acafb401b856e0b0423e80ab05a611fc195883f107a206c00d8399038206e402b91290c1257ec25f934d1f91015e3268418803702ac195847f05a60b0415b881b08fa1c8c41e883f108e57f436f984d11ee006c02b910514960704c5f4a4b9a2e18743398a4a80af1ddc02b86b10f9e1874339817514974624a2348f788fa0cac23f80ab05a60b0415b881b107a23dc00dc019003600740408ef691ef211c424885e90371c8c41f8847109211f4049904b103657f436f8057220a217e9af966280af040c3bb86b10d6a12fc3e7997100ae369240dd04b01260e641c981510072087c8be808b00ae369474247a983ba106238dcffb22aa1de47fd948e8b9b1dacc0b45ad865629421b5c5950b262f4a1b4c1932d050d861aa83610a220dcc00595a086c30d54c2e89e90d52596c5f2435b8ed24bc21aac36106aa3d941b5836906da3c54c178f6c86ab0d5c1ad835506b23e2c78c982f1da10d867b78f6325220d7c1b08ecf305e3df2055c47d01550dae7b18f6506d63b32288c3732c1e0dba24bc6b122d102ae0558bbc86eb104c9d08418815711fc055819f23f20dd415984132b4214421bac0ab23f25d0c8bd81dd236a067c23f832b331a2f941b795a128124aaca368417056e0ad4cc0864f06ea45c47618543092e65dc1ee8f6f06ba3d8a24bca47017e2f12055c47f0b5a1c6c288885f06de02ac2e688290fa502ae23f85ad0a221c6c42f836f223a0544cc687ad06560a2405582b7056a0a0c208840f06ea1ea4b77881b092e292c47b8a3b017e2c0a47bc0e911ee28b2525ce9d06d23a6a47bc0bf14a1125ecc68b1916de125c2258bdf108e2f8240dcf1d1e463a4c28b8a4b01d22dba3d4c36f02b21ea468d8d1d1e1e195439982f105e63a4c2af8f248f53206c1b48f811f0e084428b88ad16322dbc01a88f703a647443d4481b9ee63de47968517149600d417882f30b263a6c7bd92a71ee90dd67148e1f06d238aa055c5ad08fe1c6c42f998d06ea3b5478880ab05ca3c3a055c47f0b5a1c6c42f998d06ea3b5478880ab05d63a4a055c47f0b5a1c6c42f851106565bbc055881b08313b561b48f3f05da0b947bd8f2d2b720bac74d43759e820bb47c482e51e5e56e41758e9c86df0dd47b78f1906de3b421baced51e2e0dd47674ed586d20dac762485f8a221e9419582b3305e65b4373952d229247ac42587ff0faa1064aa2804b0ca217c42d9856514ea3e0c7ba836b1da914461b98be502a20acc8ab80452a5a144238dc47f0e362f9415f82c10566455c42f952d27f610625f2d25d17ca0ddc1b68f1697cb3df41b48f26949f19dcbd2471b8b5a1e9438d840f1ed2580c5f2847f0e3619042d687a51ed2580ccc681552b4219440e8832b016e0b0c06a918b10921f4c3e884a30a7615b458f8a4f0cbe19ac5f74a4f9dc6224c4478877126a1a4c52794f516e5462e32881d10c821eb43eb8ec3085a19ac7b78f1903e20dbc44988971da221dc4bc9171302a05fc8de853b033a18740e68a5516f215b4034947a9ed316b438d840f03a211fc19588471096209c42f998d059a3b0c37280b70cbe3b8c44789350d2616545284ee383da07c41b583751e2d217e3288641057e5c6238dc71b05665f648a4471b8b5a1e94195881b08320adc15a871b0d0e211c42487d30fa216e433984a30caa4af429f97f313d254a238dc81b08320ad415b847f331a14342d6832b051257bc761834b092e1f5c42588290dca1c6c7718d271c523de495e95ad0d9e1de44578f7b10be462a38dc50d0512346c70f8f231e324af40f487791d8a3c948b8871b2f5e3c7426586cc9dc71eb4144836f06d23b4449891712f5e64cc7c04497885a3dbc78c8e2b1f0e0dbcad6802f0d9e3b44456917111ee3e0424984970c1e365a40dc47f331a16b43d287ad0fde208440284111d861f5c2168f6f1e320dbc5f2866b103602dc4bb889503d52f96a9a82cc8faf2ddc2258bf68dcb2dcc2258bf08b5b11fc9558413331e0adc15982b529be52fc2d68be52bde592c69e84170c9e20842a186e51a5212643eb4d3d8ca2077c8b8854297cb4aac4238805233e4aec20b45ad88260acca5f94df02b20a0c23f998f0656664c20b81d10b5a211c4249451149a0f2ccc28bdd330e606c49a888f257e2c7a526c24904961fa4bfa45ad865611fc20982b30506664c20b8651297e537c88e82b5331e57bcb2583cb25865bbc5f2856b149a212c3e994510fa218643af95f70b5a1b6427c4be58e023b8a526cd3d2c0216bc7b48a4d0b2a2fc43b68be4b32752fca6f911d331e2014af783cb25865bbccc94f699e3e3dd41ab8f68b32720843279449109a1f4ca2886d91ff618643af95f70ad613e42d659918d5208e2cc7cf7f1ee20d547b3598d9efe3dc4cc5c3691e3566262258bf4b30f28ec2228a46b30b2dcc2228bc8a5e34bc469d598397de2af45298bcd164218542ca8898b3032ac42238abe9abf) (ReplayFast.packedGroup 6 0x3e3a00dcf71090209b400d45358d961144402847f1eae09a43878bbd0dde5274913402f901e11446988847100a1a1c613875b0a1a20f478d88150e523554c64875724664ed471686730a6214d43618f911f2e00bcc5b8f8f1f1a5be42689508902b114441e8f1b108e203c3ad850d1e86205439197990d361d5c7c886a50dc21ddc7c688691e62095c01a84d11f1e0b9c2ac8e9e90d3114440788052d12527443483b7082521a67cb8f7106e22ff240ac451100a205241ec451108e20143718ce10eae3d0c3918815ad663e541749226901f211c228880f1f262054670881508a2203c7c98f431a1238b414c8f7e902b114478d881510773d0c1498f7e902b114478d880f1f26355471682ab1efd203e228880f1e360ab47bf480f88a200041448f7f05623594716479b8b2a3482375c6fb2bee1baa2d6c4552bd10fd612f811e87df03a404f43b3876663ac79643b387663ddc1298f208767095c1308f168747411c12b82631b750e7e7b78dc704ee3e121c3c07107c6638a172c1870c2a509a063c76917e9027e2ca948521b101e61728079013e2fd422591f916e902ae2ca957521b1027e5e5844717e901e603c81ab0b5a0b9423e80ab05a60d4c23f832b0512118c7bf8f711a62027c15b82b3056a3e4c78d8e2d2b5a22ac46b88dd08665dcc4088ed31f2e0fbc1c3839b1ece0e7c798964f048e172c742409f9ee23dfc0d583531e86104c1a0809f1c5a0ecc6e48d951e62031cb1383a2818f3d0c7168099051208b401c80c705990ece08781191d3e3e3caff988f30f5027e6998d2f03560a2405b82bf05863c6c7c986cf044e229445588b70766237438f8dc9086610c40eb809f035a205440794a903d90ece01b879b2c4e3cc41d1c2e71d3d031e1a98e2d1e3656dc456886f005e3dfc769839903d21b7c4138b23018e1da4286959f1f2901e623e80ab06a611fc144846300f20b0416183a31ee23c6c71695b71156235c1fa43a385ca11f4055847f10760e8c121d197076501e6172847d015611fc195807910760e8c1218623076706745c243a3957e112c8fc8aa2848711f40ce9197262261c438197fa80f30cac23e82e500f2118c055835308fe3dc41f688d111a6229c7c982430ada1e2cbef984f1f21090e1d18f8f07663e541218a5087670ecc3bf8f9109e21bae0ce91190e2d090e144988f1d3e090c79895e11b92043c8688e2d057e3c6a121c8b105ce014c12143a391622f3c52387691f2a339c79883a31f1e623c74f80e705ce090e1218f43074b1bac8d443a38b1a16542c98bc517924b845e1407985ca11f41cd883b1f2620f423f847d05ca0e6c41d8f7101560d4c14483a307660e942098f6705660ad41cf8f1b1c5a3cc436782271b2a57fc4568dc91d3e21a403c43b38ed22afa1d2c0ab08fa3dfc172847f0656118c19b8d3107360b4c1d28f312c9e57fc67286231d3e3e4438c83b301d229521d2c35305120ba417a8f431d3e0acc1418f1b2cc61b3c11381c511560e1c46e91751f2d0e8e23f847d05ca0e6c41d8f7106563e546738f3107460e9447b8989145a2954a3e8a3a93133e543bc8989130a20dc5bc80e91d3e4a9c7c7858d0b2a164c5f08bf125c22f624c4d229239251dc4c48b730b2a606cba68f8f16de165c5b6498990961884b6e8dec91ef0b942d68abf154649cc42fc415244120f623e82e5073620ec18191730b5a2afc939876913063e5445e87792a2e038cc4782ff1f1e09fc2ca85932a5a2ae4a1b8ab2907766048b995ee9037038c400c27f05fd0dae1b583ca8e974c44b59834106d71c0452642e585ca16b442480ab17da2aec86c893302120dac5ba818701d251dc0fc8bcb0af7074442e436b85ca2aec2d6884917da436449c8957127e21e42ca89bb136e211c23e80ab06560c0c0cf926b2886545c9af926928da1d84071805d32d20a0c1a487971b1e047c011855928ca1c245ea8069094213da089c7e9034a044c1e942e5908e2124055832b17da29445f985952f5624cc08482e522e62dd2172d47725a22f2a089c6532b72083200dc84908fa02ac23f832b06061cdc160801b02260e64172942302ea2fb45288beb0b2a438449c89572d421e52172c47f01560b040898399056e21242d6815917da2aec30a8e0f16ea526c58f411380360adc423884908fa02ac23f832b0dbe044cacf836b0b5a104c10f87a5070e1f3c8d88e0f0682339c172898928ca57b408395290af63a8a172cdc91b7e0b946de436b86d60712089c6df0036211c23e80ab08fe0bcc3e781130b6305d40e2411388fe02ac23e88471092006c2d882b705860cac2d6811306d70e1c209411390021b7c17987cf0f5a57c44028e0f288654b420c85f30c0e180c3f381d10ba6458c243848d0d821d2c40d8113009613ec8b6856d00ce038c1b58b7503f2061c0c98ab086d7226c084890523d224ccbd5940117b5044e25785b306d647ac089481bb3062dda400c6df05e61f3c97487e90796603c1e995fd070e18fc2fa86052362174c38b8487249116c6b5988052d11044e6e58e31021e3a8a00dc84708fa02ac195801b02261b7c17987cf0b62086c6ca95f700b24ce4359962f0126412ccb845b1908e044c36f847d00360bcc3e782b7015611fc19585b1100205d4a1994429003211c424904b10bd16c60dc85b11e620bdc74a45b18372))) (q (ReplayFast.packedGroup 6 0x102c5fa86830c3216e4b27875f0b4221243bc876903711f169c387171092212c33686190b721a0c3ad8e670f8a1f34a4c964f1aca102e399840a9ccf1c5c30c85b90d065144b288fe30ee724a45de4099adb65c2cb268e6110d619b44248d730ebe168442585b90d06399c3b98ea92c560262754d6db2e165934730838d1d47113424047738ebe168442486a50d4e1dcc73087cd2db65c2cb26886b27a205e400994dd04963a62733c45301e5398630c875f0b422124336970b2db663cc35286a70ee65cd4b6d994e97f74504a354099a89202625fccbf91802309c4878bfa90d75b6cb8581d9313a30ecb6d884b2e1621243af85a103b26274628856d189e243c62144cf82e665f20ecc1d92db65c2c267875f0b4215b44248cbf1962140439e8ca3096e2fd4386939883b3133cb6d884b2e160d4c733866d1cc221246b9875f0b42186443581d91d4632646538ba50cce1cf440b8c6107f63fdc608983f026a13c45f3870d2c39205e3f887e1032611248fd897f130247a492b8817103a5f5ca854ea38c321d7c4248d732db6212cb8583531cce21ac0ec84cf0fe215b44878c93174212dc754486b9d465c2cb6d875f0ada133c4878c93096e21ac3f891f917423aa622580f127393a8e43584cf2e1619b4b6d884b06a639843af85a11092329c39e8769089a47e45d28779089642fa435c7690ebe1684b6d970b0ada133c4358c61194e1cf43f08c991fb21c345f3486b8fe21d9c4878c5919262ba43f084b70c2e18b6a02862d10d5243e3b387f10cce1cf42809859120625b4b4644cf899e212c3af856d2db632842d08cbd1092333cb858caf2496243c9958afd17e61df630b80770ef9133e425866d1092333cb858caf0ebe168465e96db19420d4c7338d730c3216e434181d91762591c63883fb1fee0674608983f00fa04d42788bf3099e092c7e64e978ed21dac6604e938e66195273ad545307e583cbba4e7182e65542733c6ad2d0263ca0ecd01f08f60762730c6192c525cd4c794e5f8c4206640e34e518cde4af22aec0610bee19542ae98669c970d441b14e3fa06a0b1c5db4dedb16e2ff26d7c25720353596494870f176d34bec9c8d2e9a6754442818b349a6318549944d2f959a466461848a7914e556a68ecbd516ea2f745f58b1f03a651825f0cedb06f23f6a5edcb37186e312c5c78613284d2f6630e81bf2c812f4e2dc95212eed2f0e3d087ec970b57fc6ca813696db093c59ac0070022037a383c5f10be61c1a565c7ff08352ace5598293053e3cea559cf13051a3c4253acf4105163d52526c4890916158c0814a4b9496293473082a71ce9293615882a520b1292e8298e710552422a51dc34722cd21be053886e9377531c11b49b7aeb6031467f81368cc319847ef49899f5e3ec41468fb492bf257c804828b201d257e14f8293200d2506923915891ef4ac456548df83a6061cc6e98a491b35e048e994e891a740f44698e83051e4122469c2a5051a397a45bc8b704ba096c6d948b79b5a09d472748af9b5e392c1318e6a914f006400580de90df00dc06f48698b72628a41ec013000e05fa40ac84b1999204e0008f78901f040c07946ef8c3a1bba28ec585091e1472387c0010f1e1c3c7ae478f80023d2a387c28b1e450a4601b90131df101b6148806c8ddf19d49b494d732191b2e33a85d88d87535c91545358e46441a036c06d0a6a0abcbd845359c7e0a5c72844d1801605548c244cfa356530c7e643778032002c06b436d830e257a1aec0092ac50bce2fd85f9079d0b167d28f9909a23e82108c6a5279902669e8981529c900be03c84808037114400d8f93058a3d5c1ae880f08a200bc78d82c51eae02647bf801b1f26118c01a86db0db23e347cb821106ee20448c8409984a209a41338098858b11440178f1b101e11fc7b882c500f22eda162c26d04a609ac04ccf911e6257d46e4402f88a2006c7c9880f108e118c017847f1efe3dc416282b3057e3d0c8a48e2d01323e5c38f881106da2362162c02f08a23dfc00d8f93101e211c613832f10223e5cab8908d0dce45241c28237006a25049558f912c4a012c898402f88a212042288f5700363e4c407884708c63dfc179802f058a3e5c1b3c38b2ae10bce1a982f31f2e0de47698045306e0d763c68f9085e70d4cc1796191da60d7c7b342c588a23dfc7ab801b1f26203c4238463005e3e5c1c5975b0dce1f44a2891492c56372401a82f30eee0ae47c8967f1c5a09d408b8a44805f204421988db118600bc1c4837d1da60d9c7b3402f86222efa00dc84708a200bc7bf801b1e360aec37182c1058a104ca9684811c5a0df4b0c8f972cba58d48ab8ed327ee3e340f483790b862cd200dc45100363e44113c6d7006b114438991550fce510a00dc451005e3dfc40788471092006c23f8f5704d2133c36f835d044e1e1c7ca959f0a1a00d43618f8c86bb0d4c1ae95350f4a3d9a113c2690d96118c11388ab11ba10c45de8bed07ee0e04309878f179651b444c8b74899f1144017801b08fe3d5c13483d710923dfc4078463100a3e5c1bb9177115623742198431102614d45de8bed293a0ff418b974d0c261e1c3c7968917962aec52889331e6222640c5890b05b62dd486b9771099e15445f34535901e11440178f7f1f2e0ddc00d847f1eae09a48bb88af11be14d2361c52d0f1e) (q (ReplayFast.packedGroup 6 0x24cc901890b089e211ca8b977101c6301c635d273198d31a6b0085ae9893330c54d88471a4a331a603d5dd18bd2ea621689758e7a16344ba4a9b95362bd25c5c9c7180d2a6e7c68a9b1716330c33c884d1f1a47dc49b9251100a383c5d48f43150d2ea622781dd2ee21cccac04b8ba3f22a6e54d8af496c32eac9a08c6a8c9f193c3288416953721346618b8b16c247dc4998109153631a25b0cf8d19862e2c8fb8933021232a45b091f71272255c30a907f17292e2e5d491f71272255c30a8f8d1952422c6248b8b20ff4c2c0c3907f2751422e22883f70e9541fe2c4873d208d415ea71949331c941261959006a08f0b7c17b87949fbf456cbfe4f8d9f1a212c8238f8d25c219bc4248cc5198e2e9c64d87f123f249a4a0b8c670bea038c3f0925b0d322a1c2cc8fdf1969411e7c6884b1f1a4b843378849208e188434c859916ba412481e8cc4a09318843418ff707f606742268c110072090c0bf9835069665345bfcb7f0795411e5ae8f8d1092331466398f915e940f6663895518cd407e0e9937284870ff42268242a027225c3d6907ea0131fc4c43500788a60fdc240481faf865b0c40f4fe39fee30440ac806903d6450c0904fdb9fb63dfa7efc767251d3f6e23e8f549fb319acbe192b32a75218625b831710c13e3e4248cc29f1b14347b9c20b19853db607a91049b3716546cd4f6982a20d527b1c65f29690c7605e831d2e213d2e35d80229e87319caed8bea8417082c5ae4e618e1225262d2933e8d8b0c54220876926f25b2418f88350f2e1e543ee87df0ff21b144a447d981e21f62288d4813135082e10585111cc22e9c96f97669e7f47049394f398f5a4e3a730c51104163984641868b1e3a4b444294f1d83a6197c6238bc3887e2f0a730cc83087e319c0e9865f129e4c5c5f545119952082c8b98511174d33260768eb68a2333241fd844d04863324288890f988e1a2c3e983fb089a21345f28373237e0114bac45119cc214445548cc48a23197c288890f150d144662383fb089a120419587ff0cee0d541a585112fb60d74aad8be5104e543c69e8d448a2365f42884cc99e3a33248b98ba69993319c26c8cc6940b3324502801a9e3b45cc5d38c670cbe1f8461e947d0c261d843b38c9b2f2e32d278ac1d30cbe112c8ea87f1294e31a2502c44518d1082e1058b5c88d70d04402846a8417082c8fc8a0515ea47dc499810919063c46b5e8ba69df310849164ea98afa60b2745c9352ff1281610591f9140932de18b82fc940b082c502868b196e359e1fb844d0e96213265bcaf5140a311c5d4d1f70cbe2ea449a888f03a624bc6624ba997526194a1d4a0595ea082c65491f923ee24cc084844d2e861ffc42386771a4a2eac50293ad1a5a038c0748cb7150e140c2cd85652f4e54442fb84c3092e4af4878916d01a21502692d3af174d2d7e2258680968710fc18a976a9553197c69248ff8ed22aa42258d6712665fe42ef85dd26f6517a105c20b15ea3a2c63388ff16be2d0c30a8ea92d9d321606592fa91ff321447f8c82990b3214766d1f71d5324fc47599009d17319c5ae8af51d163aa47664ee3a23e44d276ad53b0c6a5f0a766c44f03ba331c5f5880507c608fc18892cf1e5a3b0e23f8f2a9d5318549418cc49d172bd48fb893302122d869a08ba695374d045d4420b84162d7457a8c6723ee24fc475990119050c7e18f96748cfb1f8421e92b727ba2382105cb611cc21ffc65486770cfa113c0ee820b2b0213fc2818b5d01c647dc499890b1d16317c3b395a48cfb113c3ff81dd0cee1a2c4548a9b0cbe19f2577c5951df919f6105958101c6140c57787670afa60b433e4b61908e3aa47028c6b16c2527c5d54ea995ea2d7474593af17293a2eb2291f69ceb54541064e67817a07aa730c847198d38164238af8921f1654bf8869290af02f421481f08e17112cbc844d9888a006a0c2c45d100a077430286030bee610c106415d884e5a94473887711ca49441948073121e4a340d7812109b21c2c0c2818902ba215a6fec42f1f0d379e3b483152661357e044936e97f71084b5d4bc3929e10848f6490f80e6631cc5747c5a2664eb2036d6db0c3219b4b85806d17f639d2036d6db0e2e21243af85a10ada5c2c425806d08fe04d4099832b0eb61f144358bc317e62fd45f3890f17b92fe639f874117bd21ae4358bf91fe60ac47234bf9855a0abc73e4bc38e2e2f0c5fc826d04de0ab47004bf99e2e09dc6dd4bc3ac4209dc1368de090d73a2c80182ab21511f1638b8bb7226207666e68f7704d63c820dcc7170765026612b8de680db5b6c33681d90ebe16842b688492e16212c30c85b90d0602648c49521026e06e4132875b00da390c5fc83f72c9d099616787c5058d01b638b875b129a01b45db913120ae37f470282651bbd06e6336861901324624a9096db0e2e5c2c42589291c7e06e416787c5ae6a58ca0dcc75b2749026673096db0e2e21acb85884b2c9a026400a86ad0436087435d968101221d541c682c90f890266b6d970b2c9a398438b886b1092212c3af8099037204c4acd809100b2016c8958bc32ca258bc1c682cf1c861a720dcc0992db639840ec8849109606e473347c58d3a35949b88e4288171de474c41b9adb65c2c336875f0b42076473080990f8a593438b88490c3216e4341838d1abe1204b2781271252) (ReplayFast.packedGroup 6 0x65cc18a8f52a45b5f046c293c91c1d350e3f4845f1a85489e7688f810b863e2a07ec76f08c61a1c332880508ba077494091f91b0a383c2fd885501c603f42af82871b261954a36846910560d24b1d82cf016e489c57d8a2506262b9cc4a522782c20c5476551d5a1fa21528e9c7e908be471a8cfd19f2481474637a953d22a9471ec9e8842a3335f048cc88412e71467e22e86070419466637a8cf71c1d3cae7958f5b04c637028c8c0371dee03628c5c0ed31090e8e1d18f2ea30b004c0cb945ca2eb0b24b3e82caa2e346b47214cb58d6232d28b4d05320b60e848075143887e340a899c1592f99081e3268206a20f04d429f50d187be61da85fd2b3103140f621d819324113ca60b3950c83670f840d9925111ca4b9278ed21728a9381621f8f28998f03b4ad34cc388725c2265ac6b70eed326e21c8427174e5d544954c6b82c218440d9925111ca2e9a633c5130f29311e38687969847109c329477d8af21df25f5c6791b452e9e18a843908e52a1e18a990888cb061c0e9930b08ca47da4ffc3150b121e5a4fec5890f2922161f08885036524ae18a873d2ba9194e8f489050e7a572c2e196c48b17188422f92131256194cc04912d0c9a15844f743258b1612546418c6b0c420c5419292df198e11044fe8a8723f260446338e0501c649ccb6e8983195221dc87749fdab56534c6548cb523f2604463380e313f71f84a1648378ed603b4bd9432599060c54310868313fa27ec4ff8ba703a610fc5f58cc70ed2379c4bd98c3084a108466288e112a2308c62386710ffe55fc1928a873136296cc409795114632d4654827f130e16643a98cd1106e49cc362935b0c9a07843ed8c670b2603540ce96b119352fae21f8315108a3314213990918ce116c7bf43258c422fac192897b198a19c48968699193615b42d0870d196a5fbc9904c6b892a320c2c58cc30416197c2c48693126604249018f1d18ce43b45d392df18d53c76661865f092a320c10585890d2624cc90181090b1606748fc8ba703a63c7421f83f925a20d0466391c726f1381624a87791c0a40ce1998f5ea05b038ca8b4f7381ee019a734c3271cd1361622e951695ef02fca7a458b95ea3dcc6c28af70b160f8490e88e1240649cc4228cc69f1b238490e4f7395ea319c8fc8af7174e061cba083eb17d53c4608496bc9b0b2bd46c28af71ee640cc6614d8595ea2bdc6338cc323ee24cc08491f91e21173618b85cc921f15e47d1458b9f1a2bdc6628af518ce109c1f091f3238a331c5d3858b08ba361439e902d150e534ca8b890f1969361657a8c6723e6331c1f08427238a2e9c4ff89fb08ba20140ee8495195219bc90e831508722384473890b10ee255c5ca8a8702ba326c2d18f9b1b0a32d25cacb95250140b621396a524ce1d126c2ce51080a36127cdc76b0b0203b43ca854f023a1cdc9a3415d8b2605727c6caf723f22e9c6628af5030e2eae18a9848972b17d492d4af7892a320a502d68527d634b2487c0e3062a579a2c5c855092b12545ae4309861203a481d4495892a45cc5d38f8d15ee243c2c58ca8921f2bdc7c68ca9121e19a42c48693126604249a08c66921f125457b81d31f1a243c5028ca90cd20fec22684810b120cac3498935111e308cb838429188d28164239173195219a45028bab0b12090c77e8b948b172a1c05f858b303624fc43c94f4940b32a412181d30cd228142c48ca89e2b188c6bdc0892d5d2816349893302124a24633490f892a45cc5d3890f15ee3e6c5c5490f9f1a32a424a8af7121e45cc5028ba696c31c246af4a05848645cc78a8a05205a2d842c48d7aa05b090c7cdc4d918cd2f8e11f902c95ef2bdc5f14f8f8e7a205a62fd54905912f8e5f18f8f092a45cc662903d174d301e67b952c97c712541fd819d089a3e3c121884d0d0618847fb8c11007205fcc1a834b079646acbfd4b8b8d16213257cc17132f92bde4258cc295b35fc4c0d4a9b85ae4bda24ac49516b923fe084844b29d1178600398a8892b3e3465485e1150e02fc47f8c0723f2212c424858d092a2bdc57c8ad90e7a1f8434bc3170ed2158e22395cf0f2912567c68ca90bc22a1c2c680bf180e23fc22790e903461814a0b884b10922a6c5c584950c7a1a5ca9693230ac60ad48d48d550dea3d647d0878d1f3d125647f8c07282e212422790e9034617847c68ca9150e02fc4258a9b171603f42fa82890d3250dcc478cc70ed238dcc55954f01b201046e88f9b1e4a01c40398494971738143bc951f1c6d2a6e5438ca9017e1d6c06e8a9b0e7a4a1a2f0caf511fe3e34603884903ba534c6b9844f21d218142fa91f9109632a45f1863f0d2e61cc0798cc70bc2021427a8043008e54b40a0832b08fe59945c587412c3d17862f08cb497c723fc7c68c071092534c3bc8e05089e505c8fc884b195244b466395ff0bc22f8c8158c5e8bc3178464d4c0791fe212c603507f889662027a1d3c70a3d38163b494ea980f301c57a47c581d21f14a7a4d25888a6202603c8ff1092331c5d398f91989178666285730bc12bce01d82c695371d6c06e96a91fd923fe47f8b5c83030fa40c048ff9536301c7028af31f1a32a4334858911fe47e477e8ad8989302fc9f948ff980e2bcc54d88ff1c09301e54d8c49108e3e346548cc323f2301c7c68ca9150e162c3348cc71dfa319a603d1f923ee)))) (q (q (ReplayFast.packedGroup 6 0x438449889a7135624d449f89390f5a0c54447911511d6255c239847703d6171c5d3843707ae02dc2468b97033a1fa4b598fff07a61d8438082fb19722e8217dc67721e2150c99785050eed03be7a982e7171e10fc0e989d113aa3e04b638805004e06ac33285c1060e43844a7947f126624e461781091176255c0ce87e908b65acc92187610ee203bc18a831f2e7e2ff41eb9763079e0f4c61d834d069608f42c489ff21d60bec3ca870904fe1c7c20c952d1172078487e88d5253a29dc6ee83f29f030b9c62584211ea62eb46ebc1d3261a223c47197e8894f19dc87884a70a7532e62c493be9937313cb7a8b8e860f326c21081d31b160c1c9864c9b83a60b9c6258c4321c2485ca8345838e1a4a82173c02725a20b9a235d50719710c1e2358cb885cf0c1c422802705ce109c63892df176243b408488e121a22fca237c5990b4632f43ec8ca085cf009c183846f05ce29acb5f85828e8b1c3426e42e798e2188434395ab18b20c5439e92df1a563d547c38b972c9e59940e9843f1fc23cbc1738f4088df3d4c183846f062a60145d88a41174e238c44787451742009c31096dd020e308e5d280ed1d3911be01395ab0cca170418a980517622e845ba8439174e08fc4958c9b0e7a0f7c47088e30c6a0564611846f2e1e4a6428987ad07523e0419b86e9072d36de3a895c48b074b7c5cb4425884a109c7f64307a1f6109c1838f53004e19942e0957f20fa31b4cbd8b9718e218344998935126e24e40e9843f129e1f0c084888f222a4cac4ab950703fa5154a2f8c6101c629ac0c185e72ec631645e5830d08ea0f5c6db85830b12183433281ed0b8e4e6c28b8c5716c21e626dbc9dd13b208bc11694652202375c62b856d091e64822c1c159073236dc3d6858318ad41f67a9866520fa18343488933127e042447590ed16ea434621c9316a0fb3d4c868830d17d91f0e3e1907ca1f70d4c7a990fb0cca1704636997b172e18344998935087e0424447944b241e0c348a250fb9ea6199487d860d0d2224fc4758ba6a1f72eb481ec1d3062a40f2868cc6d175a43445f643079ea60c1c2128c091706450c61243078cca46dc30686911266042487d830723ae512a8dbcc6d175a30940e983072079451601381ab0cca074c2db90ed28be490c0f8815b02ca276c4eb83f30322499287dcc0921da2e0a7a9d2df004d0eae189830d14a10626189830714b103f63e994f8804f009c0c480fd0b82116c4228afd1ea62aac87d817d159a1f4c21f83aaa1f7009c7a98aab03a6062407e884515fa109cb59845b0fd20d0421f96e92d7e0c54c238af1144a060c2d0877107aa092cad8865110b9009e013861101fa21147a990fb084e365c7028b8ea1f718446278bb10842074cc7a922526193d4e8fc8188804f009c7a9818901fa116cb5988450ec22ec418a98ef2d7a10fc1eb889f2622486c45e823d04fe0bea7b0d2e11741009e0c48f53004e0f5c2bdc45b0e95009e21381610cca15ec0c389a513522dd418a98af11c62394447911523d24e3c92889f903d6549440e97c30a2e009a2bdc42702c2199493f8883111e15ec0f74f5386ca0622788c1611da1119e03985931b950d9622f8364831306242338acd02ce118c200981f0b8205f407e8f1118d7170440587b92c11119e2e0818902fa118c200981f08cd06260c48adb01fa31ac55594cf08760c54c238f11908a2bf23ecc5790fb131ae22e884515fa10e42138f7e88cb038c3b0919e8313062407e8c6b172e10fcc15884508c931ae0b0861127f9062607e884502c2184478880fd108a31ac181846332e606223b2c66f0e7316649ad41898c22058421381b313ae276c0ee845d0cca11dc47088e311ca242c447911523d24e3c92889f903de07aca9287b50f5e49fc40e863303aa075c05b80310a2e12340c181890e6e1ce462c820d0a7e4dfc337983d01c615b43b2854f18c131ae0b0861118d63c469fe8c7098d70584231866518d60c54cb9842708ee238c44791e903d64bbcbe180b7103a302439b82cf28da0df48294c6b884e31aa235d1b72a0d119e0b08ece88cb2ec487d8c7086cb069423592c481fb1704454866501fa47541b2817d1e22116c23383031ea211940c3896718953d465d68b8f0d220f9c21092e69e232bec55598931599119e0b08ecb1da6119c7684365a3aa03f42e088a90cca0d941818f5108b63c427a8cafb15561a440e9843f1266253c084847528be0f5c0c18d9e9e23118c3f491c710aa4bd432081e1243644d415b90fd0f5a5e046be89171e222eb21b2d1d508b60d941eb846886cb03f48ea839b08b6118c42a880b06ca47c4555436582c20c547a98ecb06a60e241c6837f1e263d847a8879f06ca451419d51d581fa47548ebc43f08722e5a8eac5c11152475c0b094c523aa388ca558baca3af2bec5558d0315b547561f08c6d08ca2e5a407c0fb101d044e22f811281fb47e4231840501f920ce21c88329eeb199493f91d72a4903f623191d506664754707845d01fa118c1969973056e545c0968f771ef21e2c7ba51d5a3f2118c202845d08d1474eb9c880e81fb47e423180fd303e1004be091d30dea65728e9c5c102fa3b3c1b7919982c22b3207ed7c101fa1bd42318717066648048e880e1247e18f48ea40fd88c603f48e9924881fb46648aa91d10dba03f2924c463080a) (q (ReplayFast.packedGroup 6 0x43f44a28769314a549439b8c6717b90fce1f98afc8e73118c56d997331dd18dea5380a28503063c21380a3004e18dc31087390ce21ffc89686990e2e16843bc82810e3223563b48fa6850355fcc0881dd01ee355c1404739aafe2ec4505981101ee0a0231bc3530146063c01382f9075247e45558b7507d64a2c47088e524064944c0985e924fd0ea62318b97080a65cca6987690ef23dea17cc0a308c60e6c08d997315763cfc94542d185a22e5a173cbb123f231c2168d4d3062a1da4109c7791ebd06ce05181b3032a084c52080a323f230ac5354213831e028c01382130c4264b45d887690ce21a647c485a10ef1084ec0891b5086e084a140c1992422534c08191b68427063ca6980a3004e1de418a847311c6223c10992ef02b2397c993812b02521c5c7ad8f590f0a3d7a109c3150ed263ea0cac195014606ce0e99262832b028c0ca89bf14490656051818f137e2aac220831529a647e457894d10c6d046e8f982128147009c0c785c102362ecc0e981950842109c2128c51199e19c40d98aff0c420a045478329087e5154c40889f1962244443b89570ea625143e482d10b463e6c65f9797220a4d6c25e80a324ee598c27d42d1994621d43ec8cbe8503188489686991946168465f83152e661c345fa41b3804e63bc1f58bf4832b009c08d8bb303a60654628930d111e238c5fd8bf4832b009c08d8bb30366065213cc7530e7106ce0c7802702362ecc7028aff0c42074c33295ab196206cc6399491239a02240ac88d5194506ce01391c507be2fd208dc18f004e046c2108427084a314466782290ce231cc18a84391bae2bfc0cc862130221a64071856d03662a3c13c88e710ee43bc08f8cb100d2251472f838d039909e68688bf48367188434c912d025a049c0958bf50e2e2e14795411b804e09e4547818f0366188408d81670cca4cecc0891f9086e038c63992b711c2238c485888f13fd09e601381b3031e56ac65894d3197e046c8fc91b5302231cc21b80e3256e238448595dc8367046c0138aff07ce0d4c2e0817d02ce118c0b2d1f908023b3a0adc2d11961046e0138c51031e19941738a8f062606cc57f81990c424cecc0891f9086e038c639847311c2238c47288e711764a64485888f116621dc4ff815902ca056c72f81c900d20f5c08d8bf5017202f411f827907520a0417c49ff83de07ac31980bf19625b749708cbf2776328a0d9c02705ce2a3c18981610c2206cc6398229199e27fc5fa42e783ba009c5088a13031e47e4639843905ce2bfcabf819928e648448dbd29d004605c472f5111a3f231b2400c44108b24b1490d80e3062a1da44004323972e29041918b749ea73d4c1c94c6f8682486c1e5962d05e60a148d59374918b0a1414186c100461facaf147f78f925a42168c48f19450656b5f8a8e831f009cc5041478186058416840e5855e38aa050c23f07be10f43f0835321a2238447192992406223c49e83a923fa063c0ca83370c6a18c43f787f72a86051c462885b0836039405c827f0141243622092228c6f4a9448643b198de08fc5f842d1a22207aa109c67f0c2216d4954818b05a20f843f0843d1eea220444192511246120c3689299240644541d882130c6e0eb28a2c441209d450e986888d021207f43fe82e33185440607d9810a09f0f9c210816123ea11c42f4904ea1f71f84a3e495ba4c225444ad9203112a20d431a92bea1e33c741e850e7a6c643aa615d27323822e9a379c94528ea364a31bc6f30c6d24760e9844306391f7e0cd807d039904660b0891f08421da422086110cca604c41a85e90fbe1f7431a87f918562474490895711d6218c44b86c503620464c52507daeba008a7f0d67b31351ff622181670ff921d633793e489bb163430780750e1a123cab9887509b90c76212831d1fd925760b3895c9f03166428195b10496130c38093849ea74be41c84f1d8c1246acc1c495d8842247a41cc44113791c8613b87968c6f1e7c308867f0cca16d461587bd0ff2257441c88c10e420cfc0a486369baf0b441f09692997306c4071989e993710947338fec93ff0fac03892eb315d26fe0b0891e937b109c33287b923ba2492496c1a721ee45b4b7b41fb8886177c2ee81fb082a604a1f9c44303a619940b08611030e5354a7483eb113626f44df911526e60fccc43491f862a1104077975508e523568e79388910b247c2e4465382ce0f9621083e485a3184416843f38fbe1f743fc8c2a87cb0f64c2043078fc247d217dc76908821fc4c7f42e782c2184444240ef8ed21104c7f4027804e2114077402785f610846eb85c105ce0bec2108167004e4b7cc348bb1271e238cb5d8b7485f703bc42282fb05ce298c01392df19350bee17d802725be0c1c0e98421261a225c4bc888f11c6009c07788452b560f94b5d8bf30f72572a1f2d6bb17b90c1e21085c105ce03bc42287d330d23e2a17dc02701de2114ad592df0c420b9c6278b8f18760bec62185a10d3218f421f8315125a038c87f8567186e1614ba442fb804e03bc1738845189e56ac61d92df171e109c2b982fb185e5acc3b0897d186e16a47c142fb83a6109c33290e72376194c44d40ef9f020bec2108f5301de19946c58a4130060f945ba42fb9ea60b9c5c781d3189603bc53186651e3a52d2077c0ef0842059c7c0860d1ea65b1c01386651b16) (ReplayFast.packedGroup 6 0x30fa26bc76d23150b9e2b882e729fd127605f93452ba1110e21e940c87e749cc8e0921c87931db475097148757057c1f2430d8b725cd48a942f98332484434481dd0ffe4404a3986551e96142a173d4210d250a062b98d8c83f7159408141b3a6d2443a0c7c49d0bad062639e89fc82cb3e2479782f51d39046e29682ce823345443ab40a38c1e15bc98340a18ffe19c45128aab29a647e489681dd15e22b6c2208ae30ed250349398579096e2ba44c1925b12225b5c2f740278146009c0b280a106261ff2050c0a3004e110c0e981f701420594086818f0cca0624627891d0ce2296c621849f0bc607ec3a989450b32140c48b93b30a75009e0d980a102ca028c0c78027023225743108671021a118c5c7981106261a64c47876920650466051895d01420f240ee83f30b8205f40d987ff031e19c4405816501461a0c4e789d3159a046c2208c2f05f211649628d190caa1da408c8da11e0d06ce05080a30e7206cc05081650146063c8fc933b086e0a0432989bd05cd0a06627920d185d06ce05080a3050206cc186914515f90c3641c80a2836702841f985c102fa028c62784270366110422c8efe860f310c2cc8c3a85a32e3c1f38aaa836702841f985c102fa028c23190df080249346358c2e814302840b280a320fe118c01380a302ca06cc0c7862101421994183891d06260eac16887ff09ae1704186819d03a607dc4f889f328aa178c3b49795114623844a8827f130e1b1466898130b2619343ed934d19250c361fc83410fee07dc18684d783ee043407481070ef21da41998eb687571994050818f02ca028c183891d088607dc2e083ab09ae296cc408c6118b225143e4830c89af18dc05043ab8142028c1838323a94e31c2183c0a3014205940c4c32912f502860c781b302ca043405180270b82118c0c483ab062602841cd83f9068247e417387f70ffe1da45ba8333060e0c345d0858d09ba2e742ce96ab22aa41ca186c9450ea6140c2cc830d10ea658c93b91052cd66232183c10d020e2e943bc8cc8814305940c483ab060e043405180a1172e49cc4c388eb064502860c78165062606cc310810d0d06118c0cc91b53022077405086710ffe1a641998d230caa0814057810500aa397c0e6837f071a2b2c4a28732814307740b280a318e2282450680a117e50eae40582d083130594086818f08c610940c49906861b25143a997970f9221d2183c441014506ce1a981b3060e059408680a30886074c0c7830d15fa296c1948af132be2b8c3078593246a178cb518769317225440f4879709aa514a186c3ab12f50c1e051844303a60594332816123fe061ca74982b2826226c44e888f222a4944aa1952524de1b4424988f512c21ef43ce87dd21f10be67f68c9b24ce59e20d9c30705f206cc555822915b506ce17c81650366109c0c78425060e0c543ff80a3061a08a44d289a902322e844b1858d174a5ae4caf8b9c861b05840b283150146063c2e089db13ae11043b4811918b2258c2c68c612d72315cb55870912b5046630881610cca143452781190f5a500a17cc35305f10c1e0d9842706a6028c5d8830703ba0d0422c84170fde11044008769117a62d2183cafd023631c20d9c0a305a20c1c0d98229137e2aaa183cc2b014506ce4df8ada832b17d41064165814606cc0b28a630842194c53591f91482074c221914282cb06cc051818f0cca059431095ab032a0c1c21084271876313c338912d0d3230dc2b685a1091e310cbf787671206551c0f48912860f028c0ca818f2b56188433283070ce244b434c856d0b420c3418a87fc861b30ec61b8c430c1e123cbf78767096e25c447e93310f1a135a183c0a3032a110c0e98307189e25ec1868bbc860f028c4de930d111e238cc4b8bf2832b063cad580a3032a108461d8b8f29a647e4c0891b5188630bc071843713f50b4601396f2832b063cad586210146009c23181950ce244b434c85a113fe06648fc9811236a438c095812d086e05640e682d107ae0c1a4ffcb8f17422e745d288d982ce23163b39546832b028c0ca8739971e20e45d84195831e56ac05194d323f246d421b81950ca626f463841959876313c6218c2f0fe24e8c9268c3707ae648a0b2c1b301461704231817d07e606542108acd02ca2e3c69798fc8793028c22083c88b8b05f47684165a3f2437c0b243f382ce46621e4cb8f209e2aaa140cb8f17622aac3f899128367028c0c78683004e199423181b3084e1094140898b131a2a343ff83f3144a1884abf831508821da42e28a4103a607ecc2290fb31860f5c5358917033a0d041a28f530fee2944199822d18de2314668864d03c245b4bc38739098a18241e4965504b20b2cb31912701b11ce65208a83020e1de4ba245c58c4219c48da98110d323ee481943f383660a042138a8d06a6028c08d8a6b0452290418a88d88503063c0518027050207dc22183f30c42118c18a884f0ce21a642d087790ed218847ca8f5f08c204d4a4843f3831e028c1a9842705020fcc33886370e720d0418a80271ae6110c0e981f7084a19942e0846311b2264c55d876903f66114c6183d7122e3d4c4ff87ad0b9217140f4912d15c61c5c247870d2efa2ba24ffc22d0ffe43f41ca82bb1d0a45b466848d9831e19c4051844303a6109433298fd29d223641f5889b113e1eb4447911512ae))) (q (ReplayFast.packedGroup 6 0xd16b78916c830b0d14057866d0b7207b40c28427084a157c5058a0f195e333c22d96b306ca4b441a0885d225e486c5d88afd0c9e0744142843f140a061cc408cbd2d9a2a343b8968f07ae4b220c2c46d034a02bc33681ed0d06118c42787e9030a44aa236c0af03da11b45d88caf03a610fcc408a8d0d8b5ba4b458cbc88db02bc2368ba103a65afcb748a7d2d16329a236c66b08da127405786c5148111b6057846d0d8b10fc1ff446d8cd60d14057866d17661cf4b5987612d1644b45d2871908d615cc3c843ff862a19ac49584730c6a238c44791e903de5d3cae543e786820e421a2c82f063b5bcc0f6c027064a07b4057831d23f20d141f3842507fe25821f3c0af123a211457f8bb303a623f21a2c31d015e18640f689b10b7219c434183e7084a25843e59751068a05dc4228d7f14220d044b790fc87cf47e418e81ed015e0f9cba88159108a2ecc658866912062bfa1f3c1ed23f20c7405786c5123a0c544ae83e7015e11b4470810929d2244a362c84515fd06be1f3815f2d4a238c472888f24a207ac0d780b700e6328c2d19312863b07b44b391f9088202bc4b18421084a0c741ffc7cb12890c76057850d171e2b344e789d303a64cdc44f81091146255c47089872eda1b1213cc441015e19c4405891f129e233407788e10c6a18a452b9711063a0ffc05b827892df25bca314967815e07b48fc84410c3226c42dc86710d06258c21289670f965d441a281771afe0d0487e946312de08644d395b307ae61124b7c7ff125a439a4b3c1ed08c647e44b1842108822e3c697984492c702bc48f8de702b22aacba8815f171d256e3bc8f88918f233407788e111c6480c44786353026231c2f485dd15d2259c61d494f944a057c53143ff95e2057c62141ed815e256c0f695ab129d07b690f895b015e07b4338846307fe253e4b1921f12b625844a7495b815e07b48fc921f033a1864220895b08422e3cc48984492b702bc0f691f912b656ac8d8896f062a110423988e712ae5afc5ce87690b261c643cb495b815e07b48fc921f0ce2118c18a895b07fe25be6f38a4087ff1864896964107fd256e220847311c6223c6f380ef164e2e820f6d21f03da25844ad4963908a2a3a4b0c0af084225764228c5092b707b48fc80af12b621145d98a8f03a65ba4b458cbe92b707b44a7d1f9015e2114b5f8bb2923b10fc489c845176507b68fc80af02b2487c2dc8671122656ac48f8421084a2e3c53187ff128a1d4c0e9946714b663044478c430c5207b472880b71a79244e220882f015e247c210849f2d1644b43b48779177a1c5c4f38c368e5b1a143f5978a8e5715fc3b68ebe8de730ecc2d8c5889c30b64797447795fa0f84638443b98e210ec5d8446b974a12dc5ce40af88c602bc429446994d62904c2d8a62863f2ecc639985b18a1072ec039805176102be01383252d8e19d437984690d0e02bc30e85b9063e06743f4845b2d66353c4f794452eae1bfc48996872476174ca3286c1104e1384395872d039607441eb8315123a108423b88e111c623a4084888f245211ac32f869303e215b42be8589016e1504653446b88d62eb248ecc4b171e5f3c621843f0afa3482489c027064a02bc23486f32d8e0c7cb5985b90c3a27bc37f845b033a1fa4bab8d4f0cea1a1c0b98913084224743bb8cf70e5645b40328f7f32b23d0248ec5b90c3a27bc3f4819d269a156e262855a9227116c3f4868718962e3c32f81d3087e0c544a7847507ae1f7678e83d2863f1f7432f891d0842244c4ad831f172d256e210865f30b60f64c01921d062a10e452088e9289648a43098693173a16249de8ba0923b197c5c789d1185e43b46cd810914c624cc349974d0b1230dc9de8c3a9227269cc2d89d88fbb312c5d6985b18d91bce96f80ae8abf10842138c4e88d3009c19280af08c6487c42a431f83a61f72057c46310a602bc2af865f063e11a45558acd03a62f0a234c65f0c2a5bfc18a8f50863f157c32f8805015e009c19284691556264c4ca81d3168610fc57e894f063e1f2c3e18ac5258225143a78ae90b12430c3498af11266519408496b321da2b6a234c55f100a118c0578027064a16e48fb893724a21bcc22d96b310aa19d43e592c1225e486c3918287056e0aec3a784692e7a0c548aa83d702b23c4c7ad9723035e09bc5ba46f3a3ee24fc475893302125af4c808b968abf02bc57d8bad030e074cb6683eb17d902be231885308c6009c19286f30d1216e40ee8d85100a5f049408855034619d432a80af0abe0412379d8a108c61bcc8fc840121be11744898adb159a10e448e49138de6244c8fb893f11d63b3423190df1df230ba379c46310a6009c379832492a743ac96046f38d1216e40ee845d100a61ccb63867513221f2c3e1865521fa383c37994752b261d3c07d9465233d244e8888afb004e0c94231839b07c2628422e831508725b1c4898c4b0802247621090869227201422e81dd0d1216e433a87cb21fa1954a368e0f28ea0adc15e90551cca0dfc7774903887e1a020e7d121039e1b0247ec1872dd5233622091ec9073041c0748e9c8c5710ec315480182e637ba3fec41329e610623fbd16d0e551e463c8939712a618c44b747dd887e5b7a3cec3e123891e3699a92728e7316e488646538fc210f41f091f48c6f233487a4571899244aa285c66b093a) (q (ReplayFast.packedGroup 6 0x284057831501de10e40e58421030a487c3e597511afe0564246827905a202fc2c693e312fe49ca168c7e115d20f8499a981284f332c457f80bf0b1a0f849f188e308e9061621c810d030a118c24f8c3b18a249cc4c1898710ee23ac877921d01c6604486f41cb85f603bc21c80a1062a06bc0ae80af0cda18640c2846308e60c7c471888f04f20564ba881cb0332397c0e494bd17b109e648f81eb017e32c20e5c0a1062a06bc0c2846321be231c0d782fb014202bc336861905a232c2077c0a1062a06bc17d815d0ffe02bc33685b9030a1a0c62c8c730cd202fc83f87690b1a2e5c0ee865509fe03bc2108c2f25821cdc7a140ef888203bc31a9710835f0bec0ae87ff01420434057866d0c3216e40c28463035e10842128753258230bc62892730ed2261c87d88eb171e48740ee83d721be4af49c841af81420434057815d0c320bec3ff866d0b72061434181cb063e07746c992bd0ef209e40d79811033215743af912b0a4a148c91587c10dee3e1ccab8f8884f31ffc2dc86830f964b042948d7e835f0284086815d062a09e40d7431f862a60146158bb2839702bc0ae82fb0ffe028433685b9030a31cc0e58441121a077447092bd14ae318217dc3a902b9072e0c296bf172d05760e5815d015e118c427866d0d0616e41b441cb82ba118cbc280af030a0284086815d2de6077433685b9100a117495e8637039654dca3641cb8d0619b42dc81dd100a1954282850708ba61cca468619063a4e54011820d00c244ac94a87cd2da50576050818502ba072c2138bb10876620465741cb81420c7c0ae8329300a0eb45d8415d863e0284194815d084e2ec4c3b83df17e5057618f80a1065260140e58bb3134e02bc30c815d1002636c33685b90d0620145d388e111ce242c43b895705f616644668e51270a449c8b6883f23250bee5d280ed0ed63e6c2d182fa82bb028418f815d030a0ca41d583290abe60141d6c66b093a2e820aec185065205741d5c427176211dcc3b415d865202bc970850d004e157c2529805134a26a455583e102b90c7e0508185172e5bd463840a1815e19b40c28463063e0ffc0508a6b075a2a3c1d583f3144a066490f92cd14c60f940ac94bd2c990fce05083ad151e061453583e107e50eae05083ad151e061453583ff0756289490f867d14c50eae05083ad151e061453583ff015e0eac53187cb2ea20564329894508490eb61ff83a9908a02ba050c3ff063e02bc33686190b720614231970b271a040c0508199243e4b3487182f982da0be2050c3ff015e0c7c422970b0cda4e3489681f7075210e434185b90ffe077432a873308360cdc23080a10fc20f840c583ad25323e32230caff08c20f84c06891488c332c465f846119450ea60c280af075231ca1ffc463109e0c7c96f831f08d22a3405786830cda16e40c28a6b144a47cc547842708720f8423888e3100a0c7c0ee865508ba238445d898d1316186418a83ff14fa141c95e8a830c6e1dac235831d272a383c40d820e88d719b44a78f3932a511a6057866d0b721a0c231970b06d2213a230c76b285d0da60ee98b2863f02bc0c2846306d211ac90f84692b565a2c3628845063e1de4230843f0aa23e54210986a88d702bc0c2836908d611bc42290ed1146261ca6781d32d9a49cc1f08afe88df06140e9846315b65314cb996cc88d72e5c55583e1243a2384901927312250da6235818508de0da45358a8715190da60c2843f03a602bcad5968b0aa2109c6388caf06d232f22a8c0af2d16074c0c2903d2dd23182237c46b030a02bc5208bb123ae56ac21383ff174111ae2378bb10de611ac520446f830a074c237842708ee5c34b66446f8abe11bca678baa88df061456d94c5175511ae0c280af1356269c5cb8bb11556475c335842707c211c41ff88e111c623944028ba1121647a4928846d0aa21dac3a581592362472c237846b0c625dfa3a5c427214a4e3caa584a48e232a344aa8a8e8de706145cb8aab23e62eca234c18508d10c7e90f80af0cda06145208b972d1644b45d28845173a110c18f46c5830a1bcc5d0455f830a31c45d8879d15f915460c28c61174a1e7457844a595c611be0c28c570f3a2e721a2d9450e210c760bb8dee835f02bc57f81af18a104ee642813a85f72e945ce846b0af21542168c0bf0b1a19a4b5288e311d2223c47993ff03d507b60b697a2830b009c19280af030a07b4b8581a50cda1a0c18e87e92256077496288050ab907b60f682d11762074c0c280af05f62a34a2a889f122211bc3af42fb83a607b45078a0b030a02bc23186c5109e12942af42d1884e19ac0c280af0cda18642dc81ed05a2074c21f96bf2de61fa417d831513162634c23971108e65ba40c180b711c62a0c89593330a06166426283451ca10bee0f680af030a0b4421396f30fd2074cad5894708b620145d596e90306061c578975708d90b462138185015e19b430c831505f62ecc168874b2d65233672884c522d91d2e5208427015e1a64b6e92a718450b464d389ab030a02bcad5874b11c662bc25282d08e97061405795ab1556269c4d584270cda1864447880508da12945c7815f125e4e3c0e887ad32a654c40d09366894b201422d866d0c3216e434188cd034e1d2ca4484a525fd23361a0845b0fd21e4678e83d488db169c33685b90a063944b4781df190a) (ReplayFast.packedGroup 6 0x10863108c1100d23fdc0ac8a8d2b562a6c6578ca10b062fca102c3fb033a18842268b7f079d07be24a81ef0fa612547c58c4f03a64c34a7793d9111907be0e9820512aa30ba0d7c0bb00da06bc546862106463044034875f0ada62e20d7c06d017606bc4aa8c091fee07bc52c41af835e188460883fb0ebe1134751807909e21da42259099210e4254af08261204507be0ac866b03a61bc40f741af8ebe01b494d87f10cd6074c5358193089249d44bf898523d2472440e82010e7a03c453e85991505007e566884f158a007c0d781cf892a1f4c0be94f915f906be0368a24803f2bf40e9862d092a12b4226801f2ba22ba200fc66b0cda186400f931b0b721a0c0e787ad11fa25dc44a81ef02b264ec8d88def0f461e841a681af125a1082316c20515f912b657e83a392aa2b6a0adcc51109e2bfc31683a30fa612544a38ccf151e56ac54d849529f212b40ad909e8c5b02ec3d88ccf0cd618b23d8c6212dba04340fb88388ec705cc8b646f18bc62232317c0272b5629ca210c8cd0c11100621084f4840b1ee49868153a56623f205dc0bb0802212c62580bb0802212c5d682050176100442591f902be06acabe815302fa100c77d4153aafa19d40d587ff089e077420b8f6f24d254142fa81532a5d10061028027080247e45cd45eb82be3b4224ec503311510060d5840121ba3dba183c02718a9093e0b0849483d74e4c07ec98124ae24f205dc205109e213405d8b8f01762ec40af80bb0cd603f433580bb00da29040f5849d1ec107ae0368a4102be06ac2f58b9c81fb1254c348611110a2eca05dc0bb189e02ec07e81eb092a05840d585c483d74b84036866b14c6127461d40fda3f202ec62881ab01fa072e24a817d1e2103f63f8866b00da1d7c2b68c37185e298c0f5849d060d02ee0d580bb184e093c30f80fd034a114c90a820d2426074407194370d3215b466781cb092a4c3465e96311119072e2299213286e44b40d291b3041a1a0c08281cb2c861f94c9d40fd849e057c0d5862f01f919fe22798b0849f47e412780fd835605f42018c2118e102ee05d92e102be06ac07e87f11b0e1254317c66d00da50dc227941703963b4207ec66b01fa18b624e8cb081fb06ac1d1849502fa03f21d1c06d151d02ee31787f11b0e1254036862d074628bc60489c5139202ec52c462d9b0e1254336866b0356114c90a819f03a2654c809892e87471fc46c38495049f057c0d5953700da1864336844f03ba505c93495050c5a105c768805d32a601a44038179008a514487995352a42093c16783a300f118be0af81ab1946185c6cb849500da2a3c2f5c0730c5912e62bc81eb8c2e1f8425c40bb8fc2062c33f815f0c2e49bc96588811106218c31781d503ae480c447938f0bd64fa405d81ea8c5b371c9f78ed089731d9c25b862c81771bc425c87b10f6e02ec3b149138c22365a400c31130510816400820512c2244c40082051205258e3b6857501da51ba4b0c80115f608164b0884b004e08145cd454f817e31ea102c6210ce21a642b6884b0d06009c3ff933b03ba60448fc80e31f72258c62a876924e636644c18655040a244427f854f18fd258e42588c692c3212c40d48019002009c6078ac522e62e0a4aed1b1011d253e8b68374928f1ee4667491f8f7223f633591bc9003200447e884c921b009c61848fd921a47e448f844d07f612041958bb117661204181866b0fe2290447e8ba10ed21cf469d96c31039247e8fc891d804e2e6a486d1f915552006486880115f6244e8b98bac921b2004481c027190d1a5e3f0869691fb1884b6e8a41020e2e943bc87691d7523ce23d847d20a51a5e39e858d017e1a5a473c73d18f520064278801155618845d88bb3172e1da4939866b0fe23e244bf877923d25b7440e873d1741200622791731002239620198b091c75924aee48c7804e322a40dc02715c1200622781dd22e6505c934819f1efe17d40d1837532d25b74400844714362b744ba8ad490032c04514897515d91fde87b960c8277140c2cd951102751e763fb8776851f040c07d8d5085170a24145828f1e3251c4715474b81ba19ccaa046f3a8c60b3a362d9450e25129600484a48d4348f48a0467d8fe25f0a329cf2d04aa3c5a2b8c6650cd232a22afc43d278915469a786f68a5f5c0c09f45238e7e42fc1d544a58a0e50aa251c31530261da4b56449f808614ba23bc31530d90fce32883f288e3118ccb9435987ae645a0a2c359028911be2ba959088d70ff457c44698a2e65aa1c2c3852c31118633295248877187440040038086000a040d7430101109e28697f6884b1f2cc564421890e556220dc60121550816342820487ff0a24350414d900a05321f9c6492d4d078e2b781e287cb10b44b2414584be05121d6c21b22f508860348220875719ac95143a9800e091a088ce1530c6045408843698cda186416782c9014e5bb218fd17d09f50bee86a96ec85a3201cb8941cf8cda186434185b92a62654c7ff96d303be06840e74279a8a259442b841cba7a218dc60d8104835f19b43418d35231e06bc25194512c56072a0e7c1cf0fd665220e5c1e10a0e49ea0d7c66d0c321a0c2dc918f327637bc3f287a521ee652a0c2c19d325d05769b499188143077440292c51b465aca013c02701420c92077c0e901da2e92057c52d1afd02860d782fb02ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x47e448e80eb0f5a54c41ac868081d7074c01380eb191109e60af81ab04f205f429684950fa6100ca7c99431df514b60d5827902fa057c013994084f3057c0d5828902ba213c036953704f21d6c06e8e431ac611fc7ee962b05f24f4414342f99dc23c0c1578e1c84f30be4a9b806d0512057430c96dd25c21d7c14b93d127da4f7ca6d82791afe13a67ee852d08fe390a17cc28905f10a5e30c8d350a5a3b847818def05460abc14b8eed1c3a13a47754153ae6a0462075c153125d02be07580af189510868d08233008a07120d9d571036608ca190ce0d1e39073e0448948815f10840e780eb015e18b422691f90642602c38b8bad193a2fb4225870d212918b657d8c6d22e62eb40f78bec8a9f58ac14344218c5a10840e780af089a153a316c42103a603ac057801f0c5a298461680bd02fe4f6431492b48c5b108407580af003e2a243788c6c8ae302f4544442181d61084190431984460c647894421975a45cc0e7432181d62bea148c59b0a065cec95e41f58896347c4e541cf920603ae057801f0522212c0e7862d03a603ac0fa8c4f0fe25c9461d41f581d656ac62787f12f8625dc44a83ab14c503ae0e980eb064212542b881670eb2043454d81f5195e108465080c318e21614247938908921f84b3441f582ce5f8449289770c1e22540fa8c928eb312543e9828901ba1d6c3ac8a8d0f621e863a08cae8eb30a2406e873f0f72633c747432181d60a2403680dd0eb60c843ac8a7f01861d0473f475983a619ac39f88170fe25f0c4bb889514d63fdc0ac978914f90c8605e8e2a81d756ac3ac8a8d0c4219bc34c856d2dba02f4378832101d63f8c6314759ab56074c33587f10e7e5f0c40b8977112a0eac53592fd1fed18b6566862d0f4212540be87d30eb11e86316828900da03743ad86690f622892316c1d30f4218b424a47a18c3201b433786992dba15b451280eb15e11d9ea988fdc86ef1d2c72141cf9096073c1bb9173171d0dde1bb87670f420a243ad849502ce1f4c8b998691746030c3a08f0d114e3a3a3d0c2890eb612543dc873f0fa642c21bbc7670c4219bcad596dd0d3215b43d08c4f22e60dda3d0c6210cde1a642b696dd25c212543d08925123e183c4b68b9d19320664a0a4767851201b43b380dd0eb645cc3db8a4317461d043d847b78e7e29043d8c0bd1cfd1d0e061874286ef0ddc51e47678ece1e868b98bb08ecf01b43af856d0c425b748b98a4106ef1fc440f87671749073e1bb81ce8eb30a243ad816708de3c34334c73f0e822baa0e7c1cf159911be3dc8afc86ef2aac14491f905f354dc2278808852302bc00f8291109e19c4013875906ee15c4192881b0c420be48968c3118f231ec34c81670e821614a5285a10a0231fa17cc02718620be40e9802702ce07cc446889310ee241c4ab8a7318f60c843a0851d08de59642c6957318f25a5463f43778ce2009c1bb968b225a31ec63c8c7f0e8219a406185850a0225ac9254759909e009c3ac8027103630c43388621004e5b7434c856d14e603ac63f4759ab562b82378c1d327b205fc446862910ad18be0a8955a89fb1d6c7214291803e02bc40d82910c4218bc3388699004e0ddc2d08cef12b50dde144802701ba0be43788a7285f3009c27e429185f20a2401395ab173606643ac83770522556c72f4759ab561884b6e802714e602f463f87670ef23a02378c3210662398a317c2f9004e58dc3e98f8a89fb02f40618a7085f3188401385b90cda213c27e95ab1ae65b6c5cd8199259a0be4bb244fd8c5e0a2406e862102ba19b41988e43206a5cd427e462f8c420a2401396dd14e60c841988cef0ef24192285d1510eb102ee30c86710d060ddc3a5882132a502be00f80bb015e3332213c0cb12d2065c0cd8c84815f231c57f8c51109602bc3e9849503a6059c4a384270a1607d4667889712f25842285ca8f2b5632c2213c289021a02f476c8e3906ee556a057c84b0c42074c036875f0ada02bc6298a670756142c7ec888d2dba18c4a0e8c44815f01b4425862f151e1d7c2b68289015e03ac660859919661d6c3a0842681d7074c075948b10e221cca0e888f0c4e215a057c06d051202bc06e875b0e7e38d2057c75f0e7e148c6fe87ad015d18be03680bd151d02ee4638aff22e62eca00fc6f10c5e02ec00f87a118961ec44258c4e8f6319ac5af815902c212548c787ad11fa23fc4b6462f8176007c31787a198a202ec00f86f1199a1e844258cce8f43074c489892f092a223408493ad00da03a454746f18176007c37888c68d03112c0c381d30d02388c31493248de3009c618862f82be112c34094e90c52228c4c391ee8b07009c64444ada99a3dba0adc31120c1007e0ad80bb003e12b42268ccd0a9f112c7bf44ad999a529c63642fb87f60cac75141ef8fc249cc46783da82b7240c00fc0bb003e212c0ad417f889257aa0adc15b118e206c0138c310c4219c4013817f03de0c940b3862f0d3229cc63d912d0b4231e44628c7e83df009c31086710d3215b4539912d2d162f4463c8c7f0e1a5cc20bfc1d302fe3f84192417f821a1ffc0ce86210ce21a0c013817f035e153c71541af8b720bea0bfc5b910163fb43418753128a4b84b6e8f870f8e59cc7c2877f12b5056e4638027294e315200fc0bb109e056c00f80bb035e18840f78ff7182200e40bf81510409) (q (ReplayFast.packedGroup 6 0x287657f884d0452197c56b8ac329a21da4344865f089e07743ff841928ea21a44548a1d0b2a3d8c5af8efd1272038c4ab820d2b8617ec6c98ad4943b1da450d8447240a15b42be858f143e2214510979714392b5e3b486892ee2113c0ee87ff2a2e1de420c80e32bfe51d4434849515ae56548158ab6942f0c5c50b4ba7abb631ca561ca1715de2b0a400d2d510012e8e6be849496ff476c33e4b5f8cbe02f42ca990e832b1a246b891692bfe0654b274b5b8eda40aa5aacf6f1efe0e847974ad795be565456b4b5389521b2a5a6c0ed2e2d2d0e0008f92899b16d40b08461124613340d849df8a06166cb7d9511190926664cc802713bd0d0e0ce816b068660ca593d7e521c12be68fc8b0e95eb2aa45cd4af1b0362d4240ccef320da170c83c420b8e7e22d440c910b04152bb603b858f0e1a49c245ac73f018616249f8427d80ee1a34386827d116a24fa575c57d0ed650a2571d1710e1d2a1e0e992d294ff1cfc185879294af05d452b4a718afa2d62524c66b1491296eb8f9162831f186c0c74a578ce65bf2524cf63126a223c8f48ed487bf2cfc1ef8b1e8a3b02fc39e851c91b3333c6508c4f11b232f22c3c0730b0d160e2c18b6494670c5c3b5931893ff074c0c389fe94234fe49e74a0d80b6449a505c61102c206c24ffc61130420584c7349fd908a2d9205dc6210cda05d4cad80ba93f71884a1f49f387c631524f8c0d525b1240638689010ef9279e310941e93931a9ca9149c59b823d6c1378f12822f3d5c71681171b91054e2dc8152937f2cdc5b28a9d02c631aa3fbd3ab0fed26f62d398309363030c2b990c902663a324c9d6b3258a1d849cf492bae7e470cbdc4667830e0c54333843f125618d4904497d95c62bd457886ed8ed625f2363c6ed0d8d262e2c0963092f716343a09076866b371419a8f768ad325ec2b442af9b9e36ec1578da892ff00046e7497b8ace17c431e869892f31da45b3497592ea01c403a8ae292eb29e403b8a2492e32d2c03b8a9c92df009c5a5496b804e2c7a4b4c729056e241c6a0875712cf19dc49e4965830e18549d44961801600fc7254571878215c24adc72905761b8c4dd4949990e009c5b1450bac2e1d5a244cc8f0a150a5682282951fe507ee244848b03f524f6394893c8aab155439949418e5226ea49ec7ff319124be70e8e790b863a0a496d8d31c550dee1bd8f18923f01640de83fb038654aa48ec6dd22b909ce139906120a609dc6fd410f821e371a489c7013049241e35286a719ba092a481c00731bd23fe1448286822b04547aa452d8dea14b2087ce2b021e3a7247ec03b2c1d2336abb929c918f175c24a4885a8ea1de48d493c91109231611a82330d4e531a44ac63f22bd224e31f93fa911b1904a1848858dfe1592439c7a32329218e43197bf2035218e43182551dbe3f92431cddb04a6380242bcfe504aa406a40fc81f10733fcc6ed82771fc9207e40f826b04da382240fd08904de380240bc249048e1a9400382369013091c12480111a7d201e8518ff1055e39ea3f2ccaf194233140518cbc8f6f004400480908f6319ccca247a38d1262f23b3d6530c46100a08ace9d022a371a139c2731c1209c4844427384ea09cc7004759854642a2378cf1905463e1a340c2b30e5e26ea316c72f0bd70ad4a4b45c5837e3f0a2b8c3c30c110b0637182c119ad15be370940a8a9f2014b5a452d8ab233da01bc0372c4d14ae18b83151465142e6488c970b0a3292274c7690ed632ea13ccb55169a15bc5ad423b84763fb43a08b5284771cfca3441c99c2e38bc2e18e3882bb1aa435b8756829f009c64140af8c4202ba05dcd350c3219b4a2740af8332072200fc01f01d6312c013884b1861007e00f80af01d602ec0a7827909d206ac0be86750512057441188270476250401f85370a5660542f7990c847709e400f8289017602bc075814f09d2057411d81ab27a2072a14bc179302a58e20aec0eb015e06ac0be867527a2007c1448297248e00fcc0a815d0a1514a60008f868a170a24687870f2f361ffc43444e9804e321c144847f2ec213a41ac882717c913a6144847f03565dec9f68125248e35447b48c84829f06ac1448671109617ac0be814f09d20a5cb85924689d306ac0be84e902661d7a274c1ab02fa009c274850b1cfe1d0463d450b835605f42748027018631ea274c5a7281d0cc61508f18852f0a24721815d8ffe5f6a05dc01f051202bc07580bb0bd606ac9e893df0ae238aa05dc15f0356009c42580bb02fa0cc45248eec8177057c0d5828902ba02ec14b814f0662390a1accf8701ca3c620a7c6190b7219c43418823104e5cd46bf9953029e14a4285433190960be61448330852f463c41382f881d702bc00f80eb109909e62f580ae839706dc81a40eb835603ac13c806d039509e607581ab03960a240d5827927a24f7c0ae86190cda0a2478c8e2b055e634c7c387292e6a1d5a13cc28902ba186433685b90d06463c8cd962b0f464ed4aa098c91ac503ae0138c310356057c2e281ab051219b430c815d01d601b413c875b01ba390c23f87670356057c144815d0eb601b406e82f927a2153c6b142798356057c075806d051205743af829727a24f7c13c828902ba18643368d7f2a6213a213cc1ab05124f449ef962b276a52bca3a8d6281d70a240ae86190cda09e40af81ab118e) (ReplayFast.packedGroup 6 0x1c5c193870d00ea0ccc09080b72639203e10f93149007317c16747e7804645f47b947c38d1a163c38697528e43079cbb34637864e0eba106c199041a11ac407452d800e004c4af446f86c22ef2103c6892bfe081cb274457b05e455c022955e8453087c35682190d7e1f3c1c941e7a2e601ae03581e723f2437c114845702be009c3904457804e079c570422983ce009c0358c3083cf08a423787c3108e18548fb893724a24b8c8fc8c7108de08a48fb815f03ce1f0c03584570c2a24dc92892e323f229ac40281dd29da10b4c9a8c1718b21cc431b946c88df01ac11491f7126e494423791f90a5a2ef23f1c5f30fc6466a3e1c22923ee24dc92886150f864b8c49c89571266242c22781dd17161ffc20c91f903ce01ac3f3880314d616540ee86890ffe21a427f8675082e31cc3b48317198e1e5463087370e6243f462c95a11892038c87a4803a3ee24dc928861525c6057c24a817d080635f43d68a6b128a103418b8c5905660ae4a5047e7a3f208a48fb893724a218543e192e302be24d444781e718120bf453547c3845247dc499920300d61f0c8fc806b185d1f0e9398c508e0f19d4091804b1bde1b0438b87068a5b576c617409f80e20c9c04f437585060dd2237c06b03ce298a17ec4291ccd08a60ee91f900d60bf4402844f108e079c2968595045211bca3686370e622bf45d48ae88e6316e4cb046378c6e406217ecaff05fa079c51042fd95fe14b422781dd17164b1407187ff083209fc7b185950ed20c5c499893f127222ec43c895705fa047c9308263157506561d681948de7197c577452d944a079e29681e700d6009c8fc90df0de6057c390d50318a91bce0f3881a8a5b01ac0f3890c88df125413e911729050c1e2c4857d15c90bc60138c7e84fb197c3458495115211bc9f0422980d62b320f3c06b23f20774227950506ea447c47281e6844f2c042168ad08427111c83541e78e620dd2035c1e7044e0bc4109827d128a14b4192822900d61bcc183452d8f8611740ee87ff1aae1a244c8852c8de7062c0b094ab12966592183c1e7045201ac183452d90d2254c1f987e70ee249021fac487272a12a4a3243a1a2821bca1a3c0d3142d0bc6916822684fb1eb43e58d7d0649089e0359766842701ac40d41e780d65c820cacabd144e4b7456e414b847e111c80840ab98e22a3482b8bf280df44eca2b406b8426211c13e806b06ca165457e9349126e494463895db17e501ae13e83170426115c13e85952f5624dc928893f10f2089c03583f700de0f5c1d782f10b2a5eac49c8957021a2f2cbea9503068e07a4055406f80e20c9c17883ae80d7089c13e8b530512084c22b88471c1e01ac03c830300e240b404f406b862e51b419b857b075a20140ee85952f5624e44ab893f10f224dc928810d06a60654178807100de01acbea89b513722f2c0c58347015602e456a81e72a06052c42d88ad044a0e841c28cfd12b63bd44088ef287433f441d08fb0868f038c076919f17ce1d848828d3b17b90bc630a85950242027c0f48cb8832b0eb40ca905b20a6403c5e582f107e9089e109827d068e089a1d7c47f1ea90d1e1fb845715760c9c56d8abb047e0eb4761422796a6084c13e8595068e115c1d68e0f15762b6c11f822705665f04a8b83b30a5a3cca113c23f062e115c1d6946d0cbe0654808900d075e02dc0f48ee507060b3c1138fcc875f0c5c2ca97ab1272255c49f8879312a048417b8720868f06946cf427d84260d1c5a98803108e0d948fb893912ae24dc92889332532197c5288a8d14d60f8c188823f0316252ca36827d24fe056419b8a79064a0ebc8d887db14fa49043b08188900747dc49b925108ae62c41eb8ad7075a067c195884713b2062c93f83252e86383ca3697712f824a04a8b926b05060df40818cf70bea01749ca86a5063a56fc40182ce96bf0c4498449d988ae62c456b832b13b22f2c4ee946d2aa60df41bf80cf1db90d1e5a98b5f144a084ca36834708ae0eb4ba1832b31625dc4940951706fa0dfc081805d2b7e3b7455d4b5f96a641245124b538426115c5a6d7c11dc6383a56bc3f71832350a56ac1ad03d2414a109c68b042527ce18b8b4c89471104251434387f20d0a4c4c3eb13e5240e699890282471f1c5a94037824600da377d21f0ddd15be29b856e92bf55440bc438787360e1a253c6a5094d0d861a9836089a3006426844dd864e137245bc5bf23091bae3758ce481431a2405044d7888e135a173c65b05cd21862c988608abb17f42ae48af916e22ba366c95f1311145e28b86cc87bf009c1ef4a1d8f5a1f2c5d14a179b6e0b3a109c84d0426285c8fb893724a228745478229174e2fd250ed1f71272255c49f8879126a445449992030ed249cc1148a6b062e1654930844f0ffe1e543848737258212546be84610f5a1234416867718b202fc62485872ae6038c62b80691ce9285e50e832b23ee24cc50b97710ef232fc3b58bf506223d7a50ed1f7143a24ca561c47f1eb5287645d8a1718520c2c1148c732ee2113c0ee87ff2a2e32fc20c80e30ed62fd413f823f05f9285e901876924e608a4bb8844f2a2e31840718ea88427285c50e8aff0426288632f8a2515de2b6a109c21306222aea109c32b0ed25dc41094a1f8ada162409e80d315d12876114884c942f213450e830306162b1c50b900715ad))) (q (ReplayFast.packedGroup 6 0x47844a1427b84f600c213ec06b14922e0a13dc68b0cbe01ac24a860d005a1a4449a9115041609c65d98aef172d062e2ca865f017e1cf40c48c490a3e1d84b024097864e521a018c4950c1a00b401890e1012e2b3432f84950c1a00b40e990e11266025c49a9115039e056e0848270812f24dc9288935111e24cc08481d302c2061c9d6987d314900c6035849500622a94c348d7c8063125432f860d0d2224d488a81cf031500b624a8031005a1c8442390e112661c2c54740518cee5062016c031005a125453d91e3005a298c018c15b092a183432f803100a2059c6c58931085264c43d69513012e211c3ff809b04f630f46148a4f05ae32c442d8ca284f7302452782d718b2216c62b42418212074c385824081372b6c61e8afe812f125479490e1126604240e9928918e101460168031092a056c87089330212074c9448c2e806312540ad90e112661134018884700a2362c21499312a26025c17d83fb1ee2112c61440978e162bfa028c031108e12540ad90e1126600b4026c70b18a100c624a90e1126e4cac016803105f6602c1fd805102ce0132028c03107f60bec24a815b005a1834345944d12622134b1f96b30b5a609c21098d31bda309a026c7d302b207142108069009a1c5c7be8f271c923ea2026c60d0b8630dc5de858f0e8900c624a815b21c224d488a80311b1609f4c98951280630e6c24a815b21c224dc928893512660424016860d04f651344988c4f0cbe445430685c70062120c44785b703a616d433d87af101a10bc4e78acd10fa061c9d6850f0136013404b805110d909ee0169199092907ce06780c92f1e56fa0adc02d092a0d5c1f8849303e6211c035865f17662e5c0ad842917060b5c3f38b9c82b718344238bb308022dd413d832b05ae1c5c38c815a84f72dd41eb8b8304460c6c3f08769088e49cc11f87c3240a26045ce857d11662e945b0827a88031f844d38769088e48142b6857d0b1e2e945ce93ab097a0224311840083e712542498167005a0d5c1f8860d00d6197c34587d330d2172449091151236225c49a89730d1e15b45d891e70c6a10ac21681f306563c1405b963f037e0502215c42b1705124e016854887e31834035865f0a921a4449b925115564b8c5cb4357805a1254035865f089a124c17d980b07f64ba41f8884709020c0c21087170e32145c0b3835708522e0a1abcff31e0242241ab835d06e24204856834b2f5a543c413955b253a0a1c6b18e0904d62eda28bcb8917262da43b487c287e3124cc0582fb005a1254306806b0cbe1f4cc34851702ce172488a891b126a25cc2bd892507e25acc2d6870128b220f4125457b8d1a2e7a28bc06b0cbe2e445bd8b89085e5a72249c06b0926211c5d98495005a124c2a487ff00d615ec5558b7507ae183432f8691126e494493f85e92656059c4988aed126a4454230893912ae223c49992030f5a202c0358769062220c41d786350ff210a4c52851717061e545278589174115ee0168549092a059c0be89310f5a0dca2a4c06b171d124e016817d092a01ac3e998691afa2a94a2c8aac87e32e4c5da97e1170d0e3e55d88cb15b509c69448ada84834a24639402d892a09c487089330212074c016824105e74a245354271805a1c82120c2410c1a197c34592d123be082a120c72103a60904456844514d50906306865f039e4454745420b87fa0d04226919726224864a58921b033a0bcc7a991ab109a256cafb90fd071e06120e7c341089a0fdc988921b30fe3d4a0d8c4450bfd00b601681b103560ff424981cf06a6125487089330212074c944849521c224d48f4893303a616d432f867b004e31cc4ed89d71796114440288472d121204638832b18120ffc21797c304160fc4797871d0fe61ed446882410d45082e0e9820a836300b40d8420b885e082a0d8c1cf092a4384499810903a6124c94490e11272255c49b9251265624d444789330212074c30685b50cbe19ec6398adb1796211c0b081871afa2a1c9d68c71260227e40d88aed1022038c47d827104ee315c3c984ff0a924f046304493848611341fb868b211621349878a1d15fd073e2bd83fd092601ac32f8bb3172e2dd42288805108e08fc188968909022ec41958b83085e1cfc8138da72e3e1d6c8b181cf173915ee249849503171b44035818a89270fdc035857b176500b625d802c890b00ec01c8398805b124c24a860d00d6197c016846b2afe2e5c3f089ab134e1da422392050afa16242c78ba517423db45ce402d892a183432f848509261a44499920306a601ac34f802d0da301ac5cb469fa4e62a9a266c06b1761124e24a8243164e20bc345884d07ee1134035930f143a2aaa242c82f06771a2cae6418b96ea55ec555407ba51229ba028c8c306762162016d1f7126a4454230893724a20584306818b036200b44a58d7d0da224cc2da867b0fc21334491805100f6219443388f1124e124c3de869f2b161212456d30b28fe286a454d82f11fa071225dcb2709290cee19d84ba8e432904035c72125be01aa3a8c75127ce27c217ec16705f9216e0b3939a8eeb1acc35c8775149920064009272903706649ac47e7ac8a1a32395c0ed0e5505c689f8d29072504860449923264e188c0cc921102e205ac1fc8120840f0c5c076811e8243081c3f3407583ce009c63c8a731ec624fc43c859517a2) (q (ReplayFast.packedGroup 6 0x312481d81091216255c1ab818a85e731cc6cd8a8e85db111462e42718c2a03ba0dac19100ee06d4138801b088a2b6a120c2412a3509c632f8aa91452366c56f41b580ee06440b2c1d30cbe546c4b28933021203a4179415b8a6e61d203bc1d305da05941eb81910cbe01dc034830702b62b1421783af060a0bf20adc65f07ae01a41838271005a056c17e87170656197c1eb8069060e09c46ca81d300d6006c0da966b00aa1714048803b1db906d6184813d0ada06d2184c13103ae11142c78ad283af3e7c799825d1eb1056e4028a3b0c3601fc04283090192122c081934b27810326ba1961280ef06440b283d7019201dc5628271085e2014b4484ad09c20eba03bc3d703a600b432f925f2a3625949298307126624d449c80e302b20424447895702b610bc5db81d7088a01dc8d88c0282b7074c32f81f108fe48ba064c1d303220594016832b019209c440283272d121c5c17e892907120e2c1be92ab2476182c0ad96ce864f0b4c2dc861b2c9e186c195868b109a5b841849361064e24a419ac38907160df49559774864f2adcba58ab50ed60b9a184c61b006a1a94ca2823d06fe4aaa064c19102ca1a2c4b280c901c61c5c17e832b109a04dc402968901a624a41be91e50825032601683d70cbe1a2ca8d896524a624cc0ac8109019108f601a80e1031d032607182d30b72186cb27832b2e86074c426813f026e20142cf80cf019228ec081802329b2181ca2191d106120e2c11e430983a648ec955837d047b24a411e43078c2a061c445951a82cb074c0b282ed886e114492f827195522bfa0ebd28905be0bdc0c48c04836b1a4c0adc15b126505960c88b8b100a28ecb44802d064e0cac00d8165036a0bf41d981d70f6e0c2466b41d7873e10bc2228c08836b0cac40296892e8600b42dc81d700d204d403f8085139a008c89793ab0ce606d41838ac5085e3e0a0ebc02d0c364d840eb8ac5085e0e7c5aa8ab083af18540c393a904e20bb419a416586562014b44802d0e2e00d430d86a70f9a063cca281592a5a0a1c8c693ab23a2059421781d6864f1a2cb1f43098d4e0a1ca96806f082506d632f86152a3624cc49b810924a206d2138c1d30cbe18540c3951b04e24ea20ebc1d7176d0bf60e9865f1576546c499810925122f2a0dac1d3030e4eb40da823d05db0f8c0788c6085a30b1c16782850ea909ee1c186a10bad09c64998109047b03c49448bc6842b2d7c56f420b812a4b1a0ebcac5129630220eac383318905be1a083cb02de005cb38416fa4360a14141834105a207541c8839302ee05bc3e6914c83ab486c14192192e8608b411790f718dd073e29d8d550a7906463458d66831b03a4acb418582ea18740c2819d0b721a1c3f485ad228e46ac12540e78b121fd46f197aa817b0bb47c4404d9ada47da016c005108e001424a802d017a1ffc306865f0d2224d4447893301ce074c026816705fa24c44a187ad0bc630a45278cb081cf001424a802d017a1ffc2ca860d0cbe1a4449c8957126a4454447810d00d61a2c5c78271134a26a45d9816705fa11343b4872b062e498449885c717061e545d286c90f5a1ecc5278737174243f44a18c4909221cec31e952d03ae075407180e726fe0e94b0040ef981230f461440bd892a1834016865f0d2203bc0028847126a44540e780bd1b3600b42ca84950c1a197c348893f10f212ec57b8c5c817b197c01680ef1b36001433b84950c1a1a2c32f802d021a211c3488935222a073c0778933017a16540e9893f10f2042413d89450ea61eb4ab0848d29ea02dcbd7853f0a86165c27f941d3136319205ec02d01de02f432f859503a60c22077c4950cbe18340168005108e1a4449a9115039e197c03582708173004cc9f4031aea61a42002c4950062059c30680b9289a00b432f86911e5224d488a85c71272255c49f887912621eec4998a0901d2178c6cd83170b2a4ea408f894718e206440c696b3000a1d8426a8796817312540188167126201acc32403181de313c1058b8b005a1254306865f0d2224d444781d32a860eac49c8957127e21e449988bb01de00c42ca80e91b3653d49d480b90322063461783170b2a5acc2d68761047a32dc3ca82150e3e22e44e9885884171524077c4950c1a00b4193865f0d2224cc08494770062082c96880ef18e10c9e07784cc84f7178c60640ef81de00b432f8d9b005a125407781d30b2a520c49c89571266242c08483270062082c968880508a209ec1cd83578c4655fc4ee8c59062e5da40408c61097a0d5a1cdc02d04fb2924604427b892a00b42ca9483127e21e40c5c59518ae03a404b8bca81df1254306865f005a01ac10586911272255c49f8879126a241401892d1100a11442ca86d104f609f418b80ef097a062c25e86232afe26ac5d0808106af5e5c2cb876128f213ea077d2d1100a11441fe810d020e0c5c2ca8ba501de081c5758b752d1208fc13b8eb284f700b42ca84950c1a197c03586911272255c49f8879126a2414499890b04f62e7428e83170e322e843cb87610a06165422894430c0615ac071809716e909ee5d288371739082e13d820b00610c9e2ca860d0cbe1a4449a8905064d082e345865f092a18343488935222a082c1ab4327817e1cf4a1c832686af1254306865f0d2209061208932864f183432f8691126a47a405f873d1ac2) (ReplayFast.packedGroup 6 0x49a40d186050bf617d48fc9173080651b41be837f100a11441d697c12a2e541493581dd08fe15ecba181050ab24af428b849b12524c0c5f68075163d016603b83f72d6611fc1fd818f09760f5c0c687e9100a1144343814d034e042cadc95df00c601641db813727da590c20982b904ce537c13d8f20834f2d8c6658c4b085a0c441d7410b87ae06343b081a702160b44494967f05720104069967d2a5a0a5cbba42d1834e197c2bd974300d20dcc1cd82d109260cd476e863d22ae00ec47e80910bae5444305856d0d2224dc49c932b12ae12a418390d7173a1c6426d44a995fa2ba41888188892701a401b813103ae124c1838a1e8927163c5ce42d18c364c6c128410b8af60b44249867301a60e6c494813722ae042c67f93ed018a17621cdc3730735124e2d5848903ad0e6e33980d306690dce01c8296866b3b748ab88fd0bb10b4608197430c36094449491572a2a45e41ea8385180e48aa128c08500fe43dc011834b07a9069e5b28b0f153a1974188830700d23caa0c7c4950fa605f419a802d16ca2cdcca38a9c829b0f5c03b83f707f60634b59847f08a2063c25d814c831b2fb45ba8bbd163e52cc55d414dad661fa4343814d2bbe018c02c83b727da590c4ba8dc71b9a36e46e1835f04f50536b5987e9100a15ec34385b70c360534128960d034e0ee40c692ab2a8a0e92128c61b0b7216bc279915709ee451cc28414d8c361fa4343867323621ce40a6839a831f12543e9817d066a00b458f809f805a28dc5878a9d01d2027a03bc18f08fe201422896890a76147c128840305a20a4403b863e85a32d7c5cb429185fa2cfa128c451100a5a2428f853b05a212a42dc818f08fe15ecba186870c3a0ff416b8327125206fc04181bd06e60a44bb2863d0cae124c41f86090ac2155c3bd813d016e171425681d304a209ec2f497f9126a223c0f8842d0c7f0bf463845e98c26162464944ad972e1c6425645c58b122d42249d4430c065672148c5b90ce664741484373925201f40418103253a45b4abb87a72a6616ac244877a86af2fb40168b1e866b2d8c665945918950b4640284512d1214ec28f802d167e124c587418f8bd212a423f8451100a15ecb44853b06e60d5c20185b72e4e0cd4b93861b12520e94a8092ab05a20e041bf818e86af12a423f8451100a15ec30e83fd0b8a0d5a2f4c80508a25a242e4c51d0a3d15ee00e857a864f187419345c58c3a201434386730e6215243f181df037e0e6e22b892886e714ec22888052d12147c28e84a908fe040c1cd883f0af60dcc20185b72e4e16bc19a84f38c360e941a6952d09e612fc67b45b7812625d47958dcd04ba36f21b9c4a908fe1144343861d07fa15241abc357064f0dcc193457b8022002400c80c88a9310ec29189292c1e0c9a29dcb7509b22f2a291c43b0c3a16e40df912912b90e6e0838451100a5a2423f8e9886af0e941cd835689531c5c30d84a88a3f2fb45d6849318d9147624a802d0cb22cfc51b8d9b161d126e30285f532fe638424d84f28a2f383c14184512e86362401a87510f45143ec118267938a09a41338dcc868f11444028a3b06565d0c3439351269e1c5c6c480350dba1a9436b834705920b3c33c972f2b7e0e5c464840f23a25edc2a743f588a249a4a8b97c10bea068c2eb83f532d11386707828508a25d0c195977124d25f0408187770bea068c352923d2b7e0b42266c071060d12ee4028451047a00d436e920129760a5a256c23f062211fc80a44a988a24d3c11e80352c764aacca2449388fe0bf2128c3fd1e6a2b0c12d82511b9a3c8404180c5064d085e5a08a3916220c5c10b44918c360fc2215c447062e3d5a200ced91f1607a471c43f1aa62459ca9743aba94e2bfa1d2d6ed04c90e6e33992ab2a5a5684141800b01b2200c36f82d086e7455cc17960f0ba6002cad092aa86af187433992ab069a175c0b990d32c2a200a1a6c34d0952010c168434d81b2200c37082d0864f18748ab833d0bae4aac0b9999121a5056ea96861d067a48ec8ab804728120b1c0ad82c8856700b40b2868b05650c267f78d50856718742dc884d04fb067434387e91e3a16b20d0c34d2c9506362fa81a1263603220b2cb8b100a11440c2802d0d1609f400d963f00f207649f68297008a00e4005818d02ca5a241d98445269e00d436c8ac906a23f720c6d6b32bbe0ecc93b8be514c65acc3f4802d0e2e00d48e8861b2c1a12f4c5d81830ada06320ecc079100a114411e81d92d120ecc0da82b283b31a1c3f496b306d60c24a28962b036a1ddc1b783b3078e5784b0681d8861316e41b982b307660f1c78e95e10c36076613d81d88567455c159952d0bb109f65c58451316109ee5de870d186d06d61599148831755fc0ba861d211e304c1cc83950c7e121c116827b2f5203220c2c1b507fa00b40ba861d03162e2c0c28357005a07543d6827d065e0c245db832714a10d5e0c2880508a20ff40ba95f12afe18742dc846b250a16c46c187df28661c5cb4481d5026a04a4a2187cd03f61efc11b8023076644bc5db8673085e2fe47c34327885e148a13ec27d14d507561cc81d50729062e0da8b8b064e1144402802d030a0cac26c818a864f06d434583fd2c7d08f638b80350d4a08f2184c451100a5a2417ec23f088a60ea0c5c1d30cbe29ac5e583110b2a3d8c07489331272)))) (q (q (ReplayFast.packedGroup 6 0x11341fb83fb1092052454e41bd892a05f4a2d4115822a007a0a4c68b01d6089c08a830f022e112c7ab4117954a10b45564115943210b4513407b82c21844b1181d326022204084807b21b60fd2066cb1f1576588c5ba408f945a28ac17e8a30800711ec001408bac9e3a6202dc92924023a62027c101219e0442015c107081500a60838e98800711fc00183fd06a601641448463109200a41bf8389071a4aac209828300b6022c04789292bde37247ab8f671e363e5c7bf8f31005608943cf88a5115622c446088dd067e10cc0a4804e811f0924123824d0e063a14031912a81171c5c97090cf2ebd016e1c483fd00b265fc01c92e10c3e022c1d28e8480530164424800306a60a24231805b011e57bc6e48f571da63dfc01480cd044a3c6c1c5837d1f2e104c15d82b91f26045cadd40cdabde229445588b111ba10c421981e5009e3cc467395ff1f2a0b8c74f404f9b92013c16e8f951ff61de48aa90cb1f224db438c8317249e2952047c05b00b2212400183fd07ae023c1248ce719ca091c126870300c644ac24a80cd06fa104c15d8782819b09241238063049a1c0c8958211000e1a94aff8ce5072e0cdc06681150222178497084b10a1d0456512816104ce3b12066d5ff048e085c51b81110bc23e045878b650fe20d1c54b8b3d16124ec2047c05b00b2000c043808f0c32463c69a807707020d341418412811f0164001805b010e21241fe8495011e0df43748413057201d406681170222041cb4f8717115e12b405f844b05d9033651281611d9636e412d8ec6811f24a4b73871710060b3c8f584f2810f4b84337871712520e2c1be822d045e463c327841309620aec15c854280b7000c1fe805910923654825966332fe016caf78f311eae0b6c74f405ba096598c6ca805b06fa193c24f405ba0964b84a808d951dba01d2001c47f010e016420188490d160334047805b000620f41238523219e04442708a7b0fa60dd426d80eb085a2ec424d8a6c8007016c02c8403019a023c3e988490612021c31097430d16000c91881c72bde138408d819b032e045c01180b70082010c4b0934f09f2347202dc0590806033404788490c4206fc0de800300b5023e0438621064e19b41d2405b8d161384af780872a02598c24a87d3023609948ab803b0472424c3548ffb022a440c05c808f06a2016c327856a84cb1f4caf782cf05a25854b17803d0b7e02e43f69093269a04562008b2116363fe458c408783c20452001c0cd00b2100c3108683010e39bcb27839b064e19b43af8d3504ca000c494439b880601643108087038e066c29186831cde593c06688490a2e04441cd4517880618840e3819703361a0c737964f06125d0c28b871712520ae4020894e8a4714540804517880618840e3819b0d0639bcb2792312cae145c02087668a2f24a4b73880309e7010cb4f840a89b71f4c53d8a3d0936297a043c0cd00b2021c3af916509ce34d2043c403037a365406680591092188434187d3010e3bdc8c884db01720b4401d82392e021a94354805b0fda0d44894864b06c7193420b42d1859e0d8cb0a8350810f100c0de8d95019a016442483092e863354043916d022a540401197e30b7e55dc20882d12cc618f424fd0ff08151006216816717622a147488e1687371f4c200437587362a3a168c683286e3a4a08ac01906e9033602c84031092188434596dd020e0334270849f037e04541688bf309e62c4c94d8b6889e710b458f42d185a22c8a24fc0590d16100c42480cd09c257bc310866f0d325b7408392e106125d0c341849f1cde48c40e381172c9e549c0cb8d4689c328b4529814d1489127e02c866f08061884341849f09c248f4b28852289c31f4c279811a893f3bdc337868301aa127c2938533011e34d400987d309c2046e5898bb916d22f044aa8bbe819b016497087170cde100c31096dd10921a0c06681bb037e046c4948249048e0934381912b1079046e20184572cba1a9435487ed116d033602c84030c4219bc34c80cd0a2e0c9c08d8d348a2f033402c84030c425b7408388490d061f4c28b8e6f0222593c200ca7b151e10041cdc39b1461145e3e9805908061884337869925c21a0c6ca84db09e713cc57997e289e713cc327836322ae0aec2a144f38822103cbe986550a4a0b3c01d808f0472004c3548350819b0164201862110920c24ba180d5019a13cc90381c689e7016420186210cde1a6497080cd093e34d43e985330a4e03543418d95011e004c26d84e189c2104c164999106a1138615c83630822103cc4444db89b60bf461744db8e2e12b225dd04b2cc512a612482470d62004c1a841eb943628a422381ea893711145f143f5889628fa1cdc31102950d2654e8b3f237228da1a3c1930892496493a4335b1ca111c467939285a32f042168bf681fb064c07e927480b301644264291961e2d945b387f1167e47ec3f0898124ae4b5a0d3cb2315222c0cbe38b14829b10b4075410b96ce2cfc51b8b0f0fc24dda03bc38907160df4955923a80eb0a44587405988a220142bd974300b245cca368e0f23f25414201838106fe0df41a4807509c20fd203ac059020a49a42fd91f922e6100ca36837d06fe201422883ad2f82545c70781dd08fe1a1c5f580752ee20d1c069892932de01da082cbed00d62c7a03bcedd0ef629c45b1407580b2) (q (ReplayFast.packedGroup 6 0x20a4425844d2e860fec3ff80290f8e1f04360809f076e5fb4be28705048a193c20b856b22da0354c8f409f8f8245d414297430f8e1b043f587ff0af6065420b83d503be17d487b9545013d06563e09175050a1ffc1a5840f0e621de404f80c5305e1c1a04fc2cf2f3a03540bc91b080530fec8fc87ad089a0f5c24a817d013e00b401480cd91ee2e3204fc17d23f22cdc014c09f076e00a204fc64f29be455cb3e854280531e9453b87d52f3a3fecbcb80288117000c3ff8a4f00ba0fec226884707ae212c8fc80cd23d641ec0bc808b0292052c33a83f10c361764a3190fc811701748fc80cd23d6000c3ff8a4f089a15ec06c97e30a46017c42583fb011619d404f90fc8117000c3ff805d089a15ec06c97e307f647e4423808b057608e4c1b81639ff61e0a066c05d23f2000c42583fb07ae03340c6414b892a00b45b98ab90dca588a0a4cb03145a2c645918ad916390336001884700ba47e4184884b07f63ffc3ff8a4f089a5d0c0a492ab0c9e104c20b90fd019a0aec15e86472caa43ac1e097c5233a1c14a5f8c6902963694049815b84f6099c790414b810e00b45308e6918710526001884b00ba0fec8fc844d108e0ee41db80cd0c7618f433a952d1d321de47fd91a922aa1bfc39685650c4a13bc09540cd8ffe293c42390fd0e9e027c74c9201019a08e401d812b86223caa04fc2bb057a5e74248808b82fa3b74043c09f16c5017623f805c80c30314401405d80ba000c423847b010d017602e91730805017604585152bfe000c29181072cc6018402e8685108e11ec42584030b9216e430e83270c12042e2a889288117505c04540fd95022a2c5ad8a68811711ec04540cd858e0b242f0853526ae24a205cc4a906c6593a045c0030ffe100c425808b08261ff425487a502b61722045c0030806212c4238d510ffe022cae38ce70ef2125c7fd86fd2352455437f80b92556193c20b856503be03343ea861d064e152407e81af059d03363ff8a4f21fa0aec2d98081125102e6be983510016065c11c8609038624a2045c0030ffe02e420b84030116033207ec61d0ffe1d3c3a988270baa64340dd81bf02e64bb4a6c80c881171934323861d01150336001884b108e0f5c085802d18da33345d681ef189502e6254840300061ffc2bd80cd064e02e441385d52c7606fc9a78928817319d430e82cf105a5bb44f49187236202e49b240cd8952000c42585c881572fd458f8b7521f62f2a03bcaa1044e03aa02ccb0f068e2cfa001c00300b249a42fa941701c621248fc80770156534c92d8bdd17e62fd45e58be70fe2111c47140ab80b2000c227807700f221248fc808797ea29442158bca80ef11fc001805924d2068c2fa941701c65414227974323f20eb442491730806033403b806d29a60a3cadf925b01e608b416796e7125201a404287e480ef0334001917300b247e4227840324d2068c2fa83ad282e21240ee808700ee125466781950c2202aa066c00322e601648fc844f080649a40d185f52a0a5d0c1d694171092033407e94d3051e56fc92d80f3045a0b3cb7389290256021401c877b1dba09e419a8b3e81fb0334001917300b247e4227840324d2068c2fa9417075a212404380fd066a05245358c59311e3fec2c6915503ad0526188976e80ef19b403b40fd80b2000c22791f9075a2124547931f18e50336001917300b247e4227840324d2068c2fa95052e860eb442480cd00da534c14795bf24b603cc11682cf2dce24a4574808512f9033606680590006113c934818323f20eb4424917307ae07ac187814b15b501de3418077061a0da2043d6dd25c265a47fa841306fe021a066c0590006113c8fc83ad109245cc10a400380b2000c42480fd0199046e5918b0316422c4c58a8f8f16310336036849507ae2c7c08d80cd16ee1f5cb1140cd892a0f5c06695ef07ee06c2066c1ab0199046e5f9806d02360fdc1fd81bd155d046e3458abb07fa053408d40fd81fa0164001884900da12541eb8149089a0fdc0b181b1199e071c5d841b1835612540de8c51038e2e3a0b1c7d316ca06ac0be8b67161e2cdc0b187b908963c220a4c059000601b424a80fd10920f5c14881490362071cbe48b98836331d40d88bb4829305240e381e5866a2e5a0e3c44b2c4505265d99623088a31ca07ec059000601b4424814901fa0fdc1fd8afd037a2b3207ec059000601b407e8aab07fa0b5c3e998690e321c5c7d440fd80b2000c424814900da125407e81c707fa2bf20e3c32b08060b5cad58717195e328446c870d062216142d0906e81fb016400188490292074c036849507ae03f41fe8aff29a20e3a07ec05906562124036868307ae100c3e982d70c421c5c0e38c5101fa30ba0e3c42d0f7251646ce9067215a06fcb27825d04ea37ca0a4c14907f62a720a4c3d70521000e02c800307ee0fec424814915762c7c5ba8bf3177a662443f4149800605240e381e5042e2ec40018149038e079410b83f7171e016442483f70d1610b400f421787ee016410b8c4f02be06049fa8880842f074c42483f7042e4a6c62842178cd610b484241e5838e05240018a41151a0fdc0c3805910921a2c075842d2012299a0e3c1490006016442483f7146e2c3c5b283d7038e12543af856d030e01c418780e9023e21c4084922116cd071e0c391d9166d052623f80590006) (ReplayFast.packedGroup 6 0x43dc66c8da4810f12540438b6301164382043c02d15f64ac45d6403d804a00ac8fc80290656000c3a9976301a626dc167402b8056004c01480030ffe211c1eb84030f960e04a8c884b007900ae009840300520e0400187cb0716009419587ff08f6212c20b81dd00563654672805b938a099c6dd82751e41004e001801300b60fec1fe884b08f60c9c1ab405b88f6004c001802505ae1c5c42583fb07fa45cc014832b0ffe211cba198992bde0a144148827059e033c069908306ae16e430e87c10f8e2f649b285d30376109432380b92cee032436084c700ce182407a81270dfa122485b90bb0efe42e2009c47b004a000c42583fb07fa45cc014832b00260c9cb3e8b850055004e0148003004a0cac413882907f65d0c42582d707fa45cc16780d3010e092467382472bfe093425486b30026016c29740878e2e0fec4948bd9005500a623d802880bb15942b384c3235100a600183d7109600a48fc83f707f606340148fff07f60fdc01291f900060cac42587ff149e01741e083b707864aac209841721fa0a1415e82bb0c9a191c0ef874f233a4dd478e86b3048a03240318625010e52fc0ad4087807263542ec4063810a04dc0a0859f19fd017601483fb07ee000c012832b0ffe293c02e867507e243f42f985f50c360f5438b834b00c605e402283731251018ebba80630bb1017601483fb07ee00948fc80030656212c42383d7092a05f402e802d15f605845d696231d8e0b64765405d8ffe293c1eb8b63169e2a7402e8087028215b4a41808b92662c3c3858b66810f2d8c1eb8069060e2c3a03ac0750206167c3ba407580fe02142bd974321ee0944064916d0776055a02ec7ff149e2d8c0be857b2e86033c02e80871aa204fc03a81f321ee56d2043d74301c6049c3ba81f301f22d64aca8b6680eb033c6a881f321ee536202ecb6302fa00dc02e8d5100fe07ca02ec717169e124a014c02506565d0c00187ff149e211c0148a3b00ba0774bb89517051e106420b873301ee0df4ac095bf10560b3a02ec0030ffe00a451d83fd004a0cac425857b2e86293c423805d0cea4b040438b8500ea57bc04581770136023c09b814101c615b428f8d21012a267c07a40959a422de45b58b6f2b162dc2047c09b02b21d3c33a83d700d2023c979860b013e025455d409f9572388c5b9409b834e2c72045c7ff258219d42dc82d3149e5dd48b085d9072e0b1cc6a840f026e05042aa8654810f456415e837f082501d600180290ffe0174960874f0cea0ff416980250656212c2bd9743149e211c1eb808708260af415d839702b2022c0348075011e1c5c979860b0a3e12b432f809b012b197c698408fb25201fc963408b8b7204dc0a089290e2e4d3c6c486f709da082a043c67506fa0dfc8b085d90e2e018ec6a892880bb000c3ff802914760ff416980250656212c527884707ae00f402e92ab0826105c87e864d057a0aec5c2839702f63a1401c81a9028224a438b934f09c501761eb83fd007a12541be837f005609246ca8ce5048e1a94043402980060094195884b0ffe293c201917305ae013c0148ce71b2a57fc12684a9027e016e3278d78809f1ffc5278675067a175487e856f0087011c1d04029805600a458f402b80ea00a6016851e804b11fc001884b00520ff400187ff108e0f5c012802b0f960e04a8c803d82962c7a015c47b00061ffc52780250052211c144810507ee0ff41a9880b07ae118caf781491f2e3dfc0a584330cea236c89c91771e360e24bba402588f600a4012838100061f2c1fb87ff082e077441385c919ce33943c1402588f6000c3ff8a4f00520fdc1fe802b03ba105c012809f2581009601480030ffe00ac0ee841706fa0dfc1fb83ad07fa0f5c24a87ff03ba10642bd9743149e0b4c1a9884710160a24231951724d649a42fa81830bf61814021882b057a6454ac08edd10e615541ba802506f6013c01e996715ce01c49ae8b62809f608c21a86d30115010e1a9828908c60b3c4018043004a0decc11843311b644e411586cf0da63eb2015c0030ffe15ecba18a4f00520fdc1fe82d3108e013c9608309013e193c20982bb057a0e5c963802b0492339c6ca8ce52bfe018c381960118d2099cb2184891e3d00ae2dc979d0c361304c86802b2cc6042c04a402baf3a00ac02d811109ce1594205405baf3a016c2739585284a159402e8ae68057023c015811109ce159204fc67506fe0df48b085d922b25e741d483a0809f00a400187ff149e0fdc02790fd25560df416785e1048e1722045c6d51f39013e00180290ffe15ec52783f70e9e013c209949506fa022a027c0030e9e00a41fe87ff147615ec52783f7108e0aec045817b06fe3a1401c91eb0c9e091c0278929011e4554016960101f9022e24a85c91b2a339412380878966143a014c47f005101863a99175128901765208a83140a29f2014c05d07f6000c1eb884b23f200a40c6404b97762abc5898b69275e2f02014c08b0006209c8ba8285108e01748fc830910960fec41487ad0ffe11342bd974307ae00a403091eb010e1f1c3e086c10fd6012c1e083b72f8a4cf4382864f082e31a42b586471b4a12247d18f9f0f0e3d62025c09f305e00ec02587170255027e167979d0c365bb2043c49502fa021c01680cd02ce0c4476540298116000c4139175050a211c02e91f90612))) (q (ReplayFast.packedGroup 6 0x3a8a015c18701362272012c01323f2004c001807b0d16023c0158025089a033407580ab006e01dc57e8071176101de2168077171e01c603880c480ef4a6c08b403781d601dc03f807118a20fa401b80e91d3502ae03d868b0056023c0128013019a03ac0648115015663e454640cd800611340d0816f293a4c4428d82111cb903260158a8e818b112c0748dc909763a7a04dd2511415023e0158013004a2a745b28a3716ce1fc457c927d030e217a03dc84d0057000c0098455109200ac01281131d46422c03d808f00e2026c1f48b8f189e0acc625409b900a000c6e283731d9e0764127408f80062a2452082b3151901ee012884915f6009400984550006044c424807b2d660dac1a5908b100a026c751802d03b24fb40bc83730202577c01f8045021e0ecc08b927705662f94567407b8006288c51382b3142900ae0098003022600944248311153a28dc0388b6307de2c3a009c025005601e400980030902212403d808f089e03145b58bcd148e4a6c5e740c597ea1f84062901f16ed03164aa8b74811f10dc55e8ab1157e4e4c4c291c921b6113c551407b963e00ae01580c50026009403d8311019229ac038808f282e49a407185f5030631cc6388769019a282c24a875f0cda623c6e891892c4d033644088871316255c6308d3b2dba316201bcf6f1b8a589c01b80391c5207a4767408f98e631c494d8b9680f7000c01280c5005603240478003004a004c062802b019201ec22783ad07c6559a03dc3e30d06290403d8d27092a1864b9440c995b62bf4064941701c602e457f40c9944a2bfc94d8aaa80572cfc01280c5153a00ac5b240c59092004e0098079010d02ee2239667175d02e622387691001023e11f8386802721340098003004a023c0358c6d151208fc1c38afa811f000c22888052d12009400d80b9011e31c205cc025002602e4636800302ca2e5a05cc0250036000c22888052d12023e222823f1e5a0f8c5554013804a004c5b140758896348202bc31115160ec4b33988101d251dc656889f10ee22f4180876109d25e5c64f8593012d009600180750b721874012819d267207b49578ea3287e09f403c884d0d0619b4047845700ae0eca055ca43085a28f203fcbb5085a2e4a012c0b900ea45cc001807f015601e45bb8b032c7e0094345814d16d102ae05c80750c3a16e4001884d0d06023cb2780bb08fa02ac1d940bb8cda18740128fcd115264da03fc075000601fc03c84812c7e11bc012c61d02ea02ec01291b1288d023e336875f0c3a023a03fc00300ea02e403f861d0b722134341875f0cda593c23e80ab0766023e9a7871709e21394ca285b10fa248aa03fc61d0b7258fc341964f00fe0314639808f18e1031698f871080ff2cfc03f92e10e2e00f205cc07500061144402809b2d125d0c240807901560ecc11e8d890e2e05b40b9907c815706d40c5832681531ec401a4075800601d412180a9109a27ec1028ff70696614a054c2432d6616b4045d5e12bbe20f40e24075a2e601d45ba8b0f14822e5c5d88005061e2eb44248621176649cc3b48983117a255c26b8d3b174a5b745d04075a2e6000c03a808b015601e4054807f96ce112c03f40ab890210dc054807f163d02a605580a9151a41fc65740a992aa023e94d8a6a80ff2d9c51b8b3f16ca2d44188835b272501d603a9173000601fc03c808b011e1a0c97086210e2e5b7408380a901d23a9474d8d0104c2593c74a408b9092022a03fd173090258fc22892e10c425b743bc810700fe2944054ca7915066184ae04095847e111480e407f8222365474c4075a2e6000c05b8075060601fc054809501362ecc5d08a41172e2ec42c6873d0ed21f842b140a980fe45cc5878a41000a2eb49708621173a1c64b6e88611749027e402916d083101fe03a809f00fe11f4ba1409f80ea0b0c03c917300061784b2b8247012a02a404d80ab00f211f40e9857b0fde027c0bf929b18e1027e5468a7d14d6027c39e9028815732c45478d2518e502a651b8b3f16ca2d4411f80e90e7a3ad204fc44907e9026e22888050af502568679501038901fe03a82bf056a0b0c03c800301aa01fc9708d810c4211f438b9447082605446a3819b039a36541d9408f8a3a2d8c6658a8925363332045c51d09b231b203fc84d00ea0afc15a807922e6000c22888052d1210640ef807f03725d74b2b910480ff040c6a3975d037101d60438621000601d42f0824722e6595c24084510816022c0e281cd219e181405491af0ad61c5c3b0807e811746448d79500810f000cb1f407f84b202aa03ac00309021144b1f92e10c425b743bc866f0d3214ccca740638b521c6ca1e403d969608fc386990a80570cd45b3402987f62f2a012c22d00121864336831d0749004e5b2865d0691000e1eb802b07ee47e4001884b004a004c0c640258052000c1eb8847004a1eb4009802b23f20fdc01e80870f8e1f04226832b0ffe209c031808b011e45d41429743059e033c14b807500b604c43ba86c103e6091403f877b1956161464e408f80c645d4142974307ae0b3c067829700ea197c02d81310eea1b040f9824500fe124a045c08b00c759f4062803b00c604dc0a08717311e1e0a045d175050a5d0c16780cf052e01d45b1805b02621dd436081f3048a17143bd40758af65d0c38b8d8901c21be499e918100ea) (q (ReplayFast.packedGroup 6 0x2edc009931b01ee020406e8101885a2ff206ec0031ede3e1cac38bfe81031134b59836b0696000c0d992e90b7219cc054808113be0ecc1e380dc81fb06cc57180f78eb619cc98d815d2e3e54d4b9a95312a5e1b0489081df0e521072072c0a3085e202c226865d00061a2c07283af109a201407b860b0c365b3c38b89351f0a223c38c81d303e20aa466f99551f0d03de0d98f1905420a8c7158f870eb6057429c953507e10396051842f089a1974001833b2d66039430585452d9e244c49a8001111e47a440e863503e202dc496955d0a51039600181b3085e202c7b78f1901ee02043ad98d71f0e46b407240f78e2e3e1413d826d06e253b455d40dd8fd21a1c7ef401390161a2c6b38012810348e4a28962b0d3602043bb40138026000c595801300062edc19d8a5901ba2ff4216863681731c5c049805a80271a2c4058d67067602e422a8805301e1a1c00180dd08fe004c11982352aba002402086a7050e5f42009c7610cba202c07b861b163e004c18c8a3681ef1d2c81a8e430e5e1d6c3ab80eb8ce65cd206ec45501ab000c1e640cdb1a655bc49640bb97ca172c1b740b9885e0cec22a8805301e1a1c00180b9075e02ec78c955d2e5502ee2dc82a1054638ac7c380dd0a6e14e434d956b0bb102e6405868b00060cbcb1f404f8006013c5c140a380e20cea04dc65d163e2d2c39f8da680af61bc1e8404f83a62aa4600804d158d00de04d8b3a804b2a4c6858b2c80272c945898b3306361f0a001c0130656000c751804f006e212c012884700ae31b466694a71759013e01b884b16c6009605180370006211c0278057017200b4012844d02de31445c78d0b1599009601b80570172013c42380bb004a47dc49992030e1649cc5cb4025804a2aaa05dc65f1766090457f40b980ae013c06680b88137342c54a40578176004a027c037108e028c34580130656000c8b98481086e0b5c075802d0cea487c30e804f0fbe209c3e0809b00ae5d940b6985d01aa314407e80f70bbe17a45ed40fd9342268c01140f7afca5fe2075c013006e000c16b832b090210dc17d80a301722cdc5a58b3f243e184c2c787e10ed2125432c9204804b009456d40d583c20a0c565409b8026000c195809a819b2a746858b0e8177000c33f40b9ac1600da051c01300060cac75183610901026e0698753128a22a416740378026000c33f8036810f0c44623407b8b0a1c3448c403d83a65c72015c02b29d100de03d8013006e1254036884c806f00dc01e807b00260cac00184811d4610dc0438bb115fa31c42ff8bf2810f021c3f8809b157663dc5ba409b810e025c0f28aaa812f021c3f898f70745018e896863d00c5021e5d98aff18e617fc5fa4037807a01ec01b8013109a01b424a80130006213431087df00da08a46b995ab0656120421b846b05ae1134abf916d004656fc14182c7059608bcb1791230eaa0e0c39395a3038a02d40c1806901c603d43f28087012e2e5c05c8b74812f1fc40e997eb0401021e6588ca3014632fa01ec07b00260cac0018b65109a1204226843716ce2cfc9c9898124ae2cfc01e8a9d31ca2c7a01ecb3f00260cac00182d70c421c5c3ef8b1f048e00f203dc84900f500de009832b000601ec34588490902021c6288c4f171e2cdc0e9801f089a493c01b408780260cac001807b090221243458087029a2ec4667844d0645021e009806d092a000c5b38b650fe21ee4043817d153a26fc1ee844d167d021e009806d092a198c16b95ab16962d4439e94070cc101ee009832b010d01d630e91572a8a583c19e4057aa8a5484167402f946e01ac544402587562a72009c013004a211c02b807500f647e4017407b9096004a017cccd15f631b4939898124ae6394227802e80eb45cc012c057004a004c4258bac80af01d40f3802515f2015c03a81e700f62cfc9398985245243648b98a9c8103165c24e407b80ea079cb05801280eb000c0098075105e0c2402b80250b2a01ec587802d1ec60c5c3b48937127249444ab92610f2a1cdc3ff844d258200bc5c7871906aa186c1a580811556057c0c04081810250fa03dc07500ae009458786f3172d01d60128013108e2eca02bc075004a29040f38a36804b004c01280cd00ae01ec40a8013000611343ff802f0af6025a03dc05700eb004c4258a8880af015c0018013019a00942268ea30ffe00bc181857b00ea00b40b7807b012f07dc074844b1d3e3dc4b7796631e62097c6e4407b8cbe074c628859501d20db4acb903b023e2bfc0c1809700d24464651407596ce03a422585e30b2a3dc443889512c0e498202bc013000600940668a37151e00b49d7844b0cea2894226824303da4abc30e8f711efe298c22b998a804b004c42580d5019a0094017843700ae31b403d8b3e80af064c02b945f0212228c49989871ec649cc666405783262d9c5b187e101362bba012c0d5019a00946398c6d00ea2cfa012c1f7004a015c05d84490cbe0bca012c02516cd015e0e9936b0212228c49989871ec649cc02b40d5819a2a3c51b94a714d50336423801281931c3465040c5ae0a5eea017c003005d02ae345884901d5026e31493d2811f2ce40028c4c80ff193c0e7841280f703a43cd40798b2a4eda03bc8571c0101d6074859500e901c630e85b904f900de638842d185d009607480b88027000c009802500f2) (ReplayFast.packedGroup 6 0x16e430e819d0fd6182426386b50d6619d486a8112821f039c02185b90c3a06749b194c30fd61824263882701471bbc35286750b72175419e816d037e4bb44948bb7014614dc49e8e3e81471ad43598e43190a028a021c0032bae039c2dc861d033a1fac30484c700861ad4359810f059e0b24053811383da008a087d21f0cea01d2021c7530006039c0ce861d0cea16e402182bd104e0cf4087969a8087209c3a98003033a187433a85b90baa0cf4021810fabae4d8a082c61d0b72067439687330fd61ad435993630c121954bb284c701624ae2080d6b310a503f61108dca81cf19d40ce92cc81bb18744348cf50556352205dc0bb055a0aac71a40bb9c3e0ac479140a9851a38642e18e5881370a9414c8ee90b8640da047ce3d1ca609b472d4037a4160a343c740138026000c345844d013600944238a5d2d662014613803707f611fc5f980fd01c202a40ae9535092a023c0be80e6815311fc00180e10eb65c7c8b1867300b60dcc06e4037804a211c00981010006004c0128847100a2974226807117e600dc89d88c5015100de01b8b39153e0fa408740378006309c05c8c4e804b11345c58003004a00dc1fb8243232e486c98894b1009e4c3c3e488ed046d00de012844d1716000cab8955d21fa2314a964025971600941fb834107220e4c0ac87ad0f9624c424a4025800600dc5fe8037004a0fec00180bb165500de0128b8b006e12541fd817d005a11fc34580e1104e0d5c59b80e79a9a537c1dc83bb076e088c0738d1b09be608a01bc02508fe0fec5c591f9089a045401b8b37089a0fec23f81150ffe11fc00180e1104e52fc1db81050e2e2c7c073c2231e263c8412e8f0e81c311fc073804b80960a7c1568f5c80973c4c1538f22806f19d43ff8003006e0384413804b020b1ca42e8404b8e2e09ec0258f8481c311fc6a680031c86039c025861b17a6548414b91b080971c5c13d8ac3053e3c8201bc3d70d1602e40c64025820a0094016849502fa2cdc20687ad29e224c2012c10523f2000c01b804b0176009458240bb82262eda025cc0116f62c949d78ac0806f04145c591f90006012c01b87ff06aa2f9441398d71ab651d4207886880972e2c22684810cea16e408297430ffe026c8fc80030d1602ec02583ff022e64a430d83f1104e635c6ad9475319221a4357840f2dc603841e58bd3234e21ac13b82ae822f1c5c13d8f851e4209ac1558dcd025e38ca05dc4290cea2f94413835506de02ec1ac834b2a4205e208ac675082640d4387834b104e460c8ac4105822a125401691f921c224cc082836f22662f9208acb8b089a026c240980b033a5d0c3ff80030b72187433a95890fbe30440948135025e07ec8b6841928ea195438b8115226234e208ac8a1104e1c5c5f2810b84f634e201bc037160d03f68d082332aba49b402097d1026e253479588af054a03561548f86817310a41118f18813702e408580d50026211c0018c2714ba2fcc04d83d708fe045432f80fd08520c6c7aa40d58172004c423800301aa309a080c00516c903561fd800314ba211c038832f020102e622680b907ee035205cc0b900062cac001832f0172045c59b8003023e4da4ab88233046a5574bb08041024612549138a3703920ac4a8e411f823e0c6458f411faaca28b208bc0b9022b004c5b240fd94ca2b3c2668b90817303f405c8003176e2ff4089c06b158a0db45c1410f9e2e0dbc5f283731b8a09bc12a8f771e5a1bec07040b981fa11340018b8b01360f5c1978003005a19d479e810f0c3601ac34580b9031904467128e2b053e387a087c6750ffe06cc1f88d4d104e0dda07ec3fb0137113406a4013821e0cec405801300062974088833b08aa03f4009880b000a0fecc05809b0901022e402808b301d0446345818e821f202c009800500062caa085c453034a1fa4bab8003226d03f6345880b01fa45cc009800327ae063a07ec80b002600140018b2b01fa000c52e8013092a202c00290e112662d9c58785e3146d0416583870b167503f64058013092a001488580fc820311343e996b3100a000c0ce91bf0b5a0d2c489870108320784080955d29465f42080c70f206a458caad92db2072103488d827a81fb5f8459b40a9882654b41a580a881ef16e433980d12da9039e37883ae81cb0aa471540a39c86468c3874013a3f2202c0c88012809f44eca3540138006013c59580a3009e004c1eb865d01ca186c5878b1f12e20c1c54e40e5889a004c051833b2e865acc23f880b000603f2054c3850151004e22692e9009e004c051800301ca182c30d962d0a8a5b3c1a5893726560cecb5995b91226039c04dc3030135039e405800301ee039c3ad40f780065f44ab6870e81cf19cc40587230eae037435593ed1f8604ec58f8b4b153a1df45ac40e5889a4ba402780130146202c00181b301ee0cecb5980e531ae609c89a93d1047a0dbc1d98b1281cb5acc001880b089a4ba407e40dd8e46142a054d3f7274d02069b486c2809f000c072804f0c361c5c89881011f09013e405844d0102028c00180e5009e5d0cb59876108fe2edc0d980f70152305439e8f5d1e4609a407340a9800606cc40287e90d0e11342dc86730152016c1b99147231246c404840818006028c0728bb701ba020430d871722623dda06ed58717f9020640580a300060394027844d25d2))))) (q (q (q (ReplayFast.packedGroup 6 0x355443787ff050e343c33b80f72cd90136625884b186200860138b36803f003c008852c803b10a400f400f801e0084503400f823e000c06d80c1090e003c35c801d0d5601b4c8c80d701de0412010c11f0006267406d8a0f01821ae435e8021003a004c03589dd135606140e9895513aa0d44509804d08a226546ba86410225036e06d8117140d036e4ce811f002601ac32f884713ba26ac50997e721f615b43b08a4c81830304013899c8183048c0938103090e1ae4355812b13ca280c001801b02621d744fb8849138635cc4c780db018225ec743859d091e27b2098c123024e1ae435587571b0104ae4f1812300061ae435581270eae36044fa801b020621246b980db131a04ac4bd859d13d5047e08f899c8257121c50089f5131a03046bb4127822e048e4ce8027140e00b44f14117824635cc18481270006007435c87ff022d049e09389990ce26452093c06b1339048e4ce8847023f009c4f14117850e045622787a882270a1c48440c581d210fc06241058eba041201bc0370a51043e016801e820b1ae400e82870195040614380fdafa20b2c00d40ef8206121c24598a681cf421c7f38293207d03760008f871e820a2c7aa40cb859a358c00d40a38c1a1964348893f11d60ca4817993108e9010e12990248037006c0218b2b004e303c05180cb10923092065cc27029a2ff2051c01b1016640a00dcb2b004e303c009806b18122e0c0518c27088a01ac5c181d3249e30a4013801b181d028e5958027181e004c0218bfd00d6028c2ee8b831812009c607884718524a4c1ed8bb6814701ac5c1865f004e303c42380ee80872cac0138c0f0146010c612806b005a197c5c180cb243e211c1388ac48197009c6078185184d010e0518b2b1812032c01380431fda303c06e8b8312aa23e206eca2f004e303c8b9884924d22b14c7885f50306058406e926f138e296206eca2f0c1e16d44408883252e445460e93892dba3052065c0a318123fb45958027181e18640368a5901962b144248a2f18521fc425c8c1d2dba1a5c60a40cb9fda009c607884922e630a44aa8b8281472cac0138c0f00260fdc22693110682486c6128fed1016090c240949d227a0e44051806d065d028eb129043050d01d6bde84152e5901962bf84410e5618a431396990bca4f52021c495181e009c5944017802e1fa40ce845b2ead005e22d87e90d0e005cb5b819d2c1a646c02187fb01ce19d42dc879d301d005e30e80e70b7227bc2ad87e90c3a1a1c2dc89ef008613248a3819d22b619d41a28847243e5acc032877719ee005c3918075065a3592032c7e9033a1a1c30e85b908b61f72030c0271335005e90f867500ea0fec02180e7033a18743ff944500ca005cbf182c900c2028c08f874f0e921b1432395c9035e1b0410d8105125202245ec4017a88a1ffc0218675043a005c06590eb2f69005e13f8065243e19d403a83fb0086067430e84870206646c2e98685037e57243ed801704961b146a8892901c626bc25189c080cb51143ff83fb008619d4032821d056e0a1441683330f8e1b04081991b0eea168442940658ffe067430e80a30c8e047cae483fb00ca034e4b58bd080cb039c3ff80a301ba45b40ce85b90c3a191c08f8609098a0194a22804321d6194433a882d0f8e1b0439a921f00ea0b340f086c503da0fec080810f004e045c07e831f022a044c5a380d30b2628d208fc3bf0776104a032c0650ae1045e1fd861d0b72451c3af9736822b151c08980d30665044e3af8488821f191c1fd819d0c3a16e408785470ebe5cdc30496b7228e019419980fd01a61222087c64707f61d7c0ce861d0b725cdc42986092d6e451c3b7806501fa31dc63e4101a88a010c06e90eb0cea487c03a82cd07f604cc19940dd8cea487c03a83fb01ce1ab4ba1845b22fe03740998101059903761fd974308b60372082c9ad004e265a080c67510a644b408a40dd8ebe214a065c21d2971028e20c83b51595010e02b85b90c3a06749b195d70b7218740ce805726c6191c32286870d061a2425f80430fd61abc35280e7243e000c1fd82390026113420c83d30bd6538438080cb19d2028c37282f719a5028e32386450c8603746c8405780ae028c199804280af028c3f586b101ce067430e921f07f604140808c1100ae511a082c3fb014618743f5987082036174a2340a3833a010c30e85b90e5a1fac358921f0cea01d40518003108e0fec425801318224abc094812f02020f44c2e83d282031de48d580cb09d233a2065cbb71702334a051c6750d6a1acc021861d0b72039c08085d52eca209c08284c70146032c0894105ab5627bc429410182da1fac0ce861d0b72043c08295ab2bae182437f8100820b039c3528115243e19d403a87eb0d6a1acc0ce861d0b7212bc19e88212bae041430482cd098e56fa08ac675104e1d4c257833c821f0cb402140cb8196141ccb140a3826a48c2021c7eb01ce067430e85b900861bbc051810f07a60f4408a93632986182434e84c708121ad4359861d0cea16e481a870f0ade0cf42e9882502da49e208ac7eb033a16e430e810f07a20f4c19c8bb70812344a087c7eb23560c846a68bb68147067430e85b9014646ac1de83b705a9028e1fd95d707f6010c377810f0146390c42840a381ce010c2dc861d033a4d8ca6187eb0c12131c051882101ce) (q (ReplayFast.packedGroup 6 0xcc001926d00ae006c23f847d038a4a7c86985fb0c02040c6b1918d28ea0a1c09c93c103c24aac20b85a50a9e1ffc4264103806611fc001926d2466209c5f2801e8173597c019800324da014c2f5813a811f015c019808f00ae00cc001801b08fe108405c8293055a040c13596211aaa4102081ce131aaa37da05cc03308fe000c2108f20811f000c00d847f08423234435808f05320aac7e38ddf1a963fa44b4825f1f75015e019847f0066000c05c82c1023e015c640810280af00cc09781350112020c05c811f00ae0b04ad581230766004c6ca4143828609b46d741439f6a09847f240578582015c0a1411f81121c5a02bc2c10006006c04783b30006006c6ca95f72e3e19dc02b84a5285606dc321811f0529023e73e8e471ce633e467d829304a6023c4b48e4e8287000c3ad8c811056458cafb8d110086047c7238e7304a6393a021d08900863fca08fc00300360a641558fc71a9624f205cc0330252022409780030036047c4248717017221ac66b86a51ff657dc7d38ea505ea3cd205cc11f2b56022403693b90e2e00cc09a884b025e000c00d809d017204fe7c382c51c6a10bc0618c948173003c08f806d0c42212c0198135011202e4114847d0252504438c86990c8218f4ad5812f0006006c09f8e57016a111494e8343022504fe08f803308fa04d4094941101121c6442580b92b562124001801b110a090c08984452fbd04de04e802d02471c3464e411f8006006c019812f023e02ea07bc0f7100d047e00780330006335c373913b2342304c09786a700be11f404182190252022403e8135024645b408f884d0cf22014cba8cfd2a71047e0019475092a44ec00d88470ffe017467e8489023e3c2a091c1232a5a43f2091c84d013f003c04f4103abee0eca07bc123055a0ac472240c1826a04bc02f85410ce613aa02fc12f220d00ce001805f0e2e022401980532b7a16940a04033800600cc06083fd00be49b400d8e43014e597c143405f806603041fe8003118a017a05cc003003609ec055809c80bf003c01980c107fa03e4001801b0172029c02f8d0f00b6022494e85bf123e03dc13d822301de39dc7da40f781ee3fcc3ac906081ef03dc14f82ad20e903de80182a71fad03be13d8429013902e601980c107fa000c00d9579017224a44a681368173022413d80b9013b1c345a5405f801e00cc06083fd01f20fec00180a700be01f4041929d22da16fc0ab8411069e0274af984d0813b02242b781c3037e0fec1fe80030036027417086390d4a5c7c2e987d5003e12541118ced1aa60de468a405f800624a44a6813f0a6632045b640338182000c00d803307f6017a04ec00f07fa03e41fd800300fa247c17085bf190a3202019c003003603041fe8103206a03dc02990390d9a09740194053a2c656f438b84bf0a6e14cc6ae403381820ff4001810300361b3489280f7206a0fec0d590391252095c73b8089037e03bca608fbf085215bc76d815b1d5a3f4c1af80330dbe014c04e84831f9656843d281430faa17040b4415fa0b2057c83a41658006525a0b1d07520c20ac473540c18182000c210846b046e1b74371848108a2058a0afc261202d030624080030036030407b8e43014e0a1c35386af0e263f3422682488183000c060971f0eb656ac52d8fcd2c7a0922060c82b104e208c24080c1003e11ac1c9880f0812003c2408003003640d420d929f0e2e3f341e2805f9b2a017a060c00f104e1204001801b06a63f7420680c10812617481a94e7084e18ba087c003003610bc087415b97c23f3a0abc00f037e23320a8c6050bea4d4a00ec353003902ae1a984290155052e15682b11c81052689a80ca8277000cc6b801a8167003c30085fb0caa106c05980ca826309ac6fb412baa2e560410190e8824f000c05d801a824740041558e88817702ec1ac411f9f060ac4718411780060c2c00d41138e821cfc62d4025abde0094372410b80725e0a082c7e90436087c22f81a507a903e606b806180c2278207bc2c90e1e006a06bc21d043e104c06b89d10006006c35f821d0432087c23e870f08f654d47ee40db8006006c35d821d04321ab43ab870e81af5d0c4e880c188fa000c00d821d04321c3c10c821f08f6209c7ee404d898a03e4a93401f809a000c00d801301821ffc00f80ef01b6017c06b80f702075574119804101f903de00780130006006c38786cd08f62cbcba184190ffa00b48b6843b29cd035e00980030036001c119870f206a1b34415882701ae2cd202fc247170a205c02f8b350e1e14cc09f40db8006006c060801f01de1ffc0268013002a091c06d40ef8112468413d87172071036e0e280030036004c210870f1a2640d4366882b104e00fc2f691a501af14dc597833d0059007e00787ff0182013423e9743083207840ef847f253a2cdc00a81c50ec600b200ac01500fa007c0e240c1809a0304044807d0106003c00187ff28ea08748b68b37005a21a438b810a8183003c060804d043a035c59b802d26ca11fc73881c481af000c00d80c101ae1ffc4629475014e02c4450886906ba11fc0e240d7800651d40db80b10ffe11fc0e2835d0c3a35bc43440c180060134462801b0182035c72197ff026d035e00180131012231405382870d4e1abc38987728183003c001801b043a2314a3a808900fa1c5c13d9579014e) (ReplayFast.packedGroup 6 0xc00d8429108e197c035802916ea2fd487d83af0f125f9a00ec015000a0ff40198003003645cc58f802d0c3a06cc5f98b75085e074c1d788b506062f7407080dd01d65f7200ac033163e00141fe8015003a01b43e98495000656ac3ad803300362ef4214985f17f242c200ec03317d9005600283fd0066000c00d884b003e2c74423801c800b0054002884b011d005600280030dde487c00f80b9108e0054009804d86aa2f944f4836e802b000c00e801a800b01c402680150006006c03e8481000a1884ad587df0eb602ac041810f189d020e2358229015d001601680330006006c0028bef136619f4087896d0486083490195ef309501f600a8033164201f419d8b1c80fb003c00a803316462c844cb8495009a000c00d8a9b2b56607458b875b31da2c64581844b2169013600a8033000645cc226804d0c4256ac03687df0eb601f44cb8b21016a5324235811a80fb56ac001875b016501362268437002a00cc001801b009a01c4002802d17de01de5bf984a80e3003c00180330b7218743ef8077099e45b403e875b01d619cc0388be9023101f626780770c3a1f7c05a407781ae05d4af84071801e19cc21d861d0fbe000c8b680b52ba6054a026cb21163a2c8c58a830b24e61da432e87f10fc2260ca568957162e062453f80891cc22c6200ac4510116212424080030eb6006c402974300e25a2400a846b015e066cbae87df00fa2cd402685f10be607142d5848900ce510c07b93c90706104a00ac08b2e861204001875b0842005403b8009010665f4a11803f0195022e22880c100e301c4845808b0b59030622880c12e862014001968901be11ac09180af03361f7c03e85f10be6019ca21812d024a4f24446841882471144402968900065c7c09187df00fa01342f98fc92885048e007800301be11ac22897432b5600cc8b687250eae295c1ab40df8182201422880030842005406f815d0ffa06dc00c81e129f5037e2289743000601dc004808301a2508c065c14928850306ad5963e800b2c8c0028bf0816b02bc05a80b980662c7a05ad63f016700cc001801b2b562fcc217980117b902be00780330006006c03b80b3015e04bc0e2816b00460294053808f103627ec23e88492bde2d0a057c00f0166125403b8033000602bc0ac816b004602d40478a9b2b5627ec4f398ed01722c64065823b162e15b42d094a50a022c6a05cd5ab153600cc001801b018210bc39f8e7f01862f145b78445017103065ef8bd70e82030caf240b98006006c217873f08fa425a05ac00f015e00cc001801b0112070409a8129127602e4ad5850700be030444680b5227e05c407b886b0486102406f8b170b1e2c7206fc003003600b45b98bef17921e2c2178445212d02e609a8089092a00cc001801b2772032c06f80b9085e1d0c5ee40df826a022403480330006006c07b98e917f204fa065cb2116322c5c39e9598815f00cc0019285024e44fc11b86e706ae12540198003003602bc7fb847d109257bc8498b1f085e2fca05ccbdf0b0a2f5a059c00f00ee000c00d806d0b6218740ba92ad011204d409781d50c0a065c8b687cd0046335c284839101ee032c20884890ce602ca03bc00f0006108403b812f038a02e40b68023014e04ea05cc12f038a02e4047c03306ad01de001801b084202ea02bc00300360e6468b962502ca1c3a029c6ad2e35010e15680431c0e094c6f8404384d60954810403380ae00cc001804308f211ac1fe85b1038a05ac02987172cde1bac311929f2eba17ec30281311a1a01dc0478edf1bb6094c6f4408facbe000c00d80df04d6097c71d82b105323ef40478fae81bf597c001801b01be0aac15882991bc2023c6ea40df9b56094c6d640778006006c03b814b0246037c6d84131801e04cc64294ca8247000c00d814b01be390412a8e4c81bf597c001801b05560a647f58fc1011f56f44b3923280a7010c1fe80570006006c047805301be048c1378f1682473764700829305560ab46fa8db11aaa588206fc053011e015c13b826d1b75014e047803308fa015c02183fd038a508c2d8846b0006006c10c913b046e0e0c029820d1ad21b8c1e58719026e212cad580df04ee09846f28df11bd60e7408940df8796037c1318e071c0637fc1d3811281bf407481084450225023e02183fd08d6015c01980030036023cab482370d4e1b8c06f812304be424484482b1053639cc2f590408247384c70482b1053636cc2f58df681bf409481882b10536393c2f5900a811f00cc23e805700860ff40e294230006006c029808f01be2024aff8ce7023e0a4c0819040823f3f1c75882ef2009040e149813081bf090c021408fa112037c7f940538706615c40b4043806611fc021808f00ae00cc001801b084211f408188390446014c84480df84d63822029c0030842048c13d4043811e003c019805708fe071405c942308fa000cab680f9002a014c2138c850c5e065c1e7929f048e1c5c09b804280a700cc02b847f002a071401f80032ada006c06f88a7014e18746088247028601dc0218edf00a625fa05cc0032b5601b4453408f8172023c02b80330006006c08f847f08fa03bc091c057038a000cc058d69267e648c2d2911d17ca007c617875b17fe58845c784451bb9047e001801b22765d849188d6b01dd02e605c81038e2e602c54d965f269e))) (q (ReplayFast.packedGroup 6 0x36e144913681af0a248c640d58512452a067c22d0035032e15b801a81930ad400d40c7851208da061c28906590306144832e81730a243ad40b5859e006a059c2890ead026e067801a80a30a0c00d40418aea258c2f296988017000c00d80410016423437395710f9629dc66b8cf106a6209c028809b01660354001801b149602cc89d84631fb64144776905d1bf60e740d680b511de23d40a288d7201e0fb448e8272816b418ca1a846902c6132c38b40b38006006c15282b11eb9026e005882700061b9c67880511c56000c00d808f9c4a0a9c71a40518016209c00186e719e2335cab887cb14ee4234020801b08fa0a740e2913d079602b40288e2d1c4e38a46d48e171c4206b41ce809a80a3023c02840ad838a371c7688f6f1e5e2d540d6809b84be2ac2047c1c505623de476b961f1f260e740f48a9680a33dac1588f648017000c89d800b0dc608dc02286cb1a12006c24a80a90006002c371894080170864001932d001633c435286a900a211f43ff800f23ca1062028c003001633c435286a90432000c00d87ff001e479401b400b801603f442380032276014402282370d4e241c14380ad1ff63a62005d32d0016000c89d847d00a20e0ca7b40518006006c3658495244e07241588fad31b23b5a005c0030466002c00482350d521a9caae932d0ffe01441a8844d1a8901463ff80031ab10106001913b1faa0d9c020955d2ada0142020c00306ce0df402082370dc611ec047404180063f5489d83670012010402881b7013502a691381c905323d1476485c31e9d026e0018fd522760d9c365801b08fe234c24a809b244d01463658003003611fc24a805103920a9440c82b11c35026e04d80a91c3502be3ff8114815717c4302860321e1025e22683f7243661fc988408fa55643f2028d09b125e0aa4781909d0b8642c2025c04b1f0e3c641518f54801f003c028408b801e03fa041c00f024101f600787f680f7003c4a94077801e11b2038c00f094d01b60078c8480c7003c07a405b801e4e5202cc00f24f5015e00796e4807f003c290403b801e5192019c00f2539008e00786c0803f003c011401d909a00564258033002a007c3bc801d00da0014001801b00765c7c8b1978d08fe00fc217810f1f12015c1cf80c680af121416099791a2d00fe3bc8e9700ae3e9a01dc033003e1de400e800300361c5c01d85a70cde42842178e9700ae4334156829b007d015e0648bf2807f4014826913b28ea073a01dc01d003e1de4001801b007610bcb954033802a007c3bc801d0006006c2d492e110961d6c019803f198232cc74b8741136100fe217873f214632c42b98cbe8067007400f92e11096000c00d875b0ef200fc39f8032807f000c3ad8779003600ee74b87a11f5500ce2178769215d007e036801f25c2018a00fc84b003a01b424a8005000600cc00f8bf515fe32c403d8ca2803f000c2d0884b00da00cc3ad8717003a1254002801b003e00fc0648ca1007632ba01fc003003600140368495002a00742d0884b0066534c38b875b085e1cfc08790a12152221438c847d2436112c04b401f97e610bc00f403b8b0a1d04862401d802a000c5b3801d163e00ec01f85a129a6212c38b809d04761d6c862847d217a112c5868585161500fe425803b163e00745b3800304761d6c3bc8717013a1da4866403b963e00745b3806d0006212c38b809d00661de446a403995f22cfa019d3c31ff645bc43a401d96ce01b400185a925c2212c11d875b00c61de401987692191005600a8b1f002a01b4001801b003a16a49708063109608ec3ad831b20e200ce5a8857316b1007600a809d0e2e00e47ad4015909601b400a8495003a00cc0028abd17ee0f5c001801b08f602ac5de83f7179a5de45bb94d30ed21de4185821280670014001801b006600ec3ad86692cc100ee036849502c200cc00e80050006006c3ad8039195e030c3a08ef3248a39b201cc003060a006a019c01d002a01b424a803902c200ca01cc00515f900ce007847b00da4b8438b85a701b60f5c24a80050006006c019803f0f6e00ec04880f300aa00e409e403b8b4e000c00d80d127ce00ec0e5403f801e4b8438b85a7137a05040798039816e237c38c831b1de100ce03692e10e2e00140018fd51d0a3f0c02d401d8006006c217801d17ea00cc0368495000a000c00d8aff1962058406183051dda491473140338006006c9708717063641843868ca2803b01b400a801d0929007e55d8bd5028e2f7200ec3d70006006c217806d000a043c1fb873f0cfa25b44bb92031112007418d90630eb65c7c97085a722c6417c830870d0f0a302c62b401d979652dc55d4015800a120400f8ea3003a0054001801b085e2fd4001801b063623cc63983e315fd00764258ccf1d46212c24080050039007e425806d092a001400f803900662d9201cc0032c4a5e3401c803f0dce08dc6788009020100fe001801b00ae390a01cc0030036410c84682870e1d00ce001801b000a01b424a884b0902007c5b380331d0a2c7c18d873f0072011411b86a50dc61b74125815e8073212c03680050006006ccbc8039007e26f427e4033872a0cdc54e8b1f089e113402c802987c62cfa00fc17d163e2cdc54e83e9137d007657e8c710fc2407c2278bb0802b10dc00180770035001605c800507fa007400f80150066) (q (ReplayFast.packedGroup 6 0x3a141f387d4805b4b042e791b1029203bc86340298232000a012d65f0d5e000c125804300330094bef401582fe0044097847f001605b40008003003204ec0168025002a045408c824b02e100560bf800b003205b423f847d003a00b40128001002204bc0998125005204ec41184190826055407c8003002a01b43bc8035103e05f440f81750206047a01ac0110a6e05fc092812f233a1c5c0a894d8805b05fc008800308fe11f4000800b025e00a4099812502760074411882b0832193432380e7005a034420980a50e9a1d1c01f80150ef220ec0b9402d81c2043c6ee840d07322ef2014c17f001600740008003104e635a00cc17f001602bc00e401180060004066817f08fe11f4005801d00060004002816d0176209c415882301ea048cad78019016200441ab8029026233ac68d82ab1a5500a6ae38ce90f56338c66940118bde54bc23c8868801705fc0b6800108fa11fc00188470052002cb2f85eb01ee02ea005c003001600446aa8f851e420ab47d240118316000a005c8470d0e00140018805005a02ec09187292b5e02e40088009003202c40798be50016024413d8139073205642dc817a805b201407a821d025e04cc092862d1aaa06042b394432d6617cc3038603024e013427d8067091209ec51d806c805305fc0008003005204cc0664029908e00040018029027604dc7e49163005a06340be87851f1100b600181771f0900a60008003019a000c23e800102fe046c42398d72c36014c068809e802b140c2b297a70dfe453a005c003019a1ca409180b301e600243709239092a65e40c792268003000c06080050016576400a847d0606000401a802d00522a7c548873f0cba369c54c85a5009e017c29f8d0509ed00a623e8015006a00b423f8045163e004c014404f81821694aec8d0902820b04371814b2f2e054409c80c70c82082467f40458016000caec80451a1205e48a4952d0bb202a2022c813000500d600180c102da2d8c00180c10016005423e8035085e14a47a08f7f028202f201ac16d1995000600a847d000100b6001802d2a5a01bc20940018016000c05c80c100022d0c3c7829d05d60494753401588fa000c07a80dd02fe57640058135002a025c022804f01aa104401a90e9025617d4c924035800605fc09a8097009e035423f847d008a0014683800b2bb20374ac1913d0312037c01a86a50d4e08c405695ef17f23e4a056c00311fe004406b8015000a03d423e830317ba2fb432d80ad28861d8467b93c1012204e42b686931272255cae140ad8be617e42eb867901f900d6001847f227a0374ac1817f000a002c09a80971a0e062406f804f0822035423e8045002a57640968681015a060c0128035108605142f988c681bf044c06f404f88fe11f40bf8045000604d4005839525561b9c09086810d6e1f3c0058003009e17cca21801c808b000c002800b008a061406386a711fe02c420b880500390616022838322d5037600180f5227a11f40bf95d91a0e256c09a805f0a7e150c44980970b36190433992ab19fa125406a80dd0012031c35286dd19ee051206ec00301ea150c33984950a7e169402f88ff01ba1a9c3578715028b11f423f8003015a072415880df0289060e7c982b11c59016e874911f00b505fe060800282e3218c0b8865304d605fa06fcf791e6e060c0c2825301be3c8a0a4c149085206442bc858f1881064661a857d1865063ec1182ab039102a60548494831b3d1c7c182931e3d062e7908e3305563e12089c66907c6044a0c4c1891ef1060e0c18f7883133dbc1588e28830b3de479b825f1b9d060e79b82611f49060678f8fa1055a3e0a0bfcf0f04be36ea0bec17d05263c943c28f1e82fb3d343c28f4682f31b8c02280c682ef63447a48e33052634247904175a082422414c82931ce634247f440c380422cc200ac0c31092005406041739f8a3ff417782e91d5e57fc7db41719b7e0a4c6dd416f8fc2157a0afc65b30a904fe2bb97a12b5102ae2fe80aa820b1604103408187f6057a027c04f010101be037813e801b1aa400640db820a036a0b6c849002905ae47f800281f3203c07c40718af22402006c00d00e101d6078876d00e902d672180b482d325bc63c40558a0619bc02a414d86a605320b2d96508e22624570415f87f230c20a1c3eb1539010eab4814302be010c13182771f65058e20383410809057e02195691bb209846e9411182be0444152833082bf04447aa82ab1e25051e01383d9167d04f60a38b44811b117409e405580aa2844046405580aa28320aec06b1689056e0848933113e2444aaa85db270105662989254821718140854157847e620a0a9c615153905063718140829714fc29e86e30a0a02ca0a4c14916ae15e45a441498b1e15f45a3414780d6321a024c219003e01b4024853c828b3e947cc8fab1b9e3b5c3638fac82830a248b740538512014a09fc2891e79006eca8801a809f0a24027408185120202037c28900dd000e001801a827b0a245a6413785125c7a09ac289118904c6144893c825b0a2466b41278512202203dc07b0035048e14481b682430a244dd411b8512240a08cc289166904561448c80821f0a248d241018512528a07fd763003503f6144997481ef0a2491940f5851251d2079c289276903ae144930481c30a24ade40df8512336a06ec2892269) (ReplayFast.packedGroup 6 0xae2cf84bd00561fa403e402b8c3602149ed4003800200740048079173600b45398b4500062b84b4580750c26226462a802b002e01b2015c001005a29ccb4580750c2600245a2865f0d1e24cc03c8b9b003f1c2c6454003800201e45cd8009168a000c645844b05ca00040168a732d1601d2001c0030cda19d403640038002185c004807917362d14030809100ea0b949a48899126624e462a810912ae201403696b3275a1dc43b790470006007a004c00100f22e6c0168a7300c2013c03780970136161400985032d1e002400e880500ed0026000802d14e656ac57081870cde15b45a281d30b8200ac21b844518aa2014422858307ca30c402b834110ba28ec00480d100fe2234024848d008e64ac1eb8f74805753a4015889b09a6024a04dc001012e013c0378079173600b45398b4500c2322c225809b002656ac570870b31ee245c3f78077003a00ac26984608137013c2c2806e812f013c037858f00e9013e000856d00f22e6c0168a73168a12f402780750b12004c882979701c6259457086230112357c27a86f50db61c4a027c0010c3e01e45cd802d14e62d14048801d0cca026c04b863d0cde4f0400996af1e2a038c0348ae113fe1844027409b800215b40168a73225a026630f84bd010a13d425093610c7a4554a1e4097800200b48968a7281230004016968b14e501e6000802d14e6534c09e402d812201d42ca8001012204f45cd80e9168a074c03a865f021a40ec04b806f0c2616442888899126624d449c8c8b18aa042488a895700da5acc9d684770ec22b843cb807925a2005c26a8c31003a00b42e340978002025c048813d173603a45a280750cbe12f404c80130b2e34dc6cd896518aa2b84a0d8852813300045a28091027a2e6c0e980750cbe03a481d8af6812f0004048813d173601d45a2808b0ed63aaa02ec66f0c3e168c27d8ec1111a0172049d11508c102460008b450122022c04985cd0025024e048808b25c201bc430870d00cd0246000810d0122004c33792e10b325b64037805508ce2b82048c001168a02fc286810d0b1a024430f94370b3a12f431e8e312a9a1592048c0010b1a043423b8b45017e01bc0498ae10b0e1f144388b9b2406003c04840938002024c00e875f0cda18642dc8b45017e143408680971736003c0cc8c8b03b64b343b480d91c6e623cc08409780022d1483f8d2519165b2c62a409380022d1403784dd00cd0246645808fa4e647e462a408da5c2003a045c00105e22d6203ac0011291004e0008012808b0004013806103a64dac08489332e9a057c985947f00de31ec57093bd0039010e02287d8803f1cdc416400f801a003c000813d000221142c1400f801e003496f845d03ba20148fc800114e62b840378073259e31540008067080a05940499354801f01d400680011016321c00092df08ba5d0ca368e0f03ba2014a698b9523f2023494095172f82474c0cf92cf0136068c0218cf7196a007cb1780b50252019c202800e80eb0034000815c801b003403a880b00d901d6000800d004e01bc03a8a3701162d642958e0f25be2a74047842301860d946618b3e811f00042958f5505f2032c0648f870eca1cf45a8408b80ea01bc96f8027153a28cc51b4075801a009ca698b5908ba545c5ca80e305022d42006c027001a2d944228b62801b0004345802700de01845b2974d127e23ac03a800d011618f432480a1167e0f7c90e408b8002009c345806100de01d4006974d1272255c045919f248203ec30195f88117163c3b08087810e019a006c00108ba077440299050a0636142fc85bf0b7a471c045803b0ab2003203ac68b08ba5d34499890b0b1e0774402868716b212dc03a8677011e195427f854b08ca1532047c0010bf617e41079383238d01d65ac88050d0e2d441f9851910d22d72037c00102d101b6000885480d7064c30a83e112b1019e00080d280bf0c54889405d912a1572029c001109d01460008852809f074c9d6889b111e4454c52851303d2171a026cb45004e050a025c3e1087a1e32022d3eb2f71010e07d953e801f003cab4804301323762021c26f1bf100fe2f99440806f2d146438b9b0b7630c200fc35100a2033c00f40238c924f02001c7c10f8e008a000c001022e010c01b803f1aaa3d74053800323ca04040b5872f1ebe1e0c3c089c90b4a3d6201fc001008600dc01f8002806f010c0008003006e011453a8d091e3101160008003006e010c6848ab2808700040018043008a012c15282991e75012ec668f54808b632c7124043800600040228b7d008604446708003105604c2022cceb1a460a94695404380863e1c7ae82a51c69010e02182b1011d010e0728f54807f3554025400faad209b40074035907e5b02016c167064900a6345802f004e2cfc0a380290b2a0ca4419816880530774345885308ba21540a38623005200b400e8439014500b633a990d084a6442014c68b005e10e4194802708ea028c474801d245212645784025828e2d1200ec14f16b900660b4870d01a500564738c88802731ec0138b508023112c03a400f84c209dc6e9400b9222154a002cb6700d63332000c00b02fe05b4002800108fa11fc001801d002204bc0998125002a087407a87ff0c5a17ac6aa805d2a2e1a9c35786b72cbe00940148677039e003c00c90a10086049c00984e9005a)))) (q (q (ReplayFast.packedGroup 6 0x24ac0268066801319bc0018027000a10fc07881f70a8e3af48348107025256ac705912d0055001e000876b108a160c7d18003004e001407882810026160451b95ab153a061c49583e12d662cfa002c76b0006009c5878009000e01b400280750006009c00d85a500260f240068b66803700040018027062a01b42b6800500ea151c01785af01da19dc032981916ce017c3fd8737105a1eb400d8933126a24fc485911510f2331c08e84ff016e150c24684992ac2007200dc0010006009c86c90e1153a007400b921f0052030a003c0010012000c0138b0f00a2215400080750a8e018422e8e0f001a004c33b801b2a2e65a4003805a803715f4001802725be2a749c59819126624fc02f890b11d61cdcc808b3f01b6264c27f801a801b000422e81dd0ff615f434485470006009c286850107e621a400e9483126624fc48588eb29fa264c0718b3f3022640454e400580ea000c037800d0aee184c0028441027e563434a40098006009c5878009003e15cc2bc8022803f151c00f80e32822117460f401f8002007c001802d001e4b8442280130502160a016c003004e0c542a3877920e63b0402981290ce2384489696d9005725c4033401f8d12151c0018027146e160401589151216007c43c8951005a003460f402d8cde160407683150a8e187c02f8797020a047439b870900d202dc27d803f111a017430285f721c900ae0018027146e160407697b329fa008e03792e10025002600180270ada008c0048a3701da5ecca7e806f0b46004a011c9111306000c0138b0f0012007c2d1800d16ce05bc01c401f8006009c51b80130006009c076828116ca24444c18915117e21145b3844102de01044f98b3f002b1fbc13f81dd08b21062004c003004e2c3c2d485a700de00340098b67088600e2001c001005a29cc001808b001200545cd813d0b52169c037800f0026322c679942f1222260c04740158006022c3b580010006022c0788b45001215b40168a73002a01d42d4806f0fb2242c4a88086802b074c32f955703f2177c2f3937d0d1d0026000800301162d1400a8c8b19e6002409e801f173500260008003002a33cc004808b005a29cc338912d0ef2243c037401f83a6002e0788011139607d4318889f0bca002a00ac009108a000403a813d173600540228c54802b0004001808b027a2e6c078807500122d142be876b002a259400e801715c1005630690e1275224cc2f393ca801300040048015033a160c001808b005a29cc5a2801f191633cc3f880230d1656ac0a680130ebe020400e929f03c601ba011c001168a01d409e8af4803f000400a80090b06000c0458b45003e01d409e8b9b03a603c4011801300021a1c0048015033a160c001808b005a29cc5a2806125a25acc6189343085a00742dc861d277a00d403785771d71008e001808b01e20b9c3b096b2803f0004001808b005a29ccad5858b0026239c0338b9b062203c4af3401580022b8400a8001003d0056000806715c2000c045801500261dac18892e100e201ba00ac00115c20024000800301162d148fc8a05173500260008583002a008c0158b9b0ebe0074019801300620022019c08d00a500c60008c55002a008c0168a7300562e6c89686410c76187c5a28ae10ebe00740b0868300c2019c0b284052c9e00c411f8ee7086e474c0858208806300042c18c55004600b4539802b173644b431d861f0d062b840338165080a593c19a823f203a1174645402b80022d145708003011634b444f88bd18aa1114078815700cd008e0008ae1003f000c0458b4500ea04f46da8b9a802b000462a8003011600b45398b4500c2005403a813d173603c4222934102b6004c681801d277a39540374015800231542c18003011600b45398b4500c21d7cad5801d0026002400a8b9b010630c42b98030802b0004001808b168a074c0c984452d050026001808b0dda01ba001c001005a29cc5a2806100f22e6c0048003003e16840118ae12b56004cb6c86710b0600c4618802b18aa111401980e3007a227c4ab80152afe019c0318311013200643cc403380021684b6c86710c7a56ac2e085b50ad24f042b2806f096a183c247887b1916210400a90b3095642e2015c5a12db218ec310802a806317041a9842d0f721f4c853402b800230c404083412afe524405585090065008e000802d14e6007c2d08003168a01e45cd81d30d0a061c3088023268253a49d68c55086e112c0718c8b108a1fa42c18d97186221741a0864d0ca215942f886050f21008e0b0889b113a223c88a9251314a118450580b7091a01a4b4f806f2712004c3379236803f00045a28079173600240018075003e01bc0118ae1290624cc3858c8b0c1a226462a802d14e601b49688c31006e216c07f80128047520c49b9251126a44543068665030e0b944b2846114160b7c17b84d50061007e0008075001201e45cd8b450006183444c8c55290624cc3858c8b0fd224dc9288935111e074c0168a7300c2167c00f8437238e1dc43b7802315c2061c4b298a51122282a011c4bd0b3e1a1431180891abe506c27a863b0c92193436d8058803f000425e82e51a422b8407180232835000e000800900f22e6c0168a73168a018400e800300de011c03a80450cbe1a4c62a89330056007a022c001005a29cc5a284450089011e00080910039) (q (ReplayFast.packedGroup 4 0xc0138007161e00240af90e10016004c00e8b650a0616e46c940098006009c0038009087200e2004c93f11d6000c18a847507be000c0138af9000f0004001831500ea10fc003847300122152005c0010cba000c013806102be5d3487096cf296a004c037801d02a64ef451b4007800610fc002808b11c223a4084922902be5d3400380132e8e01ba004c00100ea00140458003004e002400e800b243e030c20f800d167e0094315973f146e23a407f922902be004a006c001002e214a005c0010ffe000c013843f062a0014045806102a62a74685818700d62d9c4ac8b3f32725acca2280210ee203ac03d40098006009c21f831521c224cc49f81090e1623ac5b3973f326200840048a9d266e01ac0e8885d167d0026001802721c224fc475973f12661c2c5b392d107bd001e0ff81fd0bbe5b42002c003000a001c03a843f01e215f43b5955703fe541cbc985e70c665f2a003c009000e000c0138005087e03c40fb8547001a041c00580130b4601bc0218193167e116c74f400b8006009c004800501e2002a006c009000e000c013800501e2169c009800b850227f2004c003004e002400240078006009c0028007001325e45b380110c6a002a003c001000e000c013800501e221144208583062a0a0400980090b0228dcad58a9d030e) (ReplayFast.packedGroup 3 0x1664037805508cd002e003800b25c200040058003004e002454e80050116001ca698b0f030e10fc009806707d65e7cb9f96cd16ce23840e88845100a04242c197bb0cce038c21191032212008420b885d02c6339c04a8b3e8017000c01380050116001ca698b0f062a019c001802700122a740378617030e10fc1f589712b1d00260008007000a022c00695ab0b425a2c009801d2db219c4004858300de1cf42c2848f001500360038621000a022cb6e80010666000c0138a370626001c002808b002616340338f590b3a1c5c04e8f5a8017000438b801921824312004d68b0b42188404c8d7a800f000403a80050116))) (q (ReplayFast.packedGroup 2 0x2cfc3b484411b1e21c445d920305fe005441a400f8006009c0058a37001a004c2c6831500122a74008806f001e01cc0628b0e802300040068013000e21142c1873d0006009c0058a370b1a001404580610b3a12f430f94371f4218f4b0a9697007650f2006c007000a022c0018027001628dc0048a9d25c2) (q (ReplayFast.packedGroup 1 0x14045800b146e00340078b67109e657c0018027062a002454e804b167e004c2c6806f00e662e4587801101c64b12008c003004e0c540048a9d0096) (ReplayFast.packedGroup 0 0x40018027000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38723 : (runProg 6 (evenMask 217) (s38723,get4 s38723 0) p38723).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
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
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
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
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4639 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6263 := (m.poolC false [15, 30] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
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
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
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
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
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
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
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
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h23 h56 h60 h64 h78 h80 h84 h87 h93 h94 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s38723 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u109 Z3143 109),Z7475,(R u1 Z5 1)⟩,⟨Z750,(R (R Z4684 u60 60) u124 124),Z750,Z750⟩,⟨(R Z1462 u124 124),Z5442,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u107 Z2237 107),(R Z6839 u94 94),(R u107 Z2237 107),(R u107 Z2237 107)⟩⟩,⟨⟨Z176,Z3432,(R Z7700 u94 94),Z176⟩,⟨(R Z1067 u29 29),Z4884,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨(R (R Z1672 u80 80) u94 94),Z5772,(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7006 u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R Z347 u87 87),Z3654,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u23 Z1173 23),Z5056,(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨(R u45 Z1892 45),(R (R Z6106 u16 16) u80 80),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2614 113),(R Z7260 u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z511 u78 78),Z3883,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1337,Z5217,Z1337,Z1337⟩,⟨(R u56 Z2059 56),Z6524,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u56 Z2843 56),(R (R (R Z7363 u16 16) u80 80) u94 94),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u128 Z3185 128),Z7527,(R u65 Z32 65)⟩,⟨Z883,Z4744,Z883,Z883⟩,⟨Z1531,Z5493,Z1531,Z1531⟩,⟨(R u107 Z2275 107),(R (R Z6918 u16 16) u80 80),(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨Z218,Z3465,(R Z7782 u94 94),Z218⟩,⟨Z1107,(R Z4920 u78 78),Z1107,Z1107⟩,⟨Z1773,(R (R Z5814 u60 60) u124 124),Z1773,Z1773⟩,⟨(R u49 Z2499 49),(R (R Z7061 u16 16) u80 80),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R Z379 u16 16),Z3715,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u56 Z1217 56),(R (R Z5086 u78 78) u84 84),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z1969,(R (R Z6244 u16 16) u80 80),Z1969,Z1969⟩,⟨(R u49 Z2693 49),(R (R Z7302 u16 16) u80 80),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u107 Z554 107),Z4202,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1365,(R (R Z5289 u60 60) u124 124),Z1365,Z1365⟩,⟨Z2084,Z6620,Z2084,Z2084⟩,⟨(R u113 Z2921 113),(R (R Z7384 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u128 Z3246 128),Z7592,(R u65 Z67 65)⟩,⟨(R u23 Z943 23),(R (R Z4781 u60 60) u124 124),(R u23 Z943 23),(R u23 Z943 23)⟩,⟨(R u23 Z1581 23),Z5633,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u109 Z2317 109),Z6936,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z263,Z3553,Z7818,Z263⟩,⟨Z1134,Z4953,Z1134,Z1134⟩,⟨(R u107 Z1819 107),Z5852,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2521 113),Z7160,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z405 u80 80),Z3765,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u93 Z1281 93),(R Z5137 u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1993,Z6300,Z1993,Z1993⟩,⟨(R u56 Z2750 56),(R (R (R Z7323 u16 16) u80 80) u94 94),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z606,(R Z4312 u84 84),Z606,Z606⟩,⟨Z1394,(R Z5351 u84 84),Z1394,Z1394⟩,⟨Z2155,(R (R Z6767 u16 16) u80 80),Z2155,Z2155⟩,⟨Z2978,Z7413,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3337,(R Z7655 u94 94),(R u65 Z127 65)⟩,⟨Z998,Z4833,Z998,Z998⟩,⟨(R Z1623 u87 87),(R (R Z5690 u60 60) u124 124),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u45 Z2334 45),Z6972,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R Z299 u78 78),Z3614,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u23 Z1157 23),(R (R Z5018 u60 60) u124 124),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z1867,(R Z5996 u94 94),Z1867,Z1867⟩,⟨(R u113 Z2554 113),(R Z7193 u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z472,Z3847,Z472,Z472⟩,⟨Z1314,(R Z5182 u78 78),Z1314,Z1314⟩,⟨Z2041,Z6392,Z2041,Z2041⟩,⟨Z2787,(R (R Z7341 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4578 u60 60) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1419,(R Z5396 u84 84),Z1419,Z1419⟩,⟨(R u43 Z2217 43),Z6789,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u43 Z3018 43),Z7441,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u109 (R u93 Z3151 93) 109),(R Z7492 u94 94),(R u65 Z20 65)⟩,⟨(R Z773 u80 80),(R (R Z4721 u60 60) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1503 93),(R (R Z5451 u60 60) u124 124),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u107 Z2241 107),(R Z6851 u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨Z185,Z3437,(R Z7736 u94 94),Z185⟩,⟨Z1095,(R (R Z4895 u60 60) u124 124),Z1095,Z1095⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5786 u60 60) u124 124),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7023,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R Z351 u87 87),Z3677,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u23 Z1204 23),(R Z5061 u78 78),(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨(R u109 Z1931 109),Z6120,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2628,Z7270,Z2628,Z2628⟩⟩,⟨⟨(R u43 Z521 43),(R Z3988 u84 84),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1347,Z5238,Z1347,Z1347⟩,⟨(R u56 Z2063 56),Z6548,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u56 Z2850 56),(R (R (R Z7367 u16 16) u80 80) u94 94),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u128 Z3196 128),Z7542,(R u1 Z37 1)⟩,⟨Z906,Z4750,Z906,Z906⟩,⟨Z1536,(R (R Z5507 u60 60) u124 124),Z1536,Z1536⟩,⟨(R u45 Z2300 45),(R (R Z6922 u16 16) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3491,(R Z7787 u94 94),(R u65 Z227 65)⟩,⟨Z1111,Z4931,Z1111,Z1111⟩,⟨Z1777,(R (R Z5825 u60 60) u124 124),Z1777,Z1777⟩,⟨(R u113 Z2508 113),(R (R Z7065 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z385,Z3724,Z385,Z385⟩,⟨(R u56 Z1221 56),(R Z5096 u78 78),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z1975,(R (R Z6256 u16 16) u80 80),Z1975,Z1975⟩,⟨(R u113 Z2714 113),(R (R Z7307 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z559,(R (R Z4243 u60 60) u124 124),Z559,Z559⟩,⟨Z1381,Z5301,Z1381,Z1381⟩,⟨Z2093,(R (R Z6715 u16 16) u80 80),Z2093,Z2093⟩,⟨(R u113 Z2937 113),(R (R Z7390 u16 16) u80 80),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u128 Z3300 128),(R Z7603 u94 94),(R u65 Z71 65)⟩,⟨(R (R Z984 u84 84) u87 87),(R Z4789 u84 84),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1591,Z5641,Z1591,Z1591⟩,⟨(R u109 Z2322 109),Z6942,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z276,Z3574,Z7837,Z276⟩,⟨(R Z1143 u94 94),Z4979,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1833,Z5862,Z1833,Z1833⟩,⟨(R u49 Z2525 49),(R (R Z7175 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u1 Z423 1),Z3810,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u93 Z1287 93),(R Z5160 u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2012,Z6320,Z2012,Z2012⟩,⟨Z2769,(R (R Z7327 u16 16) u80 80),Z2769,Z2769⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4359 u60 60) u124 124),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1404,(R Z5358 u84 84),Z1404,Z1404⟩,⟨Z2178,(R (R Z6771 u16 16) u80 80),Z2178,Z2178⟩,⟨Z2990,Z7419,Z2990,Z2990⟩⟩⟩,⟨⟨⟨Z141,Z3357,Z7661,Z141⟩,⟨Z1002,Z4844,Z1002,Z1002⟩,⟨Z1630,Z5696,Z1630,Z1630⟩,⟨(R u45 Z2338 45),Z6976,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u23 Z308 23),Z3618,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u23 Z1161 23),(R (R Z5033 u60 60) u124 124),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z1877,Z6020,Z1877,Z1877⟩,⟨(R u113 Z2558 113),Z7215,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z481,Z3866,Z481,Z481⟩,⟨Z1318,(R Z5195 u84 84),Z1318,Z1318⟩,⟨Z2047,Z6420,Z2047,Z2047⟩,⟨(R u56 (R u23 Z2796 23) 56),(R (R Z7347 u16 16) u80 80),(R u56 (R u23 Z2796 23) 56),(R u56 (R u23 Z2796 23) 56)⟩⟩,⟨⟨Z688,Z4596,Z688,Z688⟩,⟨Z1427,(R Z5402 u84 84),Z1427,Z1427⟩,⟨(R u43 Z2224 43),(R Z6797 u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u107 Z3044 107),Z7448,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3176,Z7504,(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4726 u60 60) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1510 93),(R (R Z5478 u60 60) u124 124),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u43 Z2246 43),Z6871,(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨(R Z191 u84 84),Z3454,Z7759,(R Z191 u84 84)⟩,⟨Z1099,(R (R Z4905 u78 78) u84 84),Z1099,Z1099⟩,⟨Z1749,Z5791,Z1749,Z1749⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7037 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z356,Z3684,Z356,Z356⟩,⟨(R u56 (R u23 Z1208 23) 56),(R Z5072 u78 78),(R u56 (R u23 Z1208 23) 56),(R u56 (R u23 Z1208 23) 56)⟩,⟨Z1955,Z6152,Z1955,Z1955⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R Z7294 u16 16) u80 80),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u43 Z530 43),(R Z4060 u84 84),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R Z1354 u94 94),Z5245,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2067,(R Z6572 u94 94),Z2067,Z2067⟩,⟨(R (R u56 Z2861 56) u64 64),(R (R Z7372 u16 16) u80 80),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3232 u64 64),Z7557,(R u1 Z42 1)⟩,⟨Z929,(R Z4756 u78 78),Z929,Z929⟩,⟨(R Z1540 u29 29),(R (R Z5614 u60 60) u124 124),(R Z1540 u29 29),(R Z1540 u29 29)⟩,⟨(R u45 Z2309 45),(R (R Z6926 u16 16) u80 80),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨(R u65 Z237 65),Z3498,(R Z7792 u94 94),(R u65 Z237 65)⟩,⟨Z1115,(R Z4940 u84 84),Z1115,Z1115⟩,⟨Z1781,(R (R Z5836 u60 60) u124 124),Z1781,Z1781⟩,⟨(R u113 Z2512 113),Z7077,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z392,Z3756,Z392,Z392⟩,⟨(R (R Z1251 u87 87) u120 120),(R Z5117 u78 78),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨Z1983,(R (R Z6262 u16 16) u80 80),Z1983,Z1983⟩,⟨(R u113 Z2725 113),(R (R Z7312 u16 16) u80 80),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4280 u84 84),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1385,(R (R Z5310 u60 60) u124 124),Z1385,Z1385⟩,⟨(R Z2100 u120 120),Z6721,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨Z2953,Z7399,Z2953,Z2953⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u128 (R Z3313 u124 124) 128),(R Z7634 u94 94),(R u1 Z92 1)⟩,⟨Z990,(R (R (R Z4796 u60 60) u84 84) u124 124),Z990,Z990⟩,⟨(R u93 Z1602 93),(R (R Z5651 u60 60) u124 124),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u109 Z2326 109),Z6959,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z286,Z3581,Z286,Z286⟩,⟨(R u23 Z1149 23),Z4990,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1849,Z5956,Z1849,Z1849⟩,⟨(R u49 Z2530 49),(R (R (R Z7179 u16 16) u80 80) u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3826,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1304,(R (R (R Z5169 u60 60) u78 78) u124 124),Z1304,Z1304⟩,⟨Z2021,Z6340,Z2021,Z2021⟩,⟨Z2779,(R (R Z7332 u16 16) u80 80),Z2779,Z2779⟩⟩,⟨⟨Z618,(R (R Z4458 u60 60) u124 124),Z618,Z618⟩,⟨Z1410,(R (R (R Z5379 u60 60) u84 84) u124 124),Z1410,Z1410⟩,⟨Z2202,(R (R Z6776 u16 16) u80 80),Z2202,Z2202⟩,⟨(R Z2994 u124 124),Z7426,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨Z158,Z3392,Z7674,Z158⟩,⟨Z1006,Z4860,Z1006,Z1006⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R Z5705 u60 60) u124 124),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u109 Z2358 109),(R Z6992 u94 94),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u23 Z320 23),Z3633,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u23 Z1165 23),(R (R Z5039 u60 60) u124 124),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z1882,Z6064,Z1882,Z1882⟩,⟨(R u49 Z2587 49),Z7233,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z499,Z3875,Z499,Z499⟩,⟨Z1322,(R Z5201 u84 84),Z1322,Z1322⟩,⟨Z2051,(R Z6458 u94 94),Z2051,Z2051⟩,⟨Z2830,(R (R Z7354 u16 16) u80 80),Z2830,Z2830⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4637 u60 60) u124 124),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1436 u60 60),(R Z5411 u84 84),(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨(R u107 Z2228 107),Z6802,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u45 Z3108 45),(R Z7455 u94 94),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3180 u64 64),Z7509,(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4738,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R u93 Z1516 93) u94 94),Z5487,(R (R u93 Z1516 93) u94 94),(R (R u93 Z1516 93) u94 94)⟩,⟨(R u107 Z2269 107),Z6904,(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨(R u1 Z200 1),Z3460,(R Z7773 u94 94),(R u1 Z200 1)⟩,⟨Z1103,(R Z4912 u78 78),Z1103,Z1103⟩,⟨Z1768,(R (R Z5799 u60 60) u124 124),Z1768,Z1768⟩,⟨(R Z2483 u80 80),(R (R Z7056 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z366,Z3708,Z366,Z366⟩,⟨Z1213,(R (R Z5080 u78 78) u84 84),Z1213,Z1213⟩,⟨Z1964,Z6202,Z1964,Z1964⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z7298 u16 16) u80 80) u94 94),(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4172 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1359 u94 94),Z5256,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2077,(R Z6590 u94 94),Z2077,Z2077⟩,⟨(R (R u56 Z2866 56) u64 64),(R (R Z7379 u16 16) u80 80),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3237,Z7573,(R u65 Z63 65)⟩,⟨(R Z933 u84 84),(R Z4767 u78 78),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u23 Z1577 23),Z5627,(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u109 Z2313 109),(R (R Z6930 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z249,Z3521,Z7804,Z249⟩,⟨Z1127,(R Z4947 u84 84),Z1127,Z1127⟩,⟨(R u43 Z1793 43),(R (R Z5844 u60 60) u124 124),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2516 113),(R Z7139 u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z401 u80 80),Z3761,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R Z1275 u29 29),(R Z5125 u78 78),(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨Z1989,(R (R Z6276 u16 16) u80 80),Z1989,Z1989⟩,⟨(R u56 Z2736 56),(R (R Z7317 u16 16) u80 80),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z593,(R (R (R Z4303 u60 60) u84 84) u124 124),Z593,Z593⟩,⟨Z1389,(R Z5340 u84 84),Z1389,Z1389⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6748 u16 16) u80 80),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2965,Z7405,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3321,Z7648,(R u65 Z117 65)⟩,⟨Z994,(R (R Z4810 u60 60) u124 124),Z994,Z994⟩,⟨(R u93 Z1610 93),(R (R Z5684 u60 60) u124 124),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u45 Z2330 45),Z6964,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R Z295 u78 78),Z3598,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u23 Z1153 23),Z4996,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z1859,Z5976,Z1859,Z1859⟩,⟨(R u113 Z2550 113),(R (R Z7186 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z459,Z3830,Z459,Z459⟩,⟨Z1310,(R (R (R Z5175 u60 60) u78 78) u124 124),Z1310,Z1310⟩,⟨Z2032,Z6364,Z2032,Z2032⟩,⟨(R Z2783 u120 120),(R (R Z7337 u16 16) u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4502 u60 60) u124 124),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1414,(R Z5389 u84 84),Z1414,Z1414⟩,⟨Z2206,Z6783,Z2206,Z2206⟩,⟨(R Z2998 u124 124),Z7430,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨Z162,Z3399,Z7683,Z162⟩,⟨Z1010,(R (R Z4873 u60 60) u124 124),Z1010,Z1010⟩,⟨Z1656,(R (R Z5758 u60 60) u124 124),Z1656,Z1656⟩,⟨(R Z2381 u78 78),(R Z7002 u94 94),(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨Z333,Z3641,Z333,Z333⟩,⟨(R u23 Z1169 23),Z5046,(R u23 Z1169 23),(R u23 Z1169 23)⟩,⟨Z1887,Z6082,Z1887,Z1887⟩,⟨(R u113 Z2604 113),Z7246,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z506 u78 78),Z3879,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1326,(R Z5207 u84 84),Z1326,Z1326⟩,⟨(R u56 Z2055 56),Z6480,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R (R Z2837 u87 87) u120 120),(R (R Z7358 u16 16) u80 80),(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4664 u60 60) u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1442,Z5435,Z1442,Z1442⟩,⟨(R u107 Z2233 107),Z6819,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u45 Z3119 45),(R Z7459 u94 94),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u109 Z3145 109),Z7479,(R u1 Z9 1)⟩,⟨Z761,Z4688,Z761,Z761⟩,⟨(R (R Z1463 u84 84) u124 124),Z5445,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u107 Z2238 107),Z6840,(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨Z178,Z3433,(R Z7702 u94 94),Z178⟩,⟨(R u93 Z1076 93),(R (R Z4886 u60 60) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5776 u60 60) u124 124),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7007 u94 94),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z348,Z3671,Z348,Z348⟩,⟨Z1201,(R (R Z5057 u78 78) u84 84),Z1201,Z1201⟩,⟨(R u109 Z1918 109),(R (R Z6108 u16 16) u80 80),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2616 113),(R Z7261 u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z512,Z3884,Z512,Z512⟩,⟨Z1341,(R (R Z5219 u60 60) u124 124),Z1341,Z1341⟩,⟨Z2060,(R Z6536 u94 94),Z2060,Z2060⟩,⟨(R u56 Z2844 56),(R (R (R Z7364 u16 16) u80 80) u94 94),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u128 Z3186 128),(R Z7531 u94 94),(R u65 Z34 65)⟩,⟨Z894,Z4746,Z894,Z894⟩,⟨Z1532,(R (R Z5496 u60 60) u124 124),Z1532,Z1532⟩,⟨(R u107 Z2277 107),(R (R Z6919 u16 16) u80 80),(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨(R u65 Z221 65),Z3467,(R Z7783 u94 94),(R u65 Z221 65)⟩,⟨Z1108,(R Z4921 u84 84),Z1108,Z1108⟩,⟨Z1774,(R (R Z5815 u60 60) u124 124),Z1774,Z1774⟩,⟨(R u49 Z2505 49),(R (R Z7062 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z380,Z3716,Z380,Z380⟩,⟨Z1218,(R (R Z5087 u78 78) u84 84),Z1218,Z1218⟩,⟨Z1970,(R (R Z6246 u16 16) u80 80),Z1970,Z1970⟩,⟨(R u113 Z2708 113),(R (R Z7303 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u107 Z556 107),Z4204,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1368,Z5290,Z1368,Z1368⟩,⟨Z2086,Z6656,Z2086,Z2086⟩,⟨(R u113 Z2924 113),(R (R Z7385 u16 16) u80 80),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3263,(R Z7597 u94 94),(R u65 Z68 65)⟩,⟨Z960,Z4782,Z960,Z960⟩,⟨Z1582,(R (R Z5635 u60 60) u124 124),Z1582,Z1582⟩,⟨(R u109 Z2319 109),(R Z6937 u94 94),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z267,Z3557,Z7819,Z267⟩,⟨Z1137,Z4954,Z1137,Z1137⟩,⟨(R u107 Z1827 107),(R (R Z5854 u60 60) u124 124),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2522,Z7164,Z2522,Z2522⟩⟩,⟨⟨Z406,Z3773,Z406,Z406⟩,⟨Z1283,(R Z5151 u78 78),Z1283,Z1283⟩,⟨Z1994,Z6304,Z1994,Z1994⟩,⟨Z2754,(R (R Z7324 u16 16) u80 80),Z2754,Z2754⟩⟩,⟨⟨Z611,Z4340,Z611,Z611⟩,⟨Z1395,(R Z5354 u84 84),Z1395,Z1395⟩,⟨Z2175,(R (R Z6768 u16 16) u80 80),Z2175,Z2175⟩,⟨Z2979,(R Z7414 u94 94),Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3339,(R Z7656 u94 94),(R u65 Z128 65)⟩,⟨Z999,(R (R Z4835 u60 60) u124 124),Z999,Z999⟩,⟨Z1625,Z5691,Z1625,Z1625⟩,⟨(R u45 Z2335 45),(R Z6973 u94 94),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z300,Z3615,Z300,Z300⟩,⟨(R u23 Z1158 23),(R (R Z5026 u60 60) u124 124),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z1869,Z6008,Z1869,Z1869⟩,⟨(R u113 Z2555 113),Z7200,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z475,Z3848,Z475,Z475⟩,⟨Z1315,(R (R (R Z5184 u60 60) u78 78) u124 124),Z1315,Z1315⟩,⟨Z2043,Z6404,Z2043,Z2043⟩,⟨(R u56 Z2789 56),(R (R Z7343 u16 16) u80 80),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z676,(R (R Z4580 u60 60) u124 124),Z676,Z676⟩,⟨Z1421,(R Z5397 u84 84),Z1421,Z1421⟩,⟨(R u43 Z2221 43),Z6794,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u107 Z3037 107),Z7442,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3158,Z7496,(R u65 Z21 65)⟩,⟨(R Z774 u80 80),(R (R Z4722 u60 60) u124 124),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1506 93),Z5452,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨Z2242,Z6857,Z2242,Z2242⟩⟩,⟨⟨(R Z188 u84 84),Z3439,(R Z7737 u94 94),(R Z188 u84 84)⟩,⟨Z1096,Z4897,Z1096,Z1096⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5787 u60 60) u124 124),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2435,Z7027,Z2435,Z2435⟩⟩,⟨⟨(R Z352 u87 87),Z3680,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u56 (R u23 Z1205 23) 56),(R Z5064 u78 78),(R u56 (R u23 Z1205 23) 56),(R u56 (R u23 Z1205 23) 56)⟩,⟨Z1939,Z6124,Z1939,Z1939⟩,⟨(R u56 Z2640 56),Z7279,(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4038 u60 60) u124 124),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1348,Z5241,Z1348,Z1348⟩,⟨Z2064,Z6552,Z2064,Z2064⟩,⟨(R u56 Z2852 56),(R (R (R Z7368 u16 16) u80 80) u94 94),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u128 Z3198 128),Z7543,(R u1 Z38 1)⟩,⟨Z908,(R Z4751 u78 78),Z908,Z908⟩,⟨Z1537,Z5508,Z1537,Z1537⟩,⟨(R u45 Z2301 45),(R (R (R Z6923 u16 16) u80 80) u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R u65 Z231 65),Z3493,(R Z7788 u94 94),(R u65 Z231 65)⟩,⟨Z1112,(R (R Z4934 u60 60) u124 124),Z1112,Z1112⟩,⟨Z1778,(R (R Z5829 u60 60) u124 124),Z1778,Z1778⟩,⟨(R u113 Z2509 113),(R (R Z7066 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z386,Z3733,Z386,Z386⟩,⟨Z1241,(R (R (R Z5099 u60 60) u78 78) u124 124),Z1241,Z1241⟩,⟨Z1979,(R (R (R Z6258 u16 16) u80 80) u94 94),Z1979,Z1979⟩,⟨(R u113 Z2718 113),(R (R Z7308 u16 16) u80 80),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z565,(R (R Z4244 u60 60) u124 124),Z565,Z565⟩,⟨Z1382,Z5302,Z1382,Z1382⟩,⟨(R Z2096 u120 120),Z6716,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨Z2942,(R (R Z7392 u16 16) u80 80),Z2942,Z2942⟩⟩⟩,⟨⟨⟨Z87,(R u128 Z3306 128),Z7608,Z87⟩,⟨(R (R Z985 u84 84) u87 87),(R Z4791 u84 84),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨(R u23 Z1592 23),(R (R Z5644 u60 60) u124 124),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u109 Z2323 109),Z6947,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z277,Z3575,Z7838,Z277⟩,⟨(R Z1145 u94 94),Z4986,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1837,(R (R Z5866 u60 60) u124 124),Z1837,Z1837⟩,⟨(R u49 Z2526 49),(R (R Z7176 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z429,Z3813,Z429,Z429⟩,⟨(R u93 Z1292 93),(R (R (R Z5162 u60 60) u78 78) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2017,Z6330,Z2017,Z2017⟩,⟨Z2770,(R (R Z7328 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨Z615,(R (R Z4360 u60 60) u124 124),Z615,Z615⟩,⟨Z1407,(R (R (R Z5360 u60 60) u84 84) u124 124),Z1407,Z1407⟩,⟨Z2197,(R (R Z6773 u16 16) u80 80),Z2197,Z2197⟩,⟨Z2991,Z7423,Z2991,Z2991⟩⟩⟩,⟨⟨⟨Z146,Z3363,Z7664,Z146⟩,⟨Z1003,(R (R Z4846 u60 60) u124 124),Z1003,Z1003⟩,⟨Z1636,Z5697,Z1636,Z1636⟩,⟨(R u45 Z2339 45),Z6977,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z309,Z3619,Z309,Z309⟩,⟨(R u23 Z1162 23),Z5034,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z1879,(R (R Z6038 u16 16) u80 80),Z1879,Z1879⟩,⟨Z2575,(R Z7218 u94 94),Z2575,Z2575⟩⟩,⟨⟨Z488,Z3868,Z488,Z488⟩,⟨Z1319,(R Z5196 u84 84),Z1319,Z1319⟩,⟨Z2048,Z6432,Z2048,Z2048⟩,⟨(R u56 (R u23 Z2797 23) 56),(R (R Z7349 u16 16) u80 80),(R u56 (R u23 Z2797 23) 56),(R u56 (R u23 Z2797 23) 56)⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4612 u60 60) u124 124),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1430,(R (R (R Z5405 u60 60) u84 84) u124 124),Z1430,Z1430⟩,⟨(R u43 Z2225 43),Z6798,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u107 Z3045 107),Z7449,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3177,Z7506,(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4728 u60 60) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R u93 Z1513 93) u94 94),Z5481,(R (R u93 Z1513 93) u94 94),(R (R u93 Z1513 93) u94 94)⟩,⟨(R u43 Z2247 43),Z6874,(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨(R Z192 u84 84),Z3455,(R Z7769 u94 94),(R Z192 u84 84)⟩,⟨Z1100,(R Z4906 u78 78),Z1100,Z1100⟩,⟨Z1754,(R (R Z5793 u60 60) u124 124),Z1754,Z1754⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7053 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z357,Z3686,Z357,Z357⟩,⟨(R u23 Z1209 23),(R (R Z5075 u78 78) u84 84),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z1956,Z6160,Z1956,Z1956⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R Z7295 u16 16) u80 80),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4110 u60 60) u124 124),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1355 u94 94),Z5246,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u56 Z2068 56),(R Z6576 u94 94),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R (R u56 Z2862 56) u64 64),(R (R Z7373 u16 16) u80 80),(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3234 u64 64),Z7561,(R u1 Z44 1)⟩,⟨(R Z930 u84 84),(R Z4758 u78 78),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1541 u29 29),Z5618,(R Z1541 u29 29),(R Z1541 u29 29)⟩,⟨(R u45 Z2310 45),(R (R Z6927 u16 16) u80 80),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3510,Z7797,(R u65 Z239 65)⟩,⟨Z1122,(R Z4943 u84 84),Z1122,Z1122⟩,⟨Z1782,Z5837,Z1782,Z1782⟩,⟨(R u113 Z2513 113),Z7085,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z395,Z3758,Z395,Z395⟩,⟨(R (R (R Z1252 u84 84) u87 87) u120 120),(R Z5118 u78 78),(R (R (R Z1252 u84 84) u87 87) u120 120),(R (R (R Z1252 u84 84) u87 87) u120 120)⟩,⟨Z1985,(R (R Z6263 u16 16) u80 80),Z1985,Z1985⟩,⟨(R u113 Z2726 113),(R (R Z7314 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4294 u84 84),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1386,(R (R Z5311 u60 60) u124 124),Z1386,Z1386⟩,⟨(R Z2101 u120 120),Z6726,(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨Z2956,Z7401,Z2956,Z2956⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u128 (R (R Z3315 u120 120) u124 124) 128),(R Z7643 u94 94),(R u1 Z100 1)⟩,⟨Z991,(R Z4797 u84 84),Z991,Z991⟩,⟨Z1604,Z5652,Z1604,Z1604⟩,⟨(R u109 Z2327 109),Z6961,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z289,Z3582,Z289,Z289⟩,⟨(R u23 Z1150 23),Z4993,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z1850,Z5960,Z1850,Z1850⟩,⟨(R u49 Z2531 49),(R (R Z7180 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3827,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1307,(R Z5170 u78 78),Z1307,Z1307⟩,⟨Z2022,Z6344,Z2022,Z2022⟩,⟨Z2780,(R (R Z7333 u16 16) u80 80),Z2780,Z2780⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z4459 u60 60) u124 124),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1411,(R Z5385 u84 84),Z1411,Z1411⟩,⟨Z2203,Z6779,Z2203,Z2203⟩,⟨(R Z2995 u124 124),Z7427,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨Z159,Z3393,Z7675,Z159⟩,⟨Z1007,(R (R Z4865 u60 60) u124 124),Z1007,Z1007⟩,⟨(R (R Z1649 u16 16) u64 64),(R (R Z5706 u60 60) u124 124),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u109 Z2360 109),Z6996,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z328,Z3635,Z328,Z328⟩,⟨(R u23 Z1166 23),Z5042,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z1884,(R Z6068 u94 94),Z1884,Z1884⟩,⟨(R u49 Z2591 49),Z7234,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z500,Z3876,Z500,Z500⟩,⟨Z1323,(R Z5203 u84 84),Z1323,Z1323⟩,⟨(R u56 Z2052 56),(R Z6460 u94 94),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R Z2834 u120 120),(R (R Z7355 u16 16) u80 80),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z696,(R (R Z4639 u60 60) u124 124),Z696,Z696⟩,⟨(R Z1437 u60 60),(R (R (R Z5415 u60 60) u84 84) u124 124),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u107 Z2229 107),Z6804,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u45 Z3111 45),(R Z7456 u94 94),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3181 u64 64),(R Z7522 u94 94),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4739,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R u93 Z1517 93) u94 94),Z5489,(R (R u93 Z1517 93) u94 94),(R (R u93 Z1517 93) u94 94)⟩,⟨(R u107 Z2270 107),Z6905,(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨(R u1 Z201 1),Z3462,(R Z7774 u94 94),(R u1 Z201 1)⟩,⟨Z1104,(R Z4915 u78 78),Z1104,Z1104⟩,⟨Z1770,(R (R Z5804 u60 60) u124 124),Z1770,Z1770⟩,⟨(R u49 Z2491 49),(R (R Z7058 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z374 u16 16),Z3710,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u56 Z1214 56),(R (R Z5081 u78 78) u84 84),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z1965,(R (R Z6234 u16 16) u80 80),Z1965,Z1965⟩,⟨(R u49 Z2682 49),(R (R Z7299 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u107 Z547 107),(R (R (R Z4178 u60 60) u78 78) u124 124),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1360,(R (R Z5274 u60 60) u124 124),Z1360,Z1360⟩,⟨Z2079,(R Z6592 u94 94),Z2079,Z2079⟩,⟨Z2893,(R (R Z7380 u16 16) u80 80),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u128 Z3238 128),Z7574,(R u65 Z64 65)⟩,⟨Z934,(R Z4768 u84 84),Z934,Z934⟩,⟨Z1578,(R (R Z5629 u60 60) u124 124),Z1578,Z1578⟩,⟨(R u109 Z2314 109),Z6932,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z258,Z3536,Z7805,Z258⟩,⟨Z1128,(R (R (R Z4949 u60 60) u84 84) u124 124),Z1128,Z1128⟩,⟨Z1807,Z5846,Z1807,Z1807⟩,⟨(R u113 Z2517 113),(R Z7142 u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z402,Z3762,Z402,Z402⟩,⟨(R Z1276 u29 29),(R Z5126 u78 78),(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨Z1990,(R (R Z6280 u16 16) u80 80),Z1990,Z1990⟩,⟨(R u56 Z2737 56),(R (R Z7320 u16 16) u80 80),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z594,(R (R (R Z4304 u60 60) u84 84) u124 124),Z594,Z594⟩,⟨Z1390,(R Z5347 u84 84),Z1390,Z1390⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6764 u16 16) u80 80),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2966,Z7406,Z2966,Z2966⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3325,(R Z7652 u94 94),(R u65 Z118 65)⟩,⟨Z995,Z4811,Z995,Z995⟩,⟨(R u93 Z1611 93),Z5685,(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u45 Z2331 45),Z6966,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z296,Z3601,Z296,Z296⟩,⟨(R u23 Z1154 23),(R (R Z4999 u60 60) u124 124),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1862,Z5980,Z1862,Z1862⟩,⟨(R u113 Z2551 113),Z7190,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z466,Z3831,Z466,Z466⟩,⟨Z1311,(R Z5177 u78 78),Z1311,Z1311⟩,⟨Z2034,(R Z6368 u94 94),Z2034,Z2034⟩,⟨(R Z2784 u120 120),(R (R Z7338 u16 16) u80 80),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4503 u60 60) u124 124),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1415,(R Z5392 u84 84),Z1415,Z1415⟩,⟨(R u43 Z2212 43),(R Z6784 u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2999,Z7432,Z2999,Z2999⟩⟩⟩,⟨⟨⟨Z164,Z3403,(R Z7688 u94 94),Z164⟩,⟨Z1011,Z4876,Z1011,Z1011⟩,⟨(R u128 Z1658 128),(R (R Z5765 u60 60) u124 124),(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7003 u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z335,Z3642,Z335,Z335⟩,⟨(R u23 Z1170 23),(R (R Z5048 u60 60) u124 124),(R u23 Z1170 23),(R u23 Z1170 23)⟩,⟨Z1888,Z6084,Z1888,Z1888⟩,⟨(R u113 Z2605 113),(R Z7248 u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z507 u78 78),Z3880,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1327,Z5209,Z1327,Z1327⟩,⟨Z2056,Z6484,Z2056,Z2056⟩,⟨(R (R Z2838 u87 87) u120 120),(R (R Z7359 u16 16) u80 80),(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4681 u60 60) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1445,Z5436,Z1445,Z1445⟩,⟨(R u107 Z2234 107),(R Z6820 u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u109 Z3134 109),Z7463,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R u109 (R u93 Z3147 93) 109),Z7480,(R u1 Z18 1)⟩,⟨Z764,Z4692,Z764,Z764⟩,⟨(R (R Z1464 u84 84) u124 124),Z5446,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u107 Z2239 107),Z6843,(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨Z180,Z3434,(R Z7703 u94 94),Z180⟩,⟨(R u93 Z1077 93),Z4887,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5777,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7012,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R Z349 u87 87),Z3672,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u23 Z1202 23),(R Z5058 u78 78),(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨(R u109 Z1924 109),Z6112,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2617 113),(R Z7263 u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u43 Z516 43),Z3885,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1342,Z5220,Z1342,Z1342⟩,⟨(R u56 Z2061 56),Z6538,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u56 Z2846 56),(R (R (R Z7365 u16 16) u80 80) u94 94),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩⟩,⟨⟨⟨Z35,Z3189,(R Z7534 u94 94),Z35⟩,⟨Z904,(R (R Z4748 u60 60) u124 124),Z904,Z904⟩,⟨Z1533,(R (R Z5500 u60 60) u124 124),Z1533,Z1533⟩,⟨(R Z2294 u124 124),(R (R Z6920 u16 16) u80 80),(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨(R u65 Z225 65),Z3488,(R Z7784 u94 94),(R u65 Z225 65)⟩,⟨Z1109,Z4924,Z1109,Z1109⟩,⟨Z1775,Z5818,Z1775,Z1775⟩,⟨(R u113 Z2506 113),(R (R Z7063 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z382,Z3719,Z382,Z382⟩,⟨(R u56 Z1219 56),(R Z5089 u78 78),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z1972,(R (R Z6248 u16 16) u80 80),Z1972,Z1972⟩,⟨(R u113 Z2712 113),(R (R Z7304 u16 16) u80 80),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4241 u60 60) u124 124),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1369,(R (R Z5295 u60 60) u124 124),Z1369,Z1369⟩,⟨Z2088,Z6676,Z2088,Z2088⟩,⟨(R u113 Z2928 113),(R (R Z7388 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u128 Z3293 128),(R Z7600 u94 94),(R u65 Z69 65)⟩,⟨Z982,(R Z4786 u84 84),Z982,Z982⟩,⟨(R u23 Z1589 23),Z5637,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u109 Z2320 109),Z6940,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z270,Z3560,Z7833,Z270⟩,⟨Z1140,(R (R Z4963 u60 60) u124 124),Z1140,Z1140⟩,⟨(R u107 Z1828 107),(R (R Z5860 u60 60) u124 124),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2523 49),(R (R Z7173 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3794,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1284,(R (R (R Z5154 u60 60) u78 78) u124 124),Z1284,Z1284⟩,⟨Z1995,Z6312,Z1995,Z1995⟩,⟨Z2759,(R (R Z7325 u16 16) u80 80),Z2759,Z2759⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4357 u60 60) u124 124),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1397,(R Z5355 u84 84),Z1397,Z1397⟩,⟨Z2176,(R (R Z6769 u16 16) u80 80),Z2176,Z2176⟩,⟨Z2982,Z7415,Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3351,(R Z7657 u94 94),(R u65 Z130 65)⟩,⟨Z1000,Z4836,Z1000,Z1000⟩,⟨Z1626,Z5692,Z1626,Z1626⟩,⟨(R u45 Z2336 45),Z6974,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u23 Z303 23),Z3616,(R u23 Z303 23),(R u23 Z303 23)⟩,⟨(R u23 Z1159 23),Z5029,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z1875,Z6012,Z1875,Z1875⟩,⟨(R u113 Z2556 113),Z7203,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z477,Z3854,Z477,Z477⟩,⟨Z1316,(R (R (R Z5190 u60 60) u78 78) u124 124),Z1316,Z1316⟩,⟨Z2044,Z6412,Z2044,Z2044⟩,⟨(R u56 (R u23 Z2794 23) 56),(R (R (R Z7344 u16 16) u80 80) u94 94),(R u56 (R u23 Z2794 23) 56),(R u56 (R u23 Z2794 23) 56)⟩⟩,⟨⟨Z677,Z4584,Z677,Z677⟩,⟨Z1424,(R Z5398 u84 84),Z1424,Z1424⟩,⟨(R u43 Z2222 43),Z6795,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u107 Z3041 107),(R Z7444 u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3165,Z7502,(R u65 Z22 65)⟩,⟨(R Z775 u80 80),(R (R Z4723 u60 60) u124 124),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u93 Z1507 93),Z5453,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u43 Z2243 43),Z6858,(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨Z189,Z3451,(R Z7738 u94 94),Z189⟩,⟨Z1097,(R (R Z4901 u60 60) u124 124),Z1097,Z1097⟩,⟨Z1731,Z5788,Z1731,Z1731⟩,⟨(R Z2456 u64 64),Z7031,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z353,Z3682,Z353,Z353⟩,⟨(R u23 Z1206 23),(R Z5065 u78 78),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z1943,Z6132,Z1943,Z1943⟩,⟨(R u56 Z2647 56),Z7288,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4040 u60 60) u124 124),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1349,Z5242,Z1349,Z1349⟩,⟨(R u56 Z2065 56),Z6556,(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u56 Z2853 56),(R (R Z7370 u16 16) u80 80),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3209 u94 94),Z7544,(R u1 Z39 1)⟩,⟨Z926,(R (R Z4752 u78 78) u84 84),Z926,Z926⟩,⟨Z1538,Z5593,Z1538,Z1538⟩,⟨(R u45 Z2306 45),(R (R Z6924 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3495,(R Z7789 u94 94),(R u65 Z232 65)⟩,⟨Z1113,Z4935,Z1113,Z1113⟩,⟨Z1779,Z5831,Z1779,Z1779⟩,⟨(R u113 Z2510 113),Z7070,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z389,Z3735,Z389,Z389⟩,⟨(R (R (R Z1249 u84 84) u87 87) u120 120),(R Z5101 u78 78),(R (R (R Z1249 u84 84) u87 87) u120 120),(R (R (R Z1249 u84 84) u87 87) u120 120)⟩,⟨Z1981,(R (R (R Z6260 u16 16) u80 80) u94 94),Z1981,Z1981⟩,⟨(R u113 Z2719 113),(R (R Z7310 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z579,(R Z4274 u84 84),Z579,Z579⟩,⟨Z1383,(R (R Z5304 u60 60) u124 124),Z1383,Z1383⟩,⟨(R Z2098 u120 120),Z6717,(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨Z2946,(R (R Z7393 u16 16) u80 80),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u128 (R (R Z3311 u120 120) u124 124) 128),Z7624,(R u1 Z89 1)⟩,⟨(R Z986 u84 84),(R Z4792 u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u93 Z1599 93),Z5645,(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u109 Z2324 109),Z6949,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z283,Z3578,Z7843,Z283⟩,⟨(R Z1146 u94 94),(R (R Z4988 u60 60) u124 124),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1841,(R (R Z5867 u60 60) u124 124),Z1841,Z1841⟩,⟨(R u49 Z2528 49),(R (R Z7177 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3817,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1293 93),(R Z5164 u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2018,Z6332,Z2018,Z2018⟩,⟨Z2777,(R (R Z7329 u16 16) u80 80),Z2777,Z2777⟩⟩,⟨⟨(R Z616 u80 80),Z4364,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1408,(R Z5361 u84 84),Z1408,Z1408⟩,⟨Z2200,(R (R Z6774 u16 16) u80 80),Z2200,Z2200⟩,⟨Z2992,Z7424,Z2992,Z2992⟩⟩⟩,⟨⟨⟨Z149,Z3375,Z7669,Z149⟩,⟨Z1004,Z4847,Z1004,Z1004⟩,⟨(R Z1646 u16 16),(R (R Z5699 u60 60) u124 124),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u109 Z2356 109),Z6978,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u23 Z310 23),Z3620,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u23 Z1163 23),Z5035,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z1880,(R (R Z6040 u16 16) u80 80),Z1880,Z1880⟩,⟨(R u49 Z2576 49),(R Z7229 u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z489,Z3873,Z489,Z489⟩,⟨Z1320,(R Z5199 u84 84),Z1320,Z1320⟩,⟨Z2049,Z6440,Z2049,Z2049⟩,⟨(R u23 Z2807 23),(R (R Z7351 u16 16) u80 80),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R Z693 u16 16),Z4616,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1434,(R (R (R Z5409 u60 60) u84 84) u124 124),Z1434,Z1434⟩,⟨(R u107 Z2226 107),Z6800,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3047 u124 124),Z7450,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3178,Z7507,(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4734,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R u93 Z1514 93) u94 94),(R (R Z5485 u60 60) u124 124),(R (R u93 Z1514 93) u94 94),(R (R u93 Z1514 93) u94 94)⟩,⟨(R u43 Z2249 43),(R (R Z6885 u16 16) u80 80),(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨(R Z193 u84 84),Z3456,(R Z7771 u94 94),(R Z193 u84 84)⟩,⟨Z1101,(R Z4908 u78 78),Z1101,Z1101⟩,⟨Z1755,Z5794,Z1755,Z1755⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7054 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z359,Z3688,Z359,Z359⟩,⟨(R u56 (R u23 Z1210 23) 56),(R (R Z5076 u78 78) u84 84),(R u56 (R u23 Z1210 23) 56),(R u56 (R u23 Z1210 23) 56)⟩,⟨Z1959,Z6176,Z1959,Z1959⟩,⟨(R (R Z2677 u84 84) u120 120),(R (R Z7296 u16 16) u80 80),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R u43 Z532 43),(R (R Z4112 u60 60) u124 124),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R Z1356 u94 94),Z5252,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u56 Z2069 56),(R Z6584 u94 94),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R (R u56 Z2864 56) u64 64),(R (R Z7374 u16 16) u80 80),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3235 u64 64),(R Z7569 u94 94),(R u1 Z45 1)⟩,⟨(R Z931 u84 84),(R Z4761 u78 78),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1545,Z5620,Z1545,Z1545⟩,⟨(R u45 Z2311 45),(R (R Z6928 u16 16) u80 80),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z244,Z3515,Z7799,Z244⟩,⟨Z1124,(R Z4944 u84 84),Z1124,Z1124⟩,⟨Z1784,(R (R Z5840 u60 60) u124 124),Z1784,Z1784⟩,⟨(R u113 Z2514 113),Z7091,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z398,Z3759,Z398,Z398⟩,⟨(R (R Z1253 u84 84) u120 120),(R Z5121 u78 78),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨Z1986,(R (R Z6264 u16 16) u80 80),Z1986,Z1986⟩,⟨Z2731,(R (R Z7315 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨(R Z590 u16 16),(R (R (R Z4301 u60 60) u84 84) u124 124),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1387,Z5312,Z1387,Z1387⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6732 u16 16) u80 80),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2963,(R Z7402 u94 94),Z2963,Z2963⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u128 (R (R Z3316 u120 120) u124 124) 128),Z7644,(R u65 Z115 65)⟩,⟨Z992,(R Z4798 u84 84),Z992,Z992⟩,⟨Z1605,(R (R Z5669 u60 60) u124 124),Z1605,Z1605⟩,⟨(R u109 Z2328 109),(R Z6962 u94 94),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z292,Z3583,Z292,Z292⟩,⟨(R u23 Z1151 23),Z4994,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1853,(R (R Z5968 u16 16) u80 80),Z1853,Z1853⟩,⟨(R u49 Z2532 49),(R (R Z7182 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3828,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1308,(R Z5171 u78 78),Z1308,Z1308⟩,⟨Z2026,Z6352,Z2026,Z2026⟩,⟨(R Z2781 u120 120),(R (R (R Z7334 u16 16) u80 80) u94 94),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u45 Z625 45),(R (R Z4460 u60 60) u124 124),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1412,(R (R (R Z5387 u60 60) u84 84) u124 124),Z1412,Z1412⟩,⟨Z2204,Z6780,Z2204,Z2204⟩,⟨(R Z2996 u124 124),Z7428,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨Z160,Z3394,Z7678,Z160⟩,⟨Z1008,Z4868,Z1008,Z1008⟩,⟨(R (R Z1650 u16 16) u64 64),Z5707,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 Z2361 109),Z6997,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z330,Z3637,Z330,Z330⟩,⟨(R u23 Z1167 23),(R (R Z5044 u60 60) u124 124),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z1885,Z6070,Z1885,Z1885⟩,⟨(R u113 Z2602 113),Z7236,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z501,Z3877,Z501,Z501⟩,⟨Z1324,(R (R (R Z5205 u60 60) u84 84) u124 124),Z1324,Z1324⟩,⟨Z2053,Z6464,Z2053,Z2053⟩,⟨(R (R Z2835 u87 87) u120 120),(R (R Z7356 u16 16) u80 80),(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨(R Z697 u16 16),(R (R Z4640 u60 60) u124 124),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R Z1439 u60 60),(R (R (R Z5416 u60 60) u84 84) u124 124),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u107 Z2230 107),Z6808,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u45 Z3113 45),(R Z7457 u94 94),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z3182 u64 64),Z7523,(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4742,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1518 93),(R (R Z5491 u60 60) u124 124),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u107 Z2272 107),(R Z6908 u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨(R u1 Z206 1),Z3463,(R Z7778 u94 94),(R u1 Z206 1)⟩,⟨Z1105,(R (R (R Z4918 u60 60) u78 78) u124 124),Z1105,Z1105⟩,⟨Z1771,(R (R Z5808 u60 60) u124 124),Z1771,Z1771⟩,⟨(R u49 Z2492 49),(R (R (R Z7059 u16 16) u80 80) u94 94),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z377 u16 16),Z3712,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1215,(R (R Z5083 u78 78) u84 84),Z1215,Z1215⟩,⟨Z1966,(R (R Z6236 u16 16) u80 80),Z1966,Z1966⟩,⟨(R u49 Z2687 49),(R (R Z7300 u16 16) u80 80),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u107 Z548 107),(R (R (R Z4180 u60 60) u78 78) u124 124),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1361,(R (R Z5282 u60 60) u124 124),Z1361,Z1361⟩,⟨Z2080,(R Z6594 u94 94),Z2080,Z2080⟩,⟨(R u49 Z2898 49),(R (R Z7381 u16 16) u80 80),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u128 Z3239 128),Z7576,(R u65 Z65 65)⟩,⟨Z936,Z4771,Z936,Z936⟩,⟨Z1579,Z5630,Z1579,Z1579⟩,⟨(R u109 Z2315 109),Z6933,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z261,Z3540,Z7808,Z261⟩,⟨Z1131,(R Z4950 u84 84),Z1131,Z1131⟩,⟨(R u107 Z1815 107),(R (R Z5850 u60 60) u124 124),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2518 113),Z7146,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z403 u80 80),Z3763,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1278,(R Z5131 u78 78),Z1278,Z1278⟩,⟨Z1991,(R (R Z6284 u16 16) u80 80),Z1991,Z1991⟩,⟨(R u56 Z2748 56),(R (R Z7321 u16 16) u80 80),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z599,(R Z4305 u84 84),Z599,Z599⟩,⟨Z1391,(R (R (R Z5349 u60 60) u84 84) u124 124),Z1391,Z1391⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6765 u16 16) u80 80),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2968 u60 60),Z7407,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3327,(R Z7653 u94 94),(R u65 Z125 65)⟩,⟨Z996,Z4812,Z996,Z996⟩,⟨(R u93 Z1614 93),Z5686,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u45 Z2332 45),Z6967,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R Z297 u78 78),Z3602,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u23 Z1155 23),Z5000,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z1863,Z5984,Z1863,Z1863⟩,⟨(R u113 Z2552 113),Z7191,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z470,Z3842,Z470,Z470⟩,⟨Z1312,(R (R (R Z5180 u60 60) u78 78) u124 124),Z1312,Z1312⟩,⟨Z2035,Z6372,Z2035,Z2035⟩,⟨Z2785,(R (R Z7339 u16 16) u80 80),Z2785,Z2785⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4504 u60 60) u124 124),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1416,(R (R (R Z5394 u60 60) u84 84) u124 124),Z1416,Z1416⟩,⟨(R u43 Z2213 43),Z6785,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u43 Z3011 43),Z7434,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩,⟨⟨⟨Z172,Z3405,Z7694,Z172⟩,⟨Z1014,(R (R Z4880 u60 60) u124 124),Z1014,Z1014⟩,⟨(R u128 Z1660 128),Z5769,(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7004 u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z341,Z3652,Z341,Z341⟩,⟨(R u23 Z1171 23),(R (R Z5054 u60 60) u124 124),(R u23 Z1171 23),(R u23 Z1171 23)⟩,⟨Z1889,Z6088,Z1889,Z1889⟩,⟨(R u113 Z2612 113),Z7255,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z508 u78 78),Z3881,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1335,Z5210,Z1335,Z1335⟩,⟨(R u56 Z2057 56),Z6496,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R Z2839 u87 87),(R (R Z7360 u16 16) u80 80),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4682 u60 60) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1451,(R (R Z5440 u60 60) u124 124),Z1451,Z1451⟩,⟨(R u107 Z2235 107),Z6824,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u109 Z3137 109),Z7465,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R u109 (R u93 Z3150 93) 109),Z7489,(R u65 Z19 65)⟩,⟨(R Z772 u80 80),(R (R Z4700 u60 60) u124 124),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1465 u84 84) u124 124),Z5448,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u107 Z2240 107),Z6844,(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨Z182,Z3436,(R Z7733 u94 94),Z182⟩,⟨(R Z1091 u87 87),(R (R Z4891 u60 60) u124 124),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5780 u60 60) u124 124),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7018,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R Z350 u87 87),Z3675,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u23 Z1203 23),(R Z5060 u78 78),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨(R u109 Z1925 109),Z6116,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2626,Z7269,Z2626,Z2626⟩⟩,⟨⟨(R u43 Z519 43),Z3886,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1343,Z5221,Z1343,Z1343⟩,⟨Z2062,Z6540,Z2062,Z2062⟩,⟨(R u56 Z2847 56),(R (R (R Z7366 u16 16) u80 80) u94 94),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u128 Z3195 128),(R Z7535 u94 94),(R u1 Z36 1)⟩,⟨Z905,Z4749,Z905,Z905⟩,⟨Z1535,(R (R Z5506 u60 60) u124 124),Z1535,Z1535⟩,⟨(R u45 Z2299 45),(R (R Z6921 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3489,(R Z7785 u94 94),(R u65 Z226 65)⟩,⟨Z1110,Z4925,Z1110,Z1110⟩,⟨Z1776,(R (R Z5820 u60 60) u124 124),Z1776,Z1776⟩,⟨(R u113 Z2507 113),(R (R Z7064 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z383,Z3722,Z383,Z383⟩,⟨(R u56 Z1220 56),(R Z5094 u78 78),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z1973,(R (R Z6254 u16 16) u80 80),Z1973,Z1973⟩,⟨(R u113 Z2713 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4242 u60 60) u124 124),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1371,(R (R Z5300 u60 60) u124 124),Z1371,Z1371⟩,⟨Z2090,Z6680,Z2090,Z2090⟩,⟨(R u113 Z2934 113),(R (R Z7389 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u128 Z3294 128),(R Z7601 u94 94),(R u65 Z70 65)⟩,⟨(R (R Z983 u84 84) u87 87),(R Z4787 u84 84),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨(R u23 Z1590 23),(R (R Z5640 u60 60) u124 124),(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u109 Z2321 109),Z6941,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z272,Z3572,Z7834,Z272⟩,⟨(R Z1142 u94 94),Z4965,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u107 Z1830 107),(R (R Z5861 u60 60) u124 124),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2524 49),(R (R Z7174 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z420 1),Z3800,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1286 93),(R Z5158 u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1996,(R Z6316 u94 94),Z1996,Z1996⟩,⟨Z2768,(R (R Z7326 u16 16) u80 80),Z2768,Z2768⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4358 u60 60) u124 124),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1400,(R Z5356 u84 84),Z1400,Z1400⟩,⟨Z2177,(R (R (R Z6770 u16 16) u80 80) u94 94),Z2177,Z2177⟩,⟨Z2989,Z7418,Z2989,Z2989⟩⟩⟩,⟨⟨⟨Z139,Z3352,(R Z7658 u94 94),Z139⟩,⟨Z1001,Z4837,Z1001,Z1001⟩,⟨Z1627,(R (R Z5695 u60 60) u124 124),Z1627,Z1627⟩,⟨(R u45 Z2337 45),Z6975,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u23 Z306 23),Z3617,(R u23 Z306 23),(R u23 Z306 23)⟩,⟨(R u23 Z1160 23),Z5031,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z1876,Z6016,Z1876,Z1876⟩,⟨(R u113 Z2557 113),Z7205,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z478,Z3861,Z478,Z478⟩,⟨Z1317,(R (R (R Z5191 u60 60) u78 78) u124 124),Z1317,Z1317⟩,⟨Z2046,(R Z6416 u94 94),Z2046,Z2046⟩,⟨(R u56 Z2795 56),(R (R Z7345 u16 16) u80 80),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z679,Z4592,Z679,Z679⟩,⟨Z1425,(R (R (R Z5400 u60 60) u84 84) u124 124),Z1425,Z1425⟩,⟨(R u43 Z2223 43),Z6796,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u107 Z3042 107),Z7445,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3167,(R Z7503 u94 94),(R u65 Z23 65)⟩,⟨Z776,(R (R Z4724 u60 60) u124 124),Z776,Z776⟩,⟨(R u93 Z1509 93),(R (R Z5470 u60 60) u124 124),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u43 Z2244 43),Z6869,(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨(R Z190 u84 84),Z3452,(R Z7739 u94 94),(R Z190 u84 84)⟩,⟨Z1098,(R (R Z4902 u60 60) u124 124),Z1098,Z1098⟩,⟨Z1742,Z5789,Z1742,Z1742⟩,⟨(R Z2457 u16 16),Z7032,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z354,Z3683,Z354,Z354⟩,⟨(R u23 Z1207 23),(R (R (R Z5070 u60 60) u78 78) u124 124),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z1950,Z6140,Z1950,Z1950⟩,⟨(R Z2652 u60 60),(R (R Z7293 u16 16) u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u43 Z528 43),Z4044,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1353,(R (R Z5244 u60 60) u124 124),Z1353,Z1353⟩,⟨(R u56 Z2066 56),Z6560,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u56 Z2859 56),(R (R Z7371 u16 16) u80 80),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3211,Z7552,(R u1 Z41 1)⟩,⟨Z927,(R Z4753 u78 78),Z927,Z927⟩,⟨Z1539,(R (R Z5595 u60 60) u124 124),Z1539,Z1539⟩,⟨(R u45 Z2308 45),(R (R Z6925 u16 16) u80 80),(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3496,(R Z7791 u94 94),(R u65 Z233 65)⟩,⟨Z1114,(R Z4939 u84 84),Z1114,Z1114⟩,⟨Z1780,(R (R Z5835 u60 60) u124 124),Z1780,Z1780⟩,⟨(R u113 Z2511 113),Z7074,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z391,Z3737,Z391,Z391⟩,⟨(R (R (R Z1250 u84 84) u87 87) u120 120),(R Z5115 u78 78),(R (R (R Z1250 u84 84) u87 87) u120 120),(R (R (R Z1250 u84 84) u87 87) u120 120)⟩,⟨Z1982,(R (R Z6261 u16 16) u80 80),Z1982,Z1982⟩,⟨(R u113 Z2720 113),(R (R (R Z7311 u16 16) u80 80) u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4276 u84 84),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1384,Z5306,Z1384,Z1384⟩,⟨(R Z2099 u120 120),Z6719,(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨Z2952,Z7398,Z2952,Z2952⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u128 (R (R Z3312 u120 120) u124 124) 128),Z7627,(R u1 Z91 1)⟩,⟨(R Z988 u87 87),(R Z4794 u84 84),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u93 Z1601 93),(R (R Z5650 u60 60) u124 124),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u109 Z2325 109),Z6954,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z285,Z3579,Z285,Z285⟩,⟨(R Z1147 u94 94),Z4989,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1847,(R (R Z5872 u60 60) u124 124),Z1847,Z1847⟩,⟨(R u49 Z2529 49),(R (R Z7178 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3823,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u93 Z1299 93),(R Z5166 u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2020,Z6336,Z2020,Z2020⟩,⟨Z2778,(R (R Z7330 u16 16) u80 80),Z2778,Z2778⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4457 u60 60) u124 124),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1409,(R Z5362 u84 84),Z1409,Z1409⟩,⟨Z2201,(R (R Z6775 u16 16) u80 80),Z2201,Z2201⟩,⟨(R Z2993 u124 124),(R Z7425 u94 94),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨Z152,Z3378,Z7673,Z152⟩,⟨Z1005,Z4848,Z1005,Z1005⟩,⟨(R Z1647 u64 64),Z5701,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u109 Z2357 109),Z6980,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u23 Z314 23),Z3632,(R u23 Z314 23),(R u23 Z314 23)⟩,⟨(R u23 Z1164 23),Z5036,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z1881,Z6044,Z1881,Z1881⟩,⟨(R u49 Z2579 49),Z7230,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z495,Z3874,Z495,Z495⟩,⟨Z1321,(R Z5200 u84 84),Z1321,Z1321⟩,⟨Z2050,Z6456,Z2050,Z2050⟩,⟨Z2827,(R (R (R Z7353 u16 16) u80 80) u94 94),Z2827,Z2827⟩⟩,⟨⟨(R Z694 u16 16),Z4624,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1435 u60 60),(R Z5410 u84 84),(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u107 Z2227 107),Z6801,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3105,Z7451,Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3179 u64 64),Z7508,(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4736,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R u93 Z1515 93) u94 94),Z5486,(R (R u93 Z1515 93) u94 94),(R (R u93 Z1515 93) u94 94)⟩,⟨(R u43 Z2251 43),(R (R Z6901 u16 16) u80 80),(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨(R u1 Z195 1),Z3458,(R Z7772 u94 94),(R u1 Z195 1)⟩,⟨Z1102,(R Z4909 u78 78),Z1102,Z1102⟩,⟨Z1756,Z5797,Z1756,Z1756⟩,⟨(R u128 Z2475 128),(R (R Z7055 u16 16) u80 80),(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨Z365,Z3707,Z365,Z365⟩,⟨(R u56 (R u23 Z1211 23) 56),(R (R Z5079 u78 78) u84 84),(R u56 (R u23 Z1211 23) 56),(R u56 (R u23 Z1211 23) 56)⟩,⟨Z1962,(R Z6200 u94 94),Z1962,Z1962⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R Z7297 u16 16) u80 80),(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4126 u78 78) u84 84),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1358 u94 94),(R (R Z5255 u60 60) u124 124),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2076,(R Z6588 u94 94),Z2076,Z2076⟩,⟨(R (R u56 Z2865 56) u64 64),(R (R Z7375 u16 16) u80 80),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3236 u64 64),Z7571,(R u65 Z62 65)⟩,⟨(R Z932 u84 84),(R (R (R Z4765 u60 60) u78 78) u124 124),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1572,(R (R Z5622 u60 60) u124 124),Z1572,Z1572⟩,⟨(R u45 Z2312 45),(R (R Z6929 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z247,Z3517,Z7803,Z247⟩,⟨Z1125,(R Z4945 u84 84),Z1125,Z1125⟩,⟨(R u43 Z1789 43),Z5842,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2515 113),Z7115,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z400 u80 80),Z3760,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1254,(R (R (R Z5124 u60 60) u78 78) u124 124),Z1254,Z1254⟩,⟨Z1988,(R (R Z6270 u16 16) u80 80),Z1988,Z1988⟩,⟨Z2734,(R (R Z7316 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R Z591 u16 16),(R (R (R Z4302 u60 60) u84 84) u124 124),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1388,(R (R (R Z5324 u60 60) u84 84) u124 124),Z1388,Z1388⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6745,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2964,Z7403,Z2964,Z2964⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3317,Z7647,(R u65 Z116 65)⟩,⟨Z993,Z4805,Z993,Z993⟩,⟨Z1608,(R (R Z5677 u60 60) u124 124),Z1608,Z1608⟩,⟨Z2329,Z6963,Z2329,Z2329⟩⟩,⟨⟨(R Z294 u78 78),Z3585,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u23 Z1152 23),Z4995,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z1858,Z5972,Z1858,Z1858⟩,⟨(R u113 Z2549 113),(R (R Z7184 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z455,Z3829,Z455,Z455⟩,⟨Z1309,(R Z5173 u78 78),Z1309,Z1309⟩,⟨Z2028,Z6356,Z2028,Z2028⟩,⟨(R Z2782 u120 120),(R (R Z7335 u16 16) u80 80),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u45 Z627 45),(R (R Z4501 u60 60) u124 124),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1413,(R Z5388 u84 84),Z1413,Z1413⟩,⟨Z2205,Z6781,Z2205,Z2205⟩,⟨Z2997,Z7429,Z2997,Z2997⟩⟩⟩,⟨⟨⟨Z161,Z3395,Z7682,Z161⟩,⟨Z1009,Z4869,Z1009,Z1009⟩,⟨(R (R Z1651 u16 16) u64 64),Z5754,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u109 Z2363 109),(R Z7001 u94 94),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z331,Z3639,Z331,Z331⟩,⟨(R u23 Z1168 23),Z5045,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z1886,Z6072,Z1886,Z1886⟩,⟨(R u113 Z2603 113),(R Z7239 u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z505,Z3878,Z505,Z505⟩,⟨Z1325,(R Z5206 u84 84),Z1325,Z1325⟩,⟨Z2054,Z6476,Z2054,Z2054⟩,⟨(R (R Z2836 u87 87) u120 120),(R (R Z7357 u16 16) u80 80),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨Z724,Z4644,Z724,Z724⟩,⟨Z1440,(R Z5417 u84 84),Z1440,Z1440⟩,⟨(R u107 Z2232 107),Z6813,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u45 Z3117 45),(R Z7458 u94 94),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3184 u64 64),Z7526,(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4743,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1530,Z5492,Z1530,Z1530⟩,⟨(R u107 Z2273 107),(R (R Z6917 u16 16) u80 80),(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨(R u1 Z213 1),Z3464,(R Z7780 u94 94),(R u1 Z213 1)⟩,⟨Z1106,(R Z4919 u78 78),Z1106,Z1106⟩,⟨Z1772,Z5810,Z1772,Z1772⟩,⟨(R u49 Z2496 49),(R (R Z7060 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z378 u16 16),Z3713,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u56 Z1216 56),(R (R (R (R Z5085 u60 60) u78 78) u84 84) u124 124),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1967,(R (R Z6240 u16 16) u80 80),Z1967,Z1967⟩,⟨(R u49 Z2688 49),(R (R Z7301 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4192 u84 84),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1362,Z5283,Z1362,Z1362⟩,⟨Z2082,(R Z6596 u94 94),Z2082,Z2082⟩,⟨(R u49 Z2902 49),(R (R Z7383 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u128 Z3242 128),Z7589,(R u65 Z66 65)⟩,⟨(R u23 Z941 23),Z4772,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R u23 Z1580 23),Z5631,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u109 Z2316 109),Z6934,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z262,Z3543,Z7812,Z262⟩,⟨Z1133,(R Z4951 u84 84),Z1133,Z1133⟩,⟨(R u107 Z1818 107),(R (R Z5851 u60 60) u124 124),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2519 113),Z7155,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z404 u80 80),Z3764,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R Z1279 u29 29),(R (R (R Z5135 u60 60) u78 78) u124 124),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨Z1992,Z6296,Z1992,Z1992⟩,⟨(R u56 Z2749 56),(R (R Z7322 u16 16) u80 80),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z605,(R Z4307 u84 84),Z605,Z605⟩,⟨Z1393,(R Z5350 u84 84),Z1393,Z1393⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6766 u16 16) u80 80),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2972 u60 60),Z7411,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3328,(R Z7654 u94 94),(R u65 Z126 65)⟩,⟨Z997,Z4826,Z997,Z997⟩,⟨Z1617,Z5687,Z1617,Z1617⟩,⟨(R u45 Z2333 45),Z6969,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R Z298 u78 78),Z3613,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u23 Z1156 23),Z5001,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z1866,Z5992,Z1866,Z1866⟩,⟨(R u113 Z2553 113),Z7192,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z471,Z3843,Z471,Z471⟩,⟨Z1313,(R Z5181 u78 78),Z1313,Z1313⟩,⟨Z2038,Z6384,Z2038,Z2038⟩,⟨(R Z2786 u120 120),(R (R Z7340 u16 16) u80 80),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4572,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1418,(R Z5395 u84 84),Z1418,Z1418⟩,⟨(R u43 Z2214 43),Z6788,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u43 Z3016 43),(R Z7435 u94 94),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩⟩,⟨⟨⟨Z174,Z3412,Z7695,Z174⟩,⟨Z1042,Z4881,Z1042,Z1042⟩,⟨(R u128 Z1669 128),(R (R Z5771 u60 60) u124 124),(R u128 Z1669 128),(R u128 Z1669 128)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7005 u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z344,Z3653,Z344,Z344⟩,⟨(R u23 Z1172 23),(R (R Z5055 u60 60) u124 124),(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨Z1890,Z6092,Z1890,Z1890⟩,⟨(R u113 Z2613 113),(R Z7257 u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z510 u78 78),Z3882,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1336,Z5214,Z1336,Z1336⟩,⟨Z2058,Z6516,Z2058,Z2058⟩,⟨(R u56 Z2841 56),(R (R (R Z7362 u16 16) u80 80) u94 94),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4683 u60 60) u124 124),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R Z1461 u84 84) u124 124),Z5441,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u107 Z2236 107),Z6829,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7474,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38723 ok38723)
