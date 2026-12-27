import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s28665 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342697) (lf 1153049056546455612) (lf 57349)) (node (lf 97318524510375) (lf 116562057658446) (lf 97318524510375) (lf 97318524510375)) (node (lf 8560262142083443769540) (lf 918836586618650682) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8389501005) (lf 1098953083654209544) (lf 8389501005) (lf 8389501005))) (node (node (lf 1171595) (lf 13423370312) (lf 1171595) (lf 1171595)) (node (lf 134152768077988) (lf 8265060162915189489688) (lf 134152768077988) (lf 134152768077988)) (node (lf 123159329751244) (lf 116009886015530) (lf 123159329751244) (lf 123159329751244)) (node (lf 13724918087124272316500) (lf 8560036937906308562980) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1677893641) (lf 954873085252239432) (lf 1677893641) (lf 1677893641)) (node (lf 138001528610987) (lf 900806794409476126) (lf 138001528610987) (lf 138001528610987)) (node (lf 14564270233) (lf 950357389318963242) (lf 14564270233) (lf 14564270233)) (node (lf 70927023808609) (lf 8707664934791293583398) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 127005338427527) (lf 13825065000) (lf 127005338427527) (lf 127005338427527)) (node (lf 106115691389105) (lf 8264961095818015064110) (lf 106115691389105) (lf 106115691389105)) (node (lf 7852597349) (lf 1044957723055947856) (lf 7852597349) (lf 7852597349)) (node (lf 3424567) (lf 7674674293757002055728) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597587) (lf 3277173) (lf 8707908152260916215888) (lf 1597587)) (node (lf 105015105872015) (lf 16912449648) (lf 105015105872015) (lf 105015105872015)) (node (lf 44535388921925) (lf 900825487046672448) (lf 44535388921925) (lf 44535388921925)) (node (lf 110620845065368920025317422) (lf 9445795890026731372552) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 113811198697611) (lf 1335416) (lf 113811198697611) (lf 113811198697611)) (node (lf 93696104730989123407757334) (lf 1134990677303492632) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 102762974726248130400632852) (lf 1004392886386851854) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 66528306077753) (lf 7010555471708161441828) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1269787) (lf 1135023667417153620) (lf 1269787) (lf 1269787)) (node (lf 35738356244527) (lf 1134993975838441502) (lf 35738356244527) (lf 35738356244527)) (node (lf 1728667) (lf 1153037514493132842) (lf 1728667) (lf 1728667)) (node (lf 17249042656) (lf 8781695105466144456742) (lf 17249042656) (lf 17249042656))) (node (node (lf 57727112241161) (lf 11677925422) (lf 57727112241161) (lf 57727112241161)) (node (lf 46734412161093) (lf 900815591442022446) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547845) (lf 8707529810309797806088) (lf 16443547845) (lf 16443547845)) (node (lf 3195205) (lf 8781695110963702595632) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11074183301) (lf 3473789) (lf 11074183301) (lf 11074183301)) (node (lf 7583703081) (lf 864774695634141208) (lf 7583703081) (lf 7583703081)) (node (lf 44535523106831) (lf 954873080621727816) (lf 44535523106831) (lf 44535523106831)) (node (lf 70926084202577) (lf 8707628892800135020558) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 1220629) (lf 107215269134376) (lf 1220629) (lf 1220629)) (node (lf 1515577) (lf 6715398556030482104350) (lf 1515577) (lf 1515577)) (node (lf 103367511432038938879508502) (lf 950357388916310052) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16846315707) (lf 936838887815741476) (lf 16846315707) (lf 16846315707))) (node (node (lf 105014032031887) (lf 100065759117336) (lf 105014032031887) (lf 105014032031887)) (node (lf 69823216672799) (lf 102263037575208) (lf 69823216672799) (lf 69823216672799)) (node (lf 1827023) (lf 1071979318806954034) (lf 1827023) (lf 1827023)) (node (lf 3178761) (lf 828755793951522858) (lf 3178761) (lf 3178761))) (node (node (lf 837765199679471754) (lf 112162668904506) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6912811079) (lf 1135002771931463726) (lf 6912811079) (lf 6912811079)) (node (lf 66528037642341) (lf 747672308961034248) (lf 66528037642341) (lf 66528037642341)) (node (lf 3440975) (lf 936849882932019256) (lf 3440975) (lf 3440975)))) (node (node (node (lf 11208417415) (lf 1335336) (lf 11208417415) (lf 11208417415)) (node (lf 16308953267) (lf 7822239225953552613400) (lf 16308953267) (lf 16308953267)) (node (lf 1712209) (lf 1008922872817385556) (lf 1712209) (lf 1712209)) (node (lf 111225898279994892218925104) (lf 6494019607249497178132) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 1237015) (lf 107214598553654) (lf 1237015) (lf 1237015)) (node (lf 12416639129) (lf 7379535385880762466334) (lf 12416639129) (lf 12416639129)) (node (lf 1777753) (lf 1153044111160246308) (lf 1777753) (lf 1777753)) (node (lf 140754468946164) (lf 8781695104366632828964) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 1351843) (lf 105563719991326) (lf 1351843) (lf 1351843)) (node (lf 864796144299262110) (lf 116555749425192) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1925349) (lf 122609505796156) (lf 1925349) (lf 1925349)) (node (lf 3178789) (lf 8707718980185845383210) (lf 3178789) (lf 3178789))) (node (node (lf 1351139265865973796) (lf 12885934144) (lf 1351139265865973796) (lf 1351139265865973796)) (node (lf 57730333745221) (lf 100064014762038) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315742795) (lf 6789194527430081380360) (lf 7315742795) (lf 7315742795)) (node (lf 3391835) (lf 9003074058645175894072) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1106053) (lf 3244399) (lf 1153052355081388092) (lf 1106053)) (node (lf 105015240155303) (lf 138552290541646) (lf 105015240155303) (lf 105015240155303)) (node (lf 8560262142083443769480) (lf 954865383100809274) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1135037413930598604) (lf 8560145008904202862600) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10403045515) (lf 13825761358) (lf 10403045515) (lf 10403045515)) (node (lf 1499191) (lf 918817895323631640) (lf 1499191) (lf 1499191)) (node (lf 696403) (lf 1004399483054063624) (lf 696403) (lf 696403)) (node (lf 16980549861) (lf 6567806592340562624548) (lf 16980549861) (lf 16980549861))) (node (node (lf 84628054252196339615170568) (lf 1135017070347386952) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1126004372998078634) (lf 918821192918990878) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 761883) (lf 122606955495466) (lf 761883) (lf 761883)) (node (lf 70927023611969) (lf 8707691956389057855526) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 1035923583015338118) (lf 983080) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 106115624272048) (lf 8264979110216524578862) (lf 106115624272048) (lf 106115624272048)) (node (lf 7315693637) (lf 1099008065611399276) (lf 7315693637) (lf 7315693637)) (node (lf 3309881) (lf 882802288551755824) (lf 3309881) (lf 3309881)))) (node (node (node (lf 2483101701) (lf 3408249) (lf 9445795929609149972560) (lf 2483101701)) (node (lf 8781505959783715651750) (lf 16912466044) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12249124497688531386436) (lf 1008911877701107776) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 131407344877742) (lf 6493992582353198022670) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 113811198828687) (lf 16912449603) (lf 113811198828687) (lf 113811198828687)) (node (lf 105015777091735) (lf 783713199668396062) (lf 105015777091735) (lf 105015777091735)) (node (lf 972894631594852500) (lf 950360685974847502) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 113643749955258445950812216) (lf 8781442902787499622436) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1269899) (lf 123158389522528) (lf 1269899) (lf 1269899)) (node (lf 69823350956087) (lf 900815587817930792) (lf 69823350956087) (lf 69823350956087)) (node (lf 1126021966727823514) (lf 122607358148656) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 3162371) (lf 7010555475006696325162) (lf 3162371) (lf 3162371))) (node (node (lf 31338833158153) (lf 105565330604086) (lf 31338833158153) (lf 31338833158153)) (node (lf 97926681115943859833552900) (lf 918829989951537198) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047274535) (lf 6789140484234552836104) (lf 7047274535) (lf 7047274535)) (node (lf 3342661) (lf 9445795912016963928112) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1006706695) (lf 3383707) (lf 1006706695) (lf 1006706695)) (node (lf 12886352046) (lf 954846689523728408) (lf 12886352046) (lf 12886352046)) (node (lf 100949364644900102929465414) (lf 1135017065582624840) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129722695761) (lf 8560117990604973473806) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1243039678052057092) (lf 13087146024) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 31339772715033) (lf 8264925058224903012382) (lf 31339772715033) (lf 31339772715033)) (node (lf 2023641) (lf 122606552842276) (lf 2023641) (lf 2023641)) (node (lf 70926889558125) (lf 1098968476816998436) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 999903581552459918) (lf 112160387203096) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 106115691405495) (lf 105561169854504) (lf 106115691405495) (lf 106115691405495)) (node (lf 106390194929471084095537232) (lf 950363987328352312) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3178773) (lf 9002839863767970807850) (lf 3178773) (lf 3178773))) (node (node (lf 8633913991695749628042) (lf 12483166266) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 15503794375) (lf 8264979114614571089974) (lf 15503794375) (lf 15503794375)) (node (lf 66527500509225) (lf 8707610875103090622472) (lf 66527500509225) (lf 66527500509225)) (node (lf 3391829) (lf 1098979471933276216) (lf 3391829) (lf 3391829)))) (node (node (node (lf 40134926082057) (lf 13087653934) (lf 40134926082057) (lf 40134926082057)) (node (lf 8929061901273685835922) (lf 7084387477402337886232) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53331750412361) (lf 116556689244244) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577896691) (lf 828743699323617300) (lf 16577896691) (lf 16577896691))) (node (node (lf 10268893331) (lf 918841538850160698) (lf 10268893331) (lf 10268893331)) (node (lf 1531963) (lf 8264979101420431556638) (lf 1531963) (lf 1531963)) (node (lf 5973385241) (lf 1004403883113906214) (lf 5973385241) (lf 5973385241)) (node (lf 70927023726655) (lf 9445795905419894161444) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 1351717) (lf 116558836432926) (lf 1351717) (lf 1351717)) (node (lf 35738356260921) (lf 123153356161064) (lf 35738356260921) (lf 35738356260921)) (node (lf 1925351) (lf 129757338239036) (lf 1925351) (lf 1925351)) (node (lf 3326245) (lf 9445669807928862441514) (lf 3326245) (lf 3326245))) (node (node (lf 61026184060971) (lf 123158724870216) (lf 61026184060971) (lf 61026184060971)) (node (lf 99135164195684672269221896) (lf 7822284280641524072506) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16846266603) (lf 8707655911099364409352) (lf 16846266603) (lf 16846266603)) (node (lf 3408225) (lf 1062953972912341052) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1597573) (lf 3408241) (lf 8560226103384309628990) (lf 1597573)) (node (lf 131404458762415) (lf 14228062292) (lf 131404458762415) (lf 131404458762415)) (node (lf 7181279307) (lf 1008908579166224442) (lf 7181279307) (lf 7181279307)) (node (lf 1135037413930598604) (lf 8707800026287440527368) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1679499) (lf 14228676692) (lf 1679499) (lf 1679499)) (node (lf 31339772698647) (lf 954846691403137048) (lf 31339772698647) (lf 31339772698647)) (node (lf 1990867) (lf 1004407179635572744) (lf 1990867) (lf 1990867)) (node (lf 8121147447) (lf 7674611236765148987428) (lf 8121147447) (lf 8121147447))) (node (node (lf 101715094446217) (lf 112163273179212) (lf 101715094446217) (lf 101715094446217)) (node (lf 9224227823600260169882) (lf 927828392173748254) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1007691) (lf 950373881993625642) (lf 1007691) (lf 1007691)) (node (lf 70926889525345) (lf 1071947978161750054) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 31338833174565) (lf 102266258800686) (lf 31338833174565) (lf 31338833174565)) (node (lf 140750441873584) (lf 864786793483468846) (lf 140750441873584) (lf 140750441873584)) (node (lf 6778560549) (lf 1153052361456877678) (lf 6778560549) (lf 6778560549)) (node (lf 3244351) (lf 1071953475719888944) (lf 3244351) (lf 3244351)))) (node (node (node (lf 4630814725) (lf 3506553) (lf 9445795942803289505896) (lf 4630814725)) (node (lf 8781505959233624260750) (lf 7822131139562495524888) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14027432139) (lf 105561572900928) (lf 14027432139) (lf 14027432139)) (node (lf 1076488969238724782) (lf 8560027918612425900046) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 927837191354310794) (lf 1597566) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 105015642841255) (lf 918821190502776862) (lf 105015642841255) (lf 105015642841255)) (node (lf 778329) (lf 1071979316391034894) (lf 778329) (lf 778329)) (node (lf 2056315) (lf 828752495416639524) (lf 2056315) (lf 2056315))) (node (node (lf 12550660251) (lf 138551552344176) (lf 12550660251) (lf 12550660251)) (node (lf 34638576148527) (lf 864791188308672552) (lf 34638576148527) (lf 34638576148527)) (node (lf 6241820749) (lf 1044957720908464176) (lf 6241820749) (lf 6241820749)) (node (lf 3285391) (lf 8781442906086034505770) (lf 3285391) (lf 3285391))) (node (node (lf 57728186064937) (lf 116560447045686) (lf 57728186064937) (lf 57728186064937)) (node (lf 125908377247941) (lf 954858786031042606) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638257863) (lf 8560027915313891016712) (lf 15638257863) (lf 15638257863)) (node (lf 3424585) (lf 8707691962986127622194) (lf 3424585) (lf 3424585)))) (node (node (node (lf 4765048839) (lf 3506559) (lf 4765048839) (lf 4765048839)) (node (lf 1573041) (lf 1134990677302902808) (lf 1573041) (lf 1573041)) (node (lf 100949364644899552838074382) (lf 1008918474770874444) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 70926084153425) (lf 1152999578522845198) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 10268876933) (lf 1008913530592428078) (lf 10268876933) (lf 10268876933)) (node (lf 66524816023593) (lf 6863008537417445982238) (lf 66524816023593) (lf 66524816023593)) (node (lf 1728663) (lf 1004417077119418404) (lf 1728663) (lf 1728663)) (node (lf 114852675792889672658419804) (lf 8707718976887310499876) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 6509813785) (lf 10201464856) (lf 6509813785) (lf 6509813785)) (node (lf 106115691372703) (lf 109959216431144) (lf 106115691372703) (lf 106115691372703)) (node (lf 140752589668568) (lf 1062965522885083192) (lf 140752589668568) (lf 140752589668568)) (node (lf 3408153) (lf 936842186350624810) (lf 3408153) (lf 3408153))) (node (node (lf 4093992997) (lf 109964048269376) (lf 4093992997) (lf 4093992997)) (node (lf 8486430125394151096454) (lf 900819989488533558) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108541542600) (lf 6789167505832317108232) (lf 128108541542600) (lf 128108541542600)) (node (lf 3539285) (lf 8560172056890246201400) (lf 3539285) (lf 3539285)))) (node (node (node (lf 110511187370119) (lf 12483584058) (lf 110511187370119) (lf 110511187370119)) (node (lf 12013838485) (lf 8264979098121896673304) (lf 12013838485) (lf 12013838485)) (node (lf 62127843418185) (lf 123153758945376) (lf 62127843418185) (lf 62127843418185)) (node (lf 9224480056519836713138) (lf 8707908119275567382548) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10671546515) (lf 900827140743299136) (lf 10671546515) (lf 10671546515)) (node (lf 33539064487963) (lf 7379562407478526738462) (lf 33539064487963) (lf 33539064487963)) (node (lf 8120901705) (lf 950373881725190182) (lf 8120901705) (lf 8120901705)) (node (lf 115457138711701987074490430) (lf 7010528451209908797478) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1368103) (lf 138549069316126) (lf 1368103) (lf 1368103)) (node (lf 4362592305) (lf 138546787516456) (lf 4362592305) (lf 4362592305)) (node (lf 1990891) (lf 140751649374268) (lf 1990891) (lf 1990891)) (node (lf 3309863) (lf 8781713122063677227050) (lf 3309863) (lf 3309863))) (node (node (lf 25841409253391) (lf 13422805064) (lf 25841409253391) (lf 25841409253391)) (node (lf 128106595147913) (lf 9298023806540972556346) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943819) (lf 828737102253850632) (lf 16040943819) (lf 16040943819)) (node (lf 3162467) (lf 1153029265336860732) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1597575) (lf 3506545) (lf 8707908145663846449220) (lf 1597575)) (node (lf 131403384971431) (lf 15033368672) (lf 131403384971431) (lf 131403384971431)) (node (lf 13758980235) (lf 102263038017594) (lf 13758980235) (lf 13758980235)) (node (lf 69826572574799) (lf 8707908112678497615880) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 43433863667727) (lf 15033983072) (lf 43433863667727) (lf 43433863667727)) (node (lf 65425170161703) (lf 1008889887468552216) (lf 65425170161703) (lf 65425170161703)) (node (lf 51132995510293) (lf 1044957718224109576) (lf 51132995510293) (lf 51132995510293)) (node (lf 135805928259766) (lf 9002776810074652622884) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 972861642219094152) (lf 1008919579315667022) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 8389140541) (lf 1008893185466564638) (lf 8389140541) (lf 8389140541)) (node (lf 2056415) (lf 1062972119015325738) (lf 2056415) (lf 2056415)) (node (lf 70926621089857) (lf 9445588740936546369574) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 26940786663433) (lf 113261375242286) (lf 26940786663433) (lf 26940786663433)) (node (lf 1614019) (lf 7822320302841473335342) (lf 1614019) (lf 1614019)) (node (lf 15638241445) (lf 8559928836122088685576) (lf 15638241445) (lf 15638241445)) (node (lf 3473729) (lf 8560226095687728234544) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13221568645) (lf 3375485) (lf 9445831973799331790956) (lf 13221568645)) (node (lf 7583703087) (lf 711652312464211992) (lf 7583703087) (lf 7583703087)) (node (lf 15906513101) (lf 918844282663174216) (lf 15906513101) (lf 15906513101)) (node (lf 62129856946225) (lf 8707610878401625505806) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10403094675) (lf 1008913529116033048) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925158) (lf 86868935114782) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 680007) (lf 950352990869733412) (lf 680007) (lf 680007)) (node (lf 8523833403) (lf 8707691955289546227748) (lf 8523833403) (lf 8523833403))) (node (node (lf 1261716) (lf 138551552360572) (lf 1261716) (lf 1261716)) (node (lf 69823216705583) (lf 100063611633704) (lf 69823216705583) (lf 69823216705583)) (node (lf 778319) (lf 1153037514895786032) (lf 778319) (lf 778319)) (node (lf 3449251) (lf 8560090984400371990570) (lf 3449251) (lf 3449251))) (node (node (lf 3959808043) (lf 138550679928886) (lf 3959808043) (lf 3959808043)) (node (lf 8412670170696942895236) (lf 1008901982096457774) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577781927) (lf 6272640657369000624136) (lf 16577781927) (lf 16577781927)) (node (lf 3391821) (lf 8560145031993947045938) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13355786375) (lf 10201096216) (lf 13355786375) (lf 13355786375)) (node (lf 11289920813158002606098) (lf 783709905562746904) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 8191291231262545068174) (lf 1135019264605880396) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 111225898279995991999184944) (lf 9445795893325266255886) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 14295441557) (lf 878307492667850806) (lf 14295441557) (lf 14295441557)) (node (lf 11511308769138242404392) (lf 819742001116659742) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 2023623) (lf 1062972118612672548) (lf 2023623) (lf 2023623)) (node (lf 114852675792886373586534460) (lf 8707800041680603316260) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 303139) (lf 10603528222) (lf 303139) (lf 303139)) (node (lf 105015911243935) (lf 1008918473160097832) (lf 105015911243935) (lf 105015911243935)) (node (lf 942183) (lf 1153044112502423608) (lf 942183) (lf 942183)) (node (lf 3359007) (lf 1098971775351881770) (lf 3359007) (lf 3359007))) (node (node (lf 7315267621) (lf 123158187999296) (lf 7315267621) (lf 7315267621)) (node (lf 40136939708425) (lf 954863185017077814) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638249672) (lf 7674611221371986198536) (lf 15638249672) (lf 15638249672)) (node (lf 3473751) (lf 8707908139066776682552) (lf 3473751) (lf 3473751)))) (node (node (node (lf 109960357789828) (lf 12886237248) (lf 109960357789828) (lf 109960357789828)) (node (lf 16443187365) (lf 7822320290746845429784) (lf 16443187365) (lf 16443187365)) (node (lf 123709085573325) (lf 138546787582064) (lf 123709085573325) (lf 123709085573325)) (node (lf 68727329415253) (lf 6789149506826970382372) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 12282159239) (lf 1135012670153392192) (lf 12282159239) (lf 12282159239)) (node (lf 94905178124557991190806554) (lf 864777997390446622) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14564368585) (lf 1071979318001647654) (lf 14564368585) (lf 14564368585)) (node (lf 70927023841393) (lf 792724797909237798) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 88859811120682653817520134) (lf 12482723880) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8657575997) (lf 138546921832488) (lf 8657575997) (lf 8657575997)) (node (lf 1597603) (lf 1062972120357503038) (lf 1597603) (lf 1597603)) (node (lf 3457327) (lf 801737494722134064) (lf 3457327) (lf 3457327))) (node (node (lf 61026049777679) (lf 13691125836) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107668971721) (lf 900822187572265018) (lf 128107668971721) (lf 128107668971721)) (node (lf 1941613) (lf 855758700152324104) (lf 1941613) (lf 1941613)) (node (lf 3211625) (lf 1153035862406725692) (lf 3211625) (lf 3211625)))))) (node (node (node (node (node (lf 90117) (lf 3195245) (lf 1071986461069115452) (lf 90117)) (node (lf 105015240155307) (lf 123159127523406) (lf 105015240155307) (lf 105015240155307)) (node (lf 7969930299079227113608) (lf 918836587021303866) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 110016824881924623630630988) (lf 1152996279987961864) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1269899) (lf 13691543628) (lf 1269899) (lf 1269899)) (node (lf 134152768077972) (lf 918817894384107544) (lf 134152768077972) (lf 134152768077972)) (node (lf 123159329751240) (lf 1004392885984198664) (lf 123159329751240) (lf 123159329751240)) (node (lf 13724936101522781798484) (lf 8707610890496253411364) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 3825410069) (lf 1008916280780783688) (lf 3825410069) (lf 3825410069)) (node (lf 102816351084699) (lf 900806794946347038) (lf 102816351084699) (lf 102816351084699)) (node (lf 778333) (lf 950360687853895722) (lf 778333) (lf 778333)) (node (lf 70927023808577) (lf 828753594928267302) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 127005875298439) (lf 14227767336) (lf 127005875298439) (lf 127005875298439)) (node (lf 141300197744825) (lf 819750797746552878) (lf 141300197744825) (lf 141300197744825)) (node (lf 7047258181) (lf 1062977069569114216) (lf 7047258181) (lf 7047258181)) (node (lf 3522871) (lf 8560118009296671146032) (lf 3522871) (lf 3522871)))) (node (node (node (lf 7158066364012550996100) (lf 3309941) (lf 8781695128555888640080) (lf 7158066364012550996100)) (node (lf 131404458746023) (lf 1032304) (lf 131404458746023) (lf 131404458746023)) (node (lf 59928551710789) (lf 927847083871420480) (lf 59928551710789) (lf 59928551710789)) (node (lf 110621361574202983892762670) (lf 9445831918823750402056) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 96217938911367) (lf 983107) (lf 96217938911367) (lf 96217938911367)) (node (lf 105015777091763) (lf 83571340345368) (lf 105015777091763) (lf 105015777091763)) (node (lf 102762974708232082422267924) (lf 1004393985898496014) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 70926621024313) (lf 7674638258362913259556) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 3959676955) (lf 116561319805012) (lf 3959676955) (lf 3959676955)) (node (lf 35738356244511) (lf 819750793317302312) (lf 35738356244511) (lf 35738356244511)) (node (lf 2056395) (lf 1153044111562899498) (lf 2056395) (lf 2056395)) (node (lf 17249042624) (lf 6567833617236861780010) (lf 17249042624) (lf 17249042624))) (node (node (lf 31339370061861) (lf 138550143057966) (lf 31339370061861) (lf 31339370061861)) (node (lf 46734412128261) (lf 7822338317239982850094) (lf 46734412128261) (lf 46734412128261)) (node (lf 16443547813) (lf 6125057697579801018376) (lf 16443547813) (lf 16443547813)) (node (lf 3227973) (lf 9445777897618454413360) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221666949) (lf 3506557) (lf 13221666949) (lf 13221666949)) (node (lf 7583834161) (lf 900803493189976088) (lf 7583834161) (lf 7583834161)) (node (lf 61028331806735) (lf 1008916275210747976) (lf 61028331806735) (lf 61028331806735)) (node (lf 70926084202545) (lf 792711603769704462) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 46730922074131) (lf 109962102112296) (lf 46730922074131) (lf 46730922074131)) (node (lf 35737953558569) (lf 6862972508620426952734) (lf 35737953558569) (lf 35737953558569)) (node (lf 1777875) (lf 950360687451242532) (lf 1777875) (lf 1777875)) (node (lf 16846250171) (lf 1044925280483246116) (lf 16846250171) (lf 16846250171))) (node (node (lf 105014031999119) (lf 102264782405656) (lf 105014031999119) (lf 105014031999119)) (node (lf 69823216607263) (lf 900825483422728232) (lf 69823216607263) (lf 69823216607263)) (node (lf 1826975) (lf 101160640282680) (lf 1826975) (lf 1826975)) (node (lf 3293449) (lf 7010591503803715354666) (lf 3293449) (lf 3293449))) (node (node (lf 1053944579064422562) (lf 113262180548666) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 4899528711) (lf 95665968316462) (lf 4899528711) (lf 4899528711)) (node (lf 66528037642313) (lf 7010510420318724866056) (lf 66528037642313) (lf 66528037642313)) (node (lf 3457359) (lf 1044936275599523896) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13356032135) (lf 1597480) (lf 13356032135) (lf 13356032135)) (node (lf 12550824083) (lf 819738702581776408) (lf 12550824083) (lf 12550824083)) (node (lf 44535523156041) (lf 1135023662652325972) (lf 44535523156041) (lf 44535523156041)) (node (lf 8255348851) (lf 6789167512429386874900) (lf 8255348851) (lf 8255348851))) (node (node (lf 2080579607) (lf 864793393975787578) (lf 2080579607) (lf 2080579607)) (node (lf 106115288719513) (lf 7527109338470707314718) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510288981) (lf 950352991003951142) (lf 6510288981) (lf 6510288981)) (node (lf 140754468946156) (lf 9445777891021384646692) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 1368227) (lf 109961766567966) (lf 1368227) (lf 1368227)) (node (lf 864796144030826654) (lf 116556286296104) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1990885) (lf 127557509644348) (lf 1990885) (lf 1990885)) (node (lf 3195173) (lf 8781505956480817807402) (lf 3195173) (lf 3195173))) (node (node (lf 1433647) (lf 112163608428616) (lf 1433647) (lf 1433647)) (node (lf 57729259970569) (lf 100064014827574) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315742763) (lf 792708305234821128) (lf 7315742763) (lf 7315742763)) (node (lf 3490139) (lf 9445795916415010439224) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 1153055653616320572) (lf 1138821)) (node (lf 97318524477583) (lf 13825458254) (lf 97318524477583) (lf 97318524477583)) (node (lf 8560262142083443753096) (lf 954865383637680186) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 138554371817700) (lf 7674728314962298044424) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 11476787339) (lf 13825065027) (lf 11476787339) (lf 11476787339)) (node (lf 34638441930803) (lf 7822347312344609701912) (lf 34638441930803) (lf 34638441930803)) (node (lf 680003) (lf 1004403881100640264) (lf 680003) (lf 680003)) (node (lf 16980549845) (lf 6789167521225479897124) (lf 16980549845) (lf 16980549845))) (node (node (lf 84122774184073) (lf 109964250038344) (lf 84122774184073) (lf 84122774184073)) (node (lf 1126004372998078618) (lf 918821193455861790) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 680011) (lf 950363986388828202) (lf 680011) (lf 680011)) (node (lf 70926889590897) (lf 936839987327369254) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 1035927981061849222) (lf 16912449576) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1153027620231119024) (lf 837765196658720814) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7315693605) (lf 1153051261139943532) (lf 7315693605) (lf 7315693605)) (node (lf 3391803) (lf 936845484885508144) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630585349) (lf 3424633) (lf 9445831958406169002064) (lf 4630585349)) (node (lf 8781442908838841073806) (lf 7379409281792660979736) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12249124504285802504266) (lf 9298167925027583557696) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 1076488969238724782) (lf 6789140487533087719438) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 783713206178758790) (lf 16913031292) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 135802505339063) (lf 819741997224230942) (lf 135802505339063) (lf 135802505339063)) (node (lf 1098997070630109332) (lf 1004403881503293454) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 113643491687329514818043960) (lf 9002803831672416895012) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1532059) (lf 1135030264486920288) (lf 1532059) (lf 1532059)) (node (lf 35738356146207) (lf 1008901980485435432) (lf 35738356146207) (lf 35738356146207)) (node (lf 6510321749) (lf 1004407182319927344) (lf 6510321749) (lf 6510321749)) (node (lf 3187075) (lf 7674638261661448142890) (lf 3187075) (lf 3187075))) (node (node (lf 57728185999397) (lf 109963377180726) (lf 57728185999397) (lf 57728185999397)) (node (lf 117111747322053) (lf 7822347324439237607470) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449927719) (lf 738665109706276872) (lf 7449927719) (lf 7449927719)) (node (lf 3293511) (lf 9445804919216218685488) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2617319431) (lf 3408255) (lf 2617319431) (lf 2617319431)) (node (lf 1450158) (lf 1008889885857480728) (lf 1450158) (lf 1450158)) (node (lf 100948774286038799349235726) (lf 109959619477576) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129722695729) (lf 8707691943194918322190) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1243039678253408260) (lf 878307492130979886) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 66524279136297) (lf 783713204097630238) (lf 66524279136297) (lf 66524279136297)) (node (lf 1777815) (lf 950363985986175012) (lf 1777815) (lf 1777815)) (node (lf 70926889558077) (lf 1153011673150750756) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 999903581552427150) (lf 113259898847256) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 106115691405487) (lf 918844280247222312) (lf 106115691405487) (lf 106115691405487)) (node (lf 141302345441489) (lf 1004407182856798264) (lf 141302345441489) (lf 141302345441489)) (node (lf 3277077) (lf 9445561721537805353002) (lf 3277077) (lf 3277077))) (node (node (lf 3288686629) (lf 12483231802) (lf 3288686629) (lf 3288686629)) (node (lf 13490512007) (lf 837769594705231926) (lf 13490512007) (lf 13490512007)) (node (lf 108807751488355205487820840) (lf 8781397851398063046664) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3424597) (lf 1153022668267028536) (lf 3424597) (lf 3424597)))) (node (node (node (lf 9740061028098481635332) (lf 12215148598) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 12416606373) (lf 7379535382582227583000) (lf 12416606373) (lf 12416606373)) (node (lf 62127843434569) (lf 1135023662786642004) (lf 62127843434569) (lf 62127843434569)) (node (lf 16846332147) (lf 8707691946493453205524) (lf 16846332147) (lf 16846332147))) (node (node (lf 10671562903) (lf 1008913531397734458) (lf 10671562903) (lf 10671562903)) (node (lf 34638710399027) (lf 837756399626174494) (lf 34638710399027) (lf 34638710399027)) (node (lf 6510288969) (lf 116009617293350) (lf 6510288969) (lf 6510288969)) (node (lf 115457138711704186634747998) (lf 6494019617145101828134) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 2751766533) (lf 123155906297886) (lf 2751766533) (lf 2751766533)) (node (lf 4362592317) (lf 1135030259721961512) (lf 4362592317) (lf 4362592317)) (node (lf 1990887) (lf 130856849883196) (lf 1990887) (lf 1990887)) (node (lf 3162407) (lf 8707908131370195288106) (lf 3162407) (lf 3162407))) (node (node (lf 26941189316623) (lf 13422690376) (lf 26941189316623) (lf 26941189316623)) (node (lf 99135754527527676485877768) (lf 8265006138411358617658) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906726091) (lf 801715504489578504) (lf 15906726091) (lf 15906726091)) (node (lf 3473761) (lf 1071961172301299772) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1138823) (lf 3441009) (lf 8707908142365311565886) (lf 1138823)) (node (lf 131403519221903) (lf 138552693194836) (lf 131403519221903) (lf 131403519221903)) (node (lf 5167996939) (lf 9298167921729048674362) (lf 5167996939) (lf 5167996939)) (node (lf 138554371768524) (lf 8781587002582412951560) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 1679493) (lf 15033172003) (lf 1679493) (lf 1679493)) (node (lf 65424767508519) (lf 954846691940007960) (lf 65424767508519) (lf 65424767508519)) (node (lf 1728659) (lf 936823494854443016) (lf 1728659) (lf 1728659)) (node (lf 8523800631) (lf 8560054952304818077732) (lf 8523800631) (lf 8523800631))) (node (node (lf 119309428007061) (lf 112163273244748) (lf 119309428007061) (lf 119309428007061)) (node (lf 4362575931) (lf 927828393113272350) (lf 4362575931) (lf 4362575931)) (node (lf 614427) (lf 1004417077522071594) (lf 614427) (lf 614427)) (node (lf 70926889525313) (lf 1153012772662378534) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 22542605918217) (lf 105564793733166) (lf 22542605918217) (lf 22542605918217)) (node (lf 565315) (lf 864786794020339758) (lf 565315) (lf 565315)) (node (lf 15906709733) (lf 6051171642093026263048) (lf 15906709733) (lf 15906709733)) (node (lf 3350935) (lf 1098975073886765104) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122437) (lf 3539321) (lf 9445804950002544263272) (lf 1122437)) (node (lf 1450033) (lf 8264852997332330070040) (lf 1450033) (lf 1450033)) (node (lf 130305886871749) (lf 1135012667536113728) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129856946281) (lf 8707601871202370748430) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 927837191354310790) (lf 878297595049787416) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 105015642841239) (lf 927828389891735582) (lf 105015642841239) (lf 105015642841239)) (node (lf 729159) (lf 950352989795991572) (lf 729159) (lf 729159)) (node (lf 8523849851) (lf 7010591500505180471332) (lf 8523849851) (lf 8523849851))) (node (node (lf 12550627475) (lf 13087260784) (lf 12550627475) (lf 12550627475)) (node (lf 34638576148511) (lf 900819985864507432) (lf 34638576148511) (lf 34638576148511)) (node (lf 8389369941) (lf 1062965522348212272) (lf 8389369941) (lf 8389369941)) (node (lf 3293443) (lf 9002803834970951778346) (lf 3293443) (lf 3293443))) (node (node (lf 57727649128457) (lf 123157516910646) (lf 57727649128457) (lf 57727649128457)) (node (lf 8412670172896167502018) (lf 954858786567913518) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638257831) (lf 8707601867903835865096) (lf 15638257831) (lf 15638257831)) (node (lf 3457353) (lf 1044932977064640562) (lf 3457353) (lf 3457353)))) (node (node (node (lf 9597689991) (lf 3539327) (lf 9597689991) (lf 9597689991)) (node (lf 1466419) (lf 83571339755544) (lf 1466419) (lf 1466419)) (node (lf 114912858300559) (lf 9298167931624653324364) (lf 114912858300559) (lf 114912858300559)) (node (lf 70926084153393) (lf 8707908115977032499214) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 1253525) (lf 95668451278894) (lf 1253525) (lf 1253525)) (node (lf 66524816023577) (lf 7084369466302363254814) (lf 66524816023577) (lf 66524816023577)) (node (lf 1827015) (lf 1044951123033391140) (lf 1827015) (lf 1827015)) (node (lf 114852675792889672658419772) (lf 8781505953182282924068) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 6510092319) (lf 10201530392) (lf 6510092319) (lf 6510092319)) (node (lf 106115691307167) (lf 1135017065582231592) (lf 106115691307167) (lf 106115691307167)) (node (lf 140752589668560) (lf 1071972722139840568) (lf 140752589668560) (lf 140752589668560)) (node (lf 3424537) (lf 1044928579018129450) (lf 3424537) (lf 3424537))) (node (node (lf 7315218469) (lf 112163071557696) (lf 7315218469) (lf 7315218469)) (node (lf 1646665) (lf 8265060179407863906358) (lf 1646665) (lf 1646665)) (node (lf 15638249700) (lf 765686707470549000) (lf 15638249700) (lf 15638249700)) (node (lf 3359063) (lf 8707746009480191049784) (lf 3359063) (lf 3359063)))) (node (node (node (lf 110511187370117) (lf 12482797626) (lf 110511187370117) (lf 110511187370117)) (node (lf 16443138213) (lf 837753101091291160) (lf 16443138213) (lf 16443138213)) (node (lf 62128917192781) (lf 1135030259722158176) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007157) (lf 9445795896623801139220) (lf 2007157) (lf 2007157))) (node (node (lf 12282159251) (lf 1008913531800387648) (lf 12282159251) (lf 12282159251)) (node (lf 34638576115755) (lf 7527136360068471586846) (lf 34638576115755) (lf 34638576115755)) (node (lf 5973286937) (lf 1044957720237375526) (lf 5973286937) (lf 5973286937)) (node (lf 115457101795695841518534718) (lf 8560054953404329705510) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 30239724216359) (lf 10604232734) (lf 30239724216359) (lf 30239724216359)) (node (lf 4362575929) (lf 8456634408) (lf 4362575929) (lf 4362575929)) (node (lf 1925315) (lf 140746079068220) (lf 1925315) (lf 1925315)) (node (lf 3326247) (lf 9003074050948594499626) (lf 3326247) (lf 3326247))) (node (node (lf 61026049810471) (lf 113263388508236) (lf 61026049810471) (lf 61026049810471)) (node (lf 128107132035269) (lf 864793391492759610) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040943787) (lf 7674674271766769500168) (lf 16040943787) (lf 16040943787)) (node (lf 3195235) (lf 1044949469739221052) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1204363) (lf 3391859) (lf 9003056050843736145988) (lf 1204363)) (node (lf 105015105904783) (lf 138553498501216) (lf 105015105904783) (lf 105015105904783)) (node (lf 15772278987) (lf 1135009369001230394) (lf 15772278987) (lf 15772278987)) (node (lf 69826572574767) (lf 8781695088973470040072) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 9961448981879698046982) (lf 1335408) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 93694038668630720082395158) (lf 9298167903037351002136) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 64327135043605) (lf 1071979315988381704) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528440295481) (lf 9445498667844487168036) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 972878684850667668) (lf 1008922877850550356) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1423205656265465914) (lf 1008893186003435550) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1826971) (lf 1071972721200316458) (lf 1826971) (lf 1826971)) (node (lf 70926620958785) (lf 8560226090190170095654) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 57727649128487) (lf 116559910174766) (lf 57727649128487) (lf 57727649128487)) (node (lf 1630403) (lf 900815590502498350) (lf 1630403) (lf 1630403)) (node (lf 16443613413) (lf 6272559592575707807752) (lf 16443613413) (lf 16443613413)) (node (lf 3522881) (lf 8707800048277673082928) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1220741) (lf 3391869) (lf 9445831974898843418734) (lf 1220741)) (node (lf 35737416622121) (lf 783709901133512728) (lf 35737416622121) (lf 35737416622121)) (node (lf 15906480325) (lf 918844283200045128) (lf 15906480325) (lf 15906480325)) (node (lf 70926084202601) (lf 6494019603950962294798) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 12013707411) (lf 107212585173016) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 86869471985694) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 974919) (lf 1004396186398179364) (lf 974919) (lf 974919)) (node (lf 16980599027) (lf 8781478931584518651940) (lf 16980599027) (lf 16980599027))) (node (node (lf 1302559) (lf 86871619387416) (lf 1302559) (lf 1302559)) (node (lf 69823216705567) (lf 100064014286888) (lf 69823216705567) (lf 69823216705567)) (node (lf 1040479) (lf 1153044111965552688) (lf 1040479) (lf 1040479)) (node (lf 3482023) (lf 8707664936990316838954) (lf 3482023) (lf 3482023))) (node (node (lf 90068884532267569981440010) (lf 12214845494) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8412670172895966150788) (lf 1008901982499110958) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15503777959) (lf 6494001586253917896712) (lf 15503777959) (lf 15503777959)) (node (lf 3457357) (lf 8707718984583891894322) (lf 3457357) (lf 3457357)))) (node (node (node (lf 10134610055) (lf 13087473688) (lf 10134610055) (lf 10134610055)) (node (lf 11289920815357025861650) (lf 783709906099617816) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8781650092566125297806) (lf 112158642733132) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 111225344864161882050265136) (lf 6272631656766815633428) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 1220741) (lf 954870335600754742) (lf 1220741) (lf 1220741)) (node (lf 11511308769138242404376) (lf 819742001653530654) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 1630359) (lf 1071972720797663268) (lf 1630359) (lf 1630359)) (node (lf 141304224768237) (lf 9002947946860493013028) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 319523) (lf 95668115193886) (lf 319523) (lf 319523)) (node (lf 105015642808479) (lf 112157702848552) (lf 105015642808479) (lf 105015642808479)) (node (lf 942187) (lf 104459175182396) (lf 942187) (lf 942187)) (node (lf 3440927) (lf 1153014971685634090) (lf 3440927) (lf 3440927))) (node (node (lf 7315365937) (lf 12885819456) (lf 7315365937) (lf 7315365937)) (node (lf 57729259986953) (lf 1008906379606097974) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638233288) (lf 8560054936911655288840) (lf 15638233288) (lf 15638233288)) (node (lf 3490135) (lf 9003056044246666379320) (lf 3490135) (lf 3490135)))) (node (node (node (lf 109961364447366) (lf 12885450816) (lf 109961364447366) (lf 109961364447366)) (node (lf 16443187349) (lf 900803495874592792) (lf 16443187349) (lf 16443187349)) (node (lf 123709085573321) (lf 8456700016) (lf 123709085573321) (lf 123709085573321)) (node (lf 68727597867093) (lf 747687702123823140) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 6715326495144419672198) (lf 1135014321366990912) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015911276715) (lf 864777998329970718) (lf 105015911276715) (lf 105015911276715)) (node (lf 14564368537) (lf 1153044111294464038) (lf 14564368537) (lf 14564368537)) (node (lf 70927023841377) (lf 8560081975002093977638) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 88859811120685952352403462) (lf 12885426216) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4362543153) (lf 6863008546213539004462) (lf 4362543153) (lf 4362543153)) (node (lf 8929278100447367282850) (lf 1071979319612260414) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178801) (lf 8707664940288851722288) (lf 3178801) (lf 3178801))) (node (node (lf 91277957943850287122169870) (lf 13691191372) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 119311039013001) (lf 900822188109135930) (lf 119311039013001) (lf 119311039013001)) (node (lf 68727060930637) (lf 936823494652952584) (lf 68727060930637) (lf 68727060930637)) (node (lf 3228009) (lf 1062977062656868412) (lf 3228009) (lf 3228009)))))) (node (node (node (node (node (lf 155655) (lf 3162479) (lf 1099008059235991612) (lf 155655)) (node (lf 97318524510351) (lf 13825343566) (lf 97318524510351) (lf 97318524510351)) (node (lf 8560226109437932765320) (lf 8265069188806141919290) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 139104127639757) (lf 7231979435594699227144) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1400971) (lf 13690830915) (lf 1400971) (lf 1400971)) (node (lf 134152365310100) (lf 918817894920978456) (lf 134152365310100) (lf 134152365310100)) (node (lf 123159329734856) (lf 1004393985495842824) (lf 123159329734856) (lf 123159329734856)) (node (lf 13724936103172250566740) (lf 8781397866791225835556) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 3825410057) (lf 109964249923656) (lf 3825410057) (lf 3825410057)) (node (lf 138001260109995) (lf 9298059819944828796958) (lf 138001260109995) (lf 138001260109995)) (node (lf 761931) (lf 1004403883382341674) (lf 761931) (lf 761931)) (node (lf 70927023743073) (lf 7010591501604692099110) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 819750800901554310) (lf 15033172008) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 141300197744817) (lf 819750798149206062) (lf 141300197744817) (lf 141300197744817)) (node (lf 7047258149) (lf 1071984269629177960) (lf 7047258149) (lf 7047258149)) (node (lf 3211577) (lf 8707691961886615994416) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1089541) (lf 3252619) (lf 9445777915210640457808) (lf 1089541)) (node (lf 131404458745999) (lf 16912449656) (lf 131404458745999) (lf 131404458745999)) (node (lf 59928820162629) (lf 927847084408291392) (lf 59928820162629) (lf 59928820162629)) (node (lf 131407411798191) (lf 6125057700878335901710) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 113810124955783) (lf 1597560) (lf 113810124955783) (lf 113810124955783)) (node (lf 101717107957927) (lf 83571340410904) (lf 101717107957927) (lf 101717107957927)) (node (lf 134704470204565) (lf 950352989393338382) (lf 134704470204565) (lf 134704470204565)) (node (lf 113643749955258445950943320) (lf 8560081973902582349860) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1302683) (lf 123156241973344) (lf 1302683) (lf 1302683)) (node (lf 69823350956091) (lf 837765192095219752) (lf 69823350956091) (lf 69823350956091)) (node (lf 1663131) (lf 1004403883784994864) (lf 1663131) (lf 1663131)) (node (lf 141304157438144) (lf 6789194546121779052586) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 26940786647049) (lf 11677974574) (lf 26940786647049) (lf 26940786647049)) (node (lf 97926681079912863791333380) (lf 918829989548884014) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369543845) (lf 6272631650169745866760) (lf 15369543845) (lf 15369543845)) (node (lf 3260741) (lf 8781713125362212110384) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13221798021) (lf 3539325) (lf 13221798021) (lf 13221798021)) (node (lf 62126769446953) (lf 918817891967893528) (lf 62126769446953) (lf 62126769446953)) (node (lf 61028197556239) (lf 1008916275747618888) (lf 61028197556239) (lf 61028197556239)) (node (lf 62129856716849) (lf 8560081961807954444302) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 46730922074117) (lf 109964249595944) (lf 46730922074117) (lf 46730922074117)) (node (lf 35737953558553) (lf 7084333437505344225310) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827033) (lf 1004403882979688484) (lf 1827033) (lf 1827033)) (node (lf 1135045111048913082) (lf 1062939679261163556) (lf 1135045111048913082) (lf 1135045111048913082))) (node (node (lf 999886538786652302) (lf 105563317338136) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 96111964126363120197550110) (lf 927847081589604392) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1843297) (lf 116010825252920) (lf 1843297) (lf 1843297)) (node (lf 3326217) (lf 8560118005998136262698) (lf 3326217) (lf 3326217))) (node (node (lf 1053937981793255562) (lf 116560715481146) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 98531217785703672605851654) (lf 7084387493895012302902) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642281) (lf 7674593206973476683784) (lf 66528037642281) (lf 66528037642281)) (node (lf 3490127) (lf 1062950674377441336) (lf 3490127) (lf 3490127)))) (node (node (node (lf 7305658333200028598407) (lf 11678277678) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16308986035) (lf 819738703118647320) (lf 16308986035) (lf 16308986035)) (node (lf 53331750412365) (lf 116556689178708) (lf 53331750412365) (lf 53331750412365)) (node (lf 7852679219) (lf 765693304540315668) (lf 7852679219) (lf 7852679219))) (node (node (lf 3691192343) (lf 878307492936286266) (lf 3691192343) (lf 3691192343)) (node (lf 12953526425) (lf 7600896314765679738910) (lf 12953526425) (lf 12953526425)) (node (lf 5973385289) (lf 1004396186532397094) (lf 5973385289) (lf 5973385289)) (node (lf 139105000128748) (lf 8781713118765142343716) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 1400995) (lf 112160789856286) (lf 1400995) (lf 1400995)) (node (lf 860289795624386718) (lf 116556688949288) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1876163) (lf 127558314950716) (lf 1876163) (lf 1876163)) (node (lf 3260709) (lf 9445588743135569625130) (lf 3260709) (lf 3260709))) (node (node (lf 26941189349415) (lf 113263120072776) (lf 26941189349415) (lf 26941189349415)) (node (lf 57729796874249) (lf 1135007170112225334) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449960491) (lf 7674638242969750470664) (lf 7449960491) (lf 7449960491)) (node (lf 3318163) (lf 936853181466918972) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204357) (lf 3342703) (lf 7674728344649111994430) (lf 1204357)) (node (lf 131403519221927) (lf 123159530176596) (lf 131403519221927) (lf 131403519221927)) (node (lf 1663051) (lf 954865384040333370) (lf 1663051) (lf 1663051)) (node (lf 130307833233612) (lf 8781532959386884407304) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 11476885643) (lf 13826023502) (lf 11476885643) (lf 11476885643)) (node (lf 31339772796967) (lf 9298086838244058185752) (lf 31339772796967) (lf 31339772796967)) (node (lf 1745107) (lf 116007604027400) (lf 1745107) (lf 1745107)) (node (lf 1135041812513980628) (lf 765702100633337892) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 101715094462613) (lf 954875282128011340) (lf 101715094462613) (lf 101715094462613)) (node (lf 1126004372998013082) (lf 918821193858514974) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1007699) (lf 1004407181917274154) (lf 1007699) (lf 1007699)) (node (lf 70926889590881) (lf 1044926379994873894) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 8486322024707295297670) (lf 1032232) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 140750441922744) (lf 7600923345159537033262) (lf 140750441922744) (lf 140750441922744)) (node (lf 7852564549) (lf 1153051261945249900) (lf 7852564549) (lf 7852564549)) (node (lf 3195197) (lf 1044931877553012784) (lf 3195197) (lf 3195197)))) (node (node (node (lf 2483200005) (lf 3449251) (lf 8781713156148537688168) (lf 2483200005)) (node (lf 8781505959783715651726) (lf 7526983234382605828120) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12249124504285601153092) (lf 1008911878103760960) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 131407344681134) (lf 738668408241160206) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 927828394254614662) (lf 1335422) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 101717107859607) (lf 837756396002148382) (lf 101717107859607) (lf 101717107859607)) (node (lf 9002984002601856041108) (lf 122605076447246) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 113643749955258445145505848) (lf 9445525689442251440164) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10671579283) (lf 123158389571680) (lf 10671579283) (lf 10671579283)) (node (lf 69823350956079) (lf 95665967710248) (lf 69823350956079) (lf 69823350956079)) (node (lf 6510321741) (lf 950373882396278832) (lf 6510321741) (lf 6510321741)) (node (lf 3219847) (lf 8560081977201117233194) (lf 3219847) (lf 3219847))) (node (node (lf 57727112224777) (lf 112162400469046) (lf 57727112224777) (lf 57727112224777)) (node (lf 125908377215173) (lf 927837188803641390) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040927463) (lf 7010501413119470108680) (lf 16040927463) (lf 16040927463)) (node (lf 3375433) (lf 828760191998033970) (lf 3375433) (lf 3375433)))) (node (node (node (lf 2617368583) (lf 3441023) (lf 2617368583) (lf 2617368583)) (node (lf 12886352046) (lf 83570400231448) (lf 12886352046) (lf 12886352046)) (node (lf 100949364644900102929465358) (lf 9298086866831360507980) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 70926084186161) (lf 936826793187835918) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 10268876947) (lf 954858789453594670) (lf 10268876947) (lf 10268876947)) (node (lf 66524279136281) (lf 783713204634501150) (lf 66524279136281) (lf 66524279136281)) (node (lf 1728711) (lf 1004407181514620964) (lf 1728711) (lf 1728711)) (node (lf 70926889492541) (lf 7674701308757696561188) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 8191210140077751713934) (lf 116558433779736) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115691405471) (lf 954873077803057192) (lf 106115691405471) (lf 106115691405471)) (node (lf 1153045214564909264) (lf 1044951124375568440) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3293461) (lf 855777391849996330) (lf 3293461) (lf 3293461))) (node (node (lf 4094042155) (lf 138550948364346) (lf 4094042155) (lf 4094042155)) (node (lf 15503843527) (lf 864791191529979958) (lf 15503843527) (lf 15503843527)) (node (lf 108807456308923179341512744) (lf 6494019600652427411464) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3473749) (lf 8560145035292481929272) (lf 3473749) (lf 3473749)))) (node (node (node (lf 9740205152082650513412) (lf 12214362166) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12416606357) (lf 7527109335172172431384) (lf 12416606357) (lf 12416606357)) (node (lf 62128917192783) (lf 123153356292192) (lf 62128917192783) (lf 62128917192783)) (node (lf 16443662515) (lf 1062930883168141332) (lf 16443662515) (lf 16443662515))) (node (node (lf 10268893319) (lf 107214866874426) (lf 10268893319) (lf 10268893319)) (node (lf 34638710399019) (lf 837756400163045406) (lf 34638710399019) (lf 34638710399019)) (node (lf 8120967257) (lf 122606687060006) (lf 8120967257) (lf 8120967257)) (node (lf 115457138711704186634616894) (lf 6567806593440074252326) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 10773348921001831055364) (lf 10604118046) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 35738356228145) (lf 123153758814248) (lf 35738356228145) (lf 35738356228145)) (node (lf 1892547) (lf 134154579509308) (lf 1892547) (lf 1892547)) (node (lf 3211559) (lf 9003056036550084984874) (lf 3211559) (lf 3211559))) (node (node (lf 61026184060967) (lf 13422755912) (lf 61026184060967) (lf 61026184060967)) (node (lf 99135754527527676485861384) (lf 864793390553235514) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906726059) (lf 7674647250169005228040) (lf 15906726059) (lf 15906726059)) (node (lf 3490145) (lf 1153025966801928252) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1204359) (lf 3457393) (lf 9003056047545201262654) (lf 1204359)) (node (lf 105015105904807) (lf 14228111444) (lf 105015105904807) (lf 105015105904807)) (node (lf 13893214411) (lf 1008908579568877626) (lf 13893214411) (lf 13893214411)) (node (lf 1957999) (lf 9002947931467330224136) (lf 1957999) (lf 1957999))) (node (node (lf 13691338884) (lf 15033720928) (lf 13691338884) (lf 13691338884)) (node (lf 34638307680295) (lf 954846692342661144) (lf 34638307680295) (lf 34638307680295)) (node (lf 1744981) (lf 950373879711924232) (lf 1744981) (lf 1744981)) (node (lf 16577880247) (lf 8707628904894762926116) (lf 16577880247) (lf 16577880247))) (node (node (lf 119309428007049) (lf 1135019269370642508) (lf 119309428007049) (lf 119309428007049)) (node (lf 68723839311931) (lf 954849990474891294) (lf 68723839311931) (lf 68723839311931)) (node (lf 1007643) (lf 1044951123436044330) (lf 1007643) (lf 1007643)) (node (lf 70926889394241) (lf 8560145025396877279270) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 57727112241189) (lf 109962840309806) (lf 57727112241189) (lf 57727112241189)) (node (lf 581699) (lf 864786794422992942) (lf 581699) (lf 581699)) (node (lf 16443580645) (lf 6124958618387998687240) (lf 16443580645) (lf 16443580645)) (node (lf 3375425) (lf 1153018270220517424) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10000343173) (lf 3187075) (lf 9003083094431732973676) (lf 10000343173)) (node (lf 3288719401) (lf 711652311524687896) (lf 3288719401) (lf 3288719401)) (node (lf 15906480331) (lf 105561572966464) (lf 15906480331) (lf 15906480331)) (node (lf 70926084202605) (lf 8781388847497343172622) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 3422724115) (lf 878304192119652376) (lf 3422724115) (lf 3422724115)) (node (lf 135802505322675) (lf 954849988058611742) (lf 135802505322675) (lf 135802505322675)) (node (lf 974937) (lf 950350791846445092) (lf 974937) (lf 974937)) (node (lf 8389615731) (lf 7674674287159932289060) (lf 8389615731) (lf 8389615731))) (node (node (lf 12550627467) (lf 138551552344184) (lf 12550627467) (lf 12550627467)) (node (lf 69823216705591) (lf 927841584031383592) (lf 69823216705591) (lf 69823216705591)) (node (lf 8389369933) (lf 1062972119417978928) (lf 8389369933) (lf 8389369933)) (node (lf 3318163) (lf 9445525692740786323498) (lf 3318163) (lf 3318163))) (node (node (lf 57728185999369) (lf 12214730806) (lf 57728185999369) (lf 57728185999369)) (node (lf 7822338331541218279556) (lf 954858786970566702) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040911047) (lf 8781388844198808289288) (lf 16040911047) (lf 16040911047)) (node (lf 3490121) (lf 1062947375842558002) (lf 3490121) (lf 3490121)))) (node (node (node (lf 10134560903) (lf 1335363) (lf 10134560903) (lf 10134560903)) (node (lf 11289668611578869858322) (lf 7379481339386699038744) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 131405666967695) (lf 1008918475173527628) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129454063665) (lf 9003056021156922195982) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14295441557) (lf 107214061568046) (lf 14295441557) (lf 14295441557)) (node (lf 66524279021593) (lf 7600878300367170224158) (lf 66524279021593) (lf 66524279021593)) (node (lf 2023647) (lf 1044957720103157796) (lf 2023647) (lf 2023647)) (node (lf 114852675792889672658288700) (lf 9445588739837034741796) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6510092313) (lf 138548666662936) (lf 6510092313) (lf 6510092313)) (node (lf 105015911309487) (lf 109959619084328) (lf 105015911309487) (lf 105015911309487)) (node (lf 1153045214564909264) (lf 1071979319209607224) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3490073) (lf 1062942977796046890) (lf 3490073) (lf 3490073))) (node (node (lf 7315365931) (lf 113262583201856) (lf 7315365931) (lf 7315365931)) (node (lf 44535120453701) (lf 918834387595395126) (lf 44535120453701) (lf 44535120453701)) (node (lf 128108541542600) (lf 7010528434717234380808) (lf 128108541542600) (lf 128108541542600)) (node (lf 3408215) (lf 8560226100085774745656) (lf 3408215) (lf 3408215)))) (node (node (node (lf 83572078723204) (lf 13087752250) (lf 83572078723204) (lf 83572078723204)) (node (lf 16443138197) (lf 837753101628162072) (lf 16443138197) (lf 16443138197)) (node (lf 62128917192777) (lf 123153759010912) (lf 62128917192777) (lf 62128917192777)) (node (lf 68727597867123) (lf 6272640672762163413028) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10671546503) (lf 105564055928896) (lf 10671546503) (lf 10671546503)) (node (lf 94905178124558541550665754) (lf 7600923336363444011038) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8120901657) (lf 1062965521677123622) (lf 8120901657) (lf 8120901657)) (node (lf 2105473) (lf 8707628905994274553894) (lf 2105473) (lf 2105473))) (node (node (lf 88859811120685952419553314) (lf 11677319208) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 70922862567481) (lf 138546787581992) (lf 70922862567481) (lf 70922862567481)) (node (lf 1925283) (lf 140752454680636) (lf 1925283) (lf 1925283)) (node (lf 3195179) (lf 9445795908718429044778) (lf 3195179) (lf 3195179))) (node (node (lf 61027123585067) (lf 116561923440716) (lf 61027123585067) (lf 61027123585067)) (node (lf 114912455598217) (lf 7600959380553625829434) (lf 114912455598217) (lf 114912455598217)) (node (lf 16846250155) (lf 8560117987306438590472) (lf 16846250155) (lf 16846250155)) (node (lf 3309923) (lf 1062963868517138492) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1335435) (lf 3178869) (lf 9445777908613570691140) (lf 1335435)) (node (lf 131404458746027) (lf 15033417824) (lf 131404458746027) (lf 131404458746027)) (node (lf 13893197963) (lf 1135009369135480890) (lf 13893197963) (lf 13893197963)) (node (lf 62129856700463) (lf 9445777875628221857800) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 96217938911371) (lf 917571) (lf 96217938911371) (lf 96217938911371)) (node (lf 93696104730989123407855654) (lf 1008889887871205400) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 102762974726248130400632900) (lf 1153044109281198088) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 70926621122665) (lf 6567833613938326896676) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 972878684850667656) (lf 116561319690324) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1564735) (lf 86869472575518) (lf 1564735) (lf 1564735)) (node (lf 1728715) (lf 1071979318270083114) (lf 1728715) (lf 1728715)) (node (lf 70926084087873) (lf 8707800042780114944038) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 31338833174537) (lf 123156980039726) (lf 31338833174537) (lf 31338833174537)) (node (lf 1663171) (lf 900815591039369262) (lf 1663171) (lf 1663171)) (node (lf 15906676933) (lf 666607515668217864) (lf 15906676933) (lf 15906676933)) (node (lf 3547567) (lf 8781587024572645507120) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1351813) (lf 3416479) (lf 1351813) (lf 1351813)) (node (lf 62126769446959) (lf 819738698689347608) (lf 62126769446959) (lf 62126769446959)) (node (lf 1062963875027697860) (lf 927851482454802504) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 62129856913489) (lf 765690006005432334) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12013723795) (lf 1135014318682636312) (lf 12013723795) (lf 12013723795)) (node (lf 9076626847213796245654) (lf 1134993975837786142) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 581655) (lf 950356289404665892) (lf 581655) (lf 581655)) (node (lf 16980599019) (lf 9445561718239270469668) (lf 16980599019) (lf 16980599019))) (node (node (lf 4228112399) (lf 10200875032) (lf 4228112399) (lf 4228112399)) (node (lf 34638307647519) (lf 954865381221548072) (lf 34638307647519) (lf 34638307647519)) (node (lf 778271) (lf 122607492366386) (lf 778271) (lf 778271)) (node (lf 3514795) (lf 8781451913285289263146) (lf 3514795) (lf 3514795))) (node (node (lf 102816082649227) (lf 105565599039546) (lf 102816082649227) (lf 102816082649227)) (node (lf 1630279) (lf 95665565597742) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 6567788562548890320904) (lf 1908841) (lf 1908841)) (node (lf 3490125) (lf 9445669812326908952626) (lf 3490125) (lf 3490125)))) (node (node (node (lf 11208351879) (lf 10603749406) (lf 11208351879) (lf 11208351879)) (node (lf 12550856883) (lf 7084369463003828371480) (lf 12550856883) (lf 12550856883)) (node (lf 8781650092566125265038) (lf 1135019264740130892) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 111225898279995991998988336) (lf 6493992585651732906004) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 14295408773) (lf 1008913531129298998) (lf 14295408773) (lf 14295408773)) (node (lf 11511308769138242289688) (lf 819742002056183838) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 2023575) (lf 1071979317867429924) (lf 2023575) (lf 2023575)) (node (lf 139105067245805) (lf 9445669804630327558180) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 352291) (lf 100066161770526) (lf 352291) (lf 352291)) (node (lf 864796144299327662) (lf 113257751363624) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 106994141370981130044981282) (lf 122608297689148) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490079) (lf 7674701312056231444522) (lf 3490079) (lf 3490079))) (node (node (lf 7315365925) (lf 12885884992) (lf 7315365925) (lf 7315365925)) (node (lf 57729796874309) (lf 1008906380142968886) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925227) (lf 8707628889501600137224) (lf 1925227) (lf 1925227)) (node (lf 3539287) (lf 9445777902016500924472) (lf 3539287) (lf 3539287)))) (node (node (node (lf 109961364447364) (lf 13087801408) (lf 109961364447364) (lf 109961364447364)) (node (lf 16443023509) (lf 900803496411463704) (lf 16443023509) (lf 16443023509)) (node (lf 123709085556937) (lf 138546921832560) (lf 123709085556937) (lf 123709085556937)) (node (lf 66528306045013) (lf 7010510435711887654948) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1253401) (lf 107215269642304) (lf 1253401) (lf 1253401)) (node (lf 138001528610995) (lf 7822320294045380313118) (lf 138001528610995) (lf 138001528610995)) (node (lf 15101272265) (lf 950356289807319082) (lf 15101272265) (lf 15101272265)) (node (lf 70927023841345) (lf 8707655927592038826022) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 100617059360903) (lf 13422362664) (lf 100617059360903) (lf 100617059360903)) (node (lf 8657575985) (lf 7379517380278345973806) (lf 8657575985) (lf 8657575985)) (node (lf 1876069) (lf 1153037515835310142) (lf 1876069) (lf 1876069)) (node (lf 3162419) (lf 828759092486406192) (lf 3162419) (lf 3162419))) (node (node (lf 91277957943850287122137102) (lf 138552156323916) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 128107132035209) (lf 900822188511789114) (lf 128107132035209) (lf 128107132035209)) (node (lf 8389533805) (lf 1044909887320457224) (lf 8389533805) (lf 8389533805)) (node (lf 3260777) (lf 1071984262045827132) (lf 3260777) (lf 3260777)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3211631) (lf 1153051255569743932) (lf 77978150488493595035746308)) (node (lf 131403519221931) (lf 13825409102) (lf 131403519221931) (lf 131403519221931)) (node (lf 8560262138234951729288) (lf 927843785336537146) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 139104127590605) (lf 7674701293364533772296) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1663115) (lf 13691805772) (lf 1663115) (lf 1663115)) (node (lf 134152767963284) (lf 9298077831044803428376) (lf 134152767963284) (lf 134152767963284)) (node (lf 1728595) (lf 950352988990685192) (lf 1728595) (lf 1728595)) (node (lf 16980549875) (lf 6494019616045590200356) (lf 16980549875) (lf 16980549875))) (node (node (lf 5973155865) (lf 109964249989192) (lf 5973155865) (lf 5973155865)) (node (lf 855786745484361882) (lf 900806795349000222) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1007709) (lf 116009885728810) (lf 1007709) (lf 1007709)) (node (lf 70927023743041) (lf 8560118003799113007142) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 1035927981531652258) (lf 917544) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 141300197695665) (lf 7084387489496965791790) (lf 141300197695665) (lf 141300197695665)) (node (lf 7852630117) (lf 1153049062921994344) (lf 7852630117) (lf 7852630117)) (node (lf 3277113) (lf 855780690384879664) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1409359877) (lf 3375481) (lf 8781713142954398154832) (lf 1409359877)) (node (lf 7010555477762724118670) (lf 1032312) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12249052440094493458500) (lf 1008911877164236864) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 131407344877774) (lf 6272631653468280750094) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 113811198697607) (lf 16912769148) (lf 113811198697607) (lf 113811198697607)) (node (lf 105015777091751) (lf 1134990677437808664) (lf 105015777091751) (lf 105015777091751)) (node (lf 1098997070630109380) (lf 1004396184921784334) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 113643749955258445950943288) (lf 8707655926492527198244) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1269907) (lf 123158389456992) (lf 1269907) (lf 1269907)) (node (lf 35738356211743) (lf 864786790262095912) (lf 35738356211743) (lf 35738356211743)) (node (lf 2056347) (lf 116010288382000) (lf 2056347) (lf 2056347)) (node (lf 17248813248) (lf 792726996932493354) (lf 17248813248) (lf 17248813248))) (node (node (lf 57727649128485) (lf 102266795671606) (lf 57727649128485) (lf 57727649128485)) (node (lf 97926681115941660810297348) (lf 9298077843139431333934) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449944167) (lf 6493992579054663139336) (lf 7449944167) (lf 7449944167)) (node (lf 3293509) (lf 9003074054247129382960) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1105927) (lf 3359103) (lf 1105927) (lf 1105927)) (node (lf 11216124835161333678120) (lf 927825091356852248) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 61028197523471) (lf 1135017065582559304) (lf 61028197523471) (lf 61028197523471)) (node (lf 70926084186217) (lf 8707655914397899292686) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10182981044251920580612) (lf 123158389325864) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 66524816023607) (lf 7600842271570151194654) (lf 66524816023607) (lf 66524816023607)) (node (lf 1777863) (lf 116009483075620) (lf 1777863) (lf 1777863)) (node (lf 2072701) (lf 1071946878650122276) (lf 2072701) (lf 2072701))) (node (node (lf 999903581552459926) (lf 109961363914776) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 96114251527134608588390430) (lf 105560632983592) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 8657838161) (lf 122607895019576) (lf 8657838161) (lf 8657838161)) (node (lf 3293455) (lf 8707691958588081111082) (lf 3293455) (lf 3293455))) (node (node (lf 1053944578863022218) (lf 123157785346106) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 13893181639) (lf 7822257256844736544822) (lf 13893181639) (lf 13893181639)) (node (lf 62129453998121) (lf 8560036922513145774088) (lf 62129453998121) (lf 62129453998121)) (node (lf 3375445) (lf 1071957873766400056) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1122313) (lf 11677491246) (lf 1122313) (lf 1122313)) (node (lf 133603213631667) (lf 819738703521300504) (lf 133603213631667) (lf 133603213631667)) (node (lf 62127843434573) (lf 1135023662652391508) (lf 62127843434573) (lf 62127843434573)) (node (lf 111830139851395719213236274) (lf 792714902304587796) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 3691241495) (lf 900827140340645946) (lf 3691241495) (lf 3691241495)) (node (lf 105565532897432) (lf 7822257243650597011486) (lf 105565532897432) (lf 105565532897432)) (node (lf 8120901717) (lf 1004399485067329574) (lf 8120901717) (lf 8120901717)) (node (lf 140754468897004) (lf 9003074047650059616292) (lf 140754468897004) (lf 140754468897004))) (node (node (lf 1466531) (lf 113260301500446) (lf 1466531) (lf 1466531)) (node (lf 1581121) (lf 123152819290152) (lf 1581121) (lf 1581121)) (node (lf 1876131) (lf 129756532932668) (lf 1876131) (lf 1876131)) (node (lf 3309861) (lf 8707800044979138199594) (lf 3309861) (lf 3309861))) (node (node (lf 26941189349391) (lf 116561655005256) (lf 26941189349391) (lf 26941189349391)) (node (lf 99135754527527676485877828) (lf 7379562422871689527354) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040960235) (lf 8560081958509419560968) (lf 16040960235) (lf 16040960235)) (node (lf 3375457) (lf 1044939574134423612) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1335429) (lf 3375473) (lf 8560172060188781084734) (lf 1335429)) (node (lf 105015240155279) (lf 14227996756) (lf 105015240155279) (lf 105015240155279)) (node (lf 5302231115) (lf 1008908578629353530) (lf 5302231115) (lf 5302231115)) (node (lf 138554371817676) (lf 8560226073697495678984) (lf 138554371817676) (lf 138554371817676))) (node (node (lf 13624500363) (lf 14228414548) (lf 13624500363) (lf 13624500363)) (node (lf 34638441930791) (lf 8265096191712208519192) (lf 34638441930791) (lf 34638441930791)) (node (lf 1728707) (lf 122604673794056) (lf 1728707) (lf 1728707)) (node (lf 8523817079) (lf 7010528450110397169700) (lf 8523817079) (lf 8523817079))) (node (node (lf 101715094462601) (lf 954875284275494988) (lf 101715094462601) (lf 101715094462601)) (node (lf 1126002723126591642) (lf 8265069173412979130398) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 679963) (lf 950367284923760682) (lf 679963) (lf 679963)) (node (lf 70926889590849) (lf 1062940778772791334) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 26940786663461) (lf 100067235512366) (lf 26940786663461) (lf 26940786663461)) (node (lf 140750441922736) (lf 8265006131814288850990) (lf 140750441922736) (lf 140750441922736)) (node (lf 7852564517) (lf 1153052355081388115) (lf 7852564517) (lf 7852564517)) (node (lf 3162431) (lf 1062946276330930224) (lf 3162431) (lf 3162431)))) (node (node (node (lf 4630683653) (lf 3473785) (lf 9003074085033454960744) (lf 4630683653)) (node (lf 8781505959783715618958) (lf 7600770210677578252312) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12249124504285802504260) (lf 105561170247744) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 131407076245678) (lf 7674584203072756809742) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 927837190347636870) (lf 1032259) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 135802102669479) (lf 900806791724859422) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098995421161226388) (lf 1062972117136277518) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 113643749955257345633878072) (lf 7010564478907416199204) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10671579275) (lf 13087211632) (lf 10671579275) (lf 10671579275)) (node (lf 69823350956063) (lf 837769590141796392) (lf 69823350956063) (lf 69823350956063)) (node (lf 8389402717) (lf 1004417077924724784) (lf 8389402717) (lf 8389402717)) (node (lf 3252619) (lf 8707655929791062081578) (lf 3252619) (lf 3252619))) (node (node (lf 31339370061833) (lf 113261912113206) (lf 31339370061833) (lf 31339370061833)) (node (lf 117111478853765) (lf 8265096203806836424750) (lf 117111478853765) (lf 117111478853765)) (node (lf 16577798375) (lf 7674584199774221926408) (lf 16577798375) (lf 16577798375)) (node (lf 3408201) (lf 8560118010396182773810) (lf 3408201) (lf 3408201)))) (node (node (node (lf 4764852231) (lf 3473791) (lf 4764852231) (lf 4764852231)) (node (lf 12886352046) (lf 83570937102360) (lf 12886352046) (lf 12886352046)) (node (lf 100949364644900102929432590) (lf 1008918474234003532) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129722499121) (lf 1062927584633257998) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1220755) (lf 954870335063883822) (lf 1220755) (lf 1220755)) (node (lf 35737953443865) (lf 783713205037154334) (lf 35737953443865) (lf 35737953443865)) (node (lf 2023635) (lf 950373881590972452) (lf 2023635) (lf 2023635)) (node (lf 68727329366077) (lf 8560145024297365651492) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 4362330137) (lf 123155503644696) (lf 4362330137) (lf 4362330137)) (node (lf 106115691372719) (lf 1008916274136809512) (lf 106115691372719) (lf 106115691372719)) (node (lf 123709958062288) (lf 1044957721445335096) (lf 123709958062288) (lf 123709958062288)) (node (lf 3375385) (lf 882798990016872490) (lf 3375385) (lf 3375385))) (node (node (lf 7315267627) (lf 12483280954) (lf 7315267627) (lf 7315267627)) (node (lf 13893165191) (lf 864791192469504054) (lf 13893165191) (lf 13893165191)) (node (lf 108807751456828358694338600) (lf 6567806576947399835656) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3490133) (lf 8707718987882426777656) (lf 3490133) (lf 3490133)))) (node (node (node (lf 79791760605869319544422404) (lf 13087719478) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 16443187379) (lf 7822257240352062128152) (lf 16443187379) (lf 16443187379)) (node (lf 53331750395977) (lf 1135030259722092640) (lf 53331750395977) (lf 53331750395977)) (node (lf 16846315699) (lf 1153002877057728532) (lf 16846315699) (lf 16846315699))) (node (node (lf 12282175639) (lf 107214866989114) (lf 12282175639) (lf 12282175639)) (node (lf 33539064487979) (lf 837756400565698590) (lf 33539064487979) (lf 33539064487979)) (node (lf 6510288921) (lf 1004407181648838694) (lf 6510288921) (lf 6510288921)) (node (lf 115457138711704186097745982) (lf 765703200144965670) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 125355399856260) (lf 10604183582) (lf 125355399856260) (lf 125355399856260)) (node (lf 4362592313) (lf 8053981224) (lf 4362592313) (lf 4362592313)) (node (lf 1892515) (lf 140746078969916) (lf 1892515) (lf 1892515)) (node (lf 3227943) (lf 9445777894319919530026) (lf 3227943) (lf 3227943))) (node (node (lf 34637770743847) (lf 138551887888456) (lf 34637770743847) (lf 34637770743847)) (node (lf 114912455614601) (lf 864793391090106426) (lf 114912455614601) (lf 114912455614601)) (node (lf 16846282987) (lf 8560090965708674318344) (lf 16846282987) (lf 16846282987)) (node (lf 3514795) (lf 1062957271447273532) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335431) (lf 3482023) (lf 9445795919713545322558) (lf 1335431)) (node (lf 96218744414351) (lf 15033303136) (lf 96218744414351) (lf 96218744414351)) (node (lf 15772262603) (lf 102262635364410) (lf 15772262603) (lf 15772262603)) (node (lf 69826572574827) (lf 9445669789237164769288) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1171471) (lf 15033172035) (lf 1171471) (lf 1171471)) (node (lf 34638307581975) (lf 1008889886931681304) (lf 34638307581975) (lf 34638307581975)) (node (lf 64327672045637) (lf 936823495659749384) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577781943) (lf 8781415881189735350308) (lf 16577781943) (lf 16577781943))) (node (node (lf 828746454143238280) (lf 112163273293900) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8389107771) (lf 954849990877544478) (lf 8389107771) (lf 8389107771)) (node (lf 104576584825608356753915930) (lf 1062965521945559082) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 70926621089889) (lf 8707718977986822127654) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 31339370061863) (lf 112161863598126) (lf 31339370061863) (lf 31339370061863)) (node (lf 614467) (lf 7527172397661583638574) (lf 614467) (lf 614467)) (node (lf 15638241477) (lf 7674485120582419595272) (lf 15638241477) (lf 15638241477)) (node (lf 3440961) (lf 8707718983484380266544) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11074084997) (lf 3219847) (lf 9445804952201567518828) (lf 11074084997)) (node (lf 4362477615) (lf 9297870665461944008728) (lf 4362477615) (lf 4362477615)) (node (lf 14027432133) (lf 1135012667670364224) (lf 14027432133) (lf 14027432133)) (node (lf 62129856946257) (lf 747675607495917582) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10134659219) (lf 954870333587488792) (lf 10134659219) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 1008893184392364062) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 729111) (lf 1004393987374891044) (lf 729111) (lf 729111)) (node (lf 8389615675) (lf 8560118002699601379364) (lf 8389615675) (lf 8389615675))) (node (node (lf 1269909) (lf 13087260792) (lf 1269909) (lf 1269909)) (node (lf 34638576082975) (lf 100063074762792) (lf 34638576082975) (lf 34638576082975)) (node (lf 794719) (lf 1071972721602969648) (lf 794719) (lf 794719)) (node (lf 3326211) (lf 6789203553321033809962) (lf 3326211) (lf 3326211))) (node (node (lf 1400875) (lf 12214796342) (lf 1400875) (lf 1400875)) (node (lf 8412634141899923931268) (lf 1008901981559586862) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911015) (lf 9445471630853560107016) (lf 16040911015) (lf 16040911015)) (node (lf 3375437) (lf 1153019369732145202) (lf 3375437) (lf 3375437)))) (node (node (node (lf 11208302727) (lf 10939990040) (lf 11208302727) (lf 11208302727)) (node (lf 11289920815357227327522) (lf 7822203197156533583896) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 8781650092566125297862) (lf 112158240014412) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 111225898279995991999184976) (lf 9003074035555431710734) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 10268876933) (lf 878304194132918326) (lf 10268876933) (lf 10268876933)) (node (lf 11511056563710617518104) (lf 8264961087021922041886) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1826967) (lf 1062965521542905892) (lf 1826967) (lf 1826967)) (node (lf 114852675792889672121417788) (lf 8560226089090658467876) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1297089473536049176) (lf 10201579544) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 105015911309471) (lf 927853678659469352) (lf 105015911309471) (lf 105015911309471)) (node (lf 843877) (lf 1153037515432656952) (lf 843877) (lf 843877)) (node (lf 3522841) (lf 1071950177185005610) (lf 3522841) (lf 3522841))) (node (node (lf 4094042149) (lf 116561118134336) (lf 4094042149) (lf 4094042149)) (node (lf 57729259987013) (lf 954863184077553718) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108541542600) (lf 7231889363602151653384) (lf 128108541542600) (lf 128108541542600)) (node (lf 3424599) (lf 8707800052675719594040) (lf 3424599) (lf 3424599)))) (node (node (node (lf 900803497552822404) (lf 12885426211) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12416491669) (lf 8265006119719660945432) (lf 12416491669) (lf 12416491669)) (node (lf 114912858317001) (lf 1135030259856408672) (lf 114912858317001) (lf 114912858317001)) (node (lf 66528306159701) (lf 6494001601647080685604) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 12282224791) (lf 107215269593152) (lf 12282224791) (lf 12282224791)) (node (lf 94905178124558541550600218) (lf 7822284265248361283614) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101272277) (lf 1071972720931880998) (lf 15101272277) (lf 15101272277)) (node (lf 70927023841401) (lf 6789194543922755797030) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 88859811084653856798556166) (lf 12214255656) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4362575921) (lf 8456699944) (lf 4362575921) (lf 4362575921)) (node (lf 1990851) (lf 1044957721847988286) (lf 1990851) (lf 1990851)) (node (lf 3391789) (lf 9445831937515448074282) (lf 3391789) (lf 3391789))) (node (node (lf 61026049810447) (lf 123158993305676) (lf 61026049810447) (lf 61026049810447)) (node (lf 128106595131529) (lf 8265042167208377647162) (lf 128106595131529) (lf 128106595131529)) (node (lf 15772246187) (lf 8707691939896383438856) (lf 15772246187) (lf 15772246187)) (node (lf 3178857) (lf 1071971067906097212) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1597579) (lf 3195253) (lf 9445795923012080205892) (lf 1597579)) (node (lf 131403384971407) (lf 983152) (lf 131403384971407) (lf 131403384971407)) (node (lf 1679437) (lf 900825486107148352) (lf 1679437) (lf 1679437)) (node (lf 69826438094895) (lf 9003074032256896827400) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 113810124955787) (lf 1597552) (lf 113810124955787) (lf 113810124955787)) (node (lf 93696104730989123407855638) (lf 83570937692184) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762089264516544363790356) (lf 950349690858405902) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 70926621122617) (lf 792723698397610020) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 972878684850651272) (lf 116561319755860) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 35738356244535) (lf 86869875228702) (lf 35738356244535) (lf 35738356244535)) (node (lf 2056403) (lf 1098994318964588586) (lf 2056403) (lf 2056403)) (node (lf 141304224555201) (lf 8707908129171172032550) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 57728185999399) (lf 11677859886) (lf 57728185999399) (lf 57728185999399)) (node (lf 1613893) (lf 9298059828740921819182) (lf 1613893) (lf 1613893)) (node (lf 15906676901) (lf 7674512142180183867400) (lf 15906676901) (lf 15906676901)) (node (lf 3178821) (lf 8707908134668730171440) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1613957) (lf 3441021) (lf 1613957) (lf 1613957)) (node (lf 4362477609) (lf 837753097467265048) (lf 4362477609) (lf 4362477609)) (node (lf 1695823) (lf 8265096218100487585864) (lf 1695823) (lf 1695823)) (node (lf 62129856913457) (lf 8560054940210190172174) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7748434236364146507923) (lf 107212585287704) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651826838) (lf 86869874638878) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 974871) (lf 1004399484933111844) (lf 974871) (lf 974871)) (node (lf 16980598971) (lf 855774093315112996) (lf 16980598971) (lf 16980598971))) (node (node (lf 86441664369572064459407374) (lf 95667712540696) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 69823216672815) (lf 102262634922024) (lf 69823216672815) (lf 69823216672815)) (node (lf 1843423) (lf 1062965522482430002) (lf 1843423) (lf 1843423)) (node (lf 3547567) (lf 9445534699940041080874) (lf 3547567) (lf 3547567))) (node (node (lf 129205167055019) (lf 109963645616186) (lf 129205167055019) (lf 129205167055019)) (node (lf 5302198343) (lf 95665968250926) (lf 5302198343) (lf 5302198343)) (node (lf 66528037642343) (lf 6789149491433807593480) (lf 66528037642343) (lf 66528037642343)) (node (lf 3359055) (lf 855785088431390776) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13355835527) (lf 13087522846) (lf 13355835527) (lf 13355835527)) (node (lf 12282388627) (lf 7379517368183718068248) (lf 12282388627) (lf 12282388627)) (node (lf 8781650092016033906830) (lf 1008922872280514644) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 111225898279995991730552880) (lf 738671706776043540) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 1745045) (lf 1135014320695902262) (lf 1745045) (lf 1745045)) (node (lf 12953526455) (lf 7084387480700872769566) (lf 12953526455) (lf 12953526455)) (node (lf 9076798002143725928598) (lf 1153037514090479652) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 141304224719085) (lf 8707908128071660404772) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 417827) (lf 102265185058846) (lf 417827) (lf 417827)) (node (lf 864796144299327646) (lf 113258154016808) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1892581) (lf 116012436029500) (lf 1892581) (lf 1892581)) (node (lf 3178785) (lf 8560145027595900534826) (lf 3178785) (lf 3178785))) (node (node (lf 1351139265060618276) (lf 138551351017536) (lf 1351139265060618276) (lf 1351139265060618276)) (node (lf 44535120437257) (lf 1008906380545622070) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449976939) (lf 9445498652451324379144) (lf 7449976939) (lf 7449976939)) (node (lf 3359067) (lf 8781713129760258621496) (lf 3359067) (lf 3359067)))) (node (node (node (lf 2885804043) (lf 13422362691) (lf 2885804043) (lf 2885804043)) (node (lf 101167016476820) (lf 900803496814116888) (lf 101167016476820) (lf 101167016476820)) (node (lf 114912791199944) (lf 138546921832568) (lf 114912791199944) (lf 114912791199944)) (node (lf 13724936103172250681444) (lf 7674593222366639472676) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 3825410071) (lf 918844288233209928) (lf 3825410071) (lf 3825410071)) (node (lf 105015911211163) (lf 8265042151815214858270) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101272217) (lf 1004399485335765034) (lf 15101272217) (lf 15101272217)) (node (lf 70927023808625) (lf 8560090982201348735014) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 127005875364007) (lf 13690830888) (lf 127005875364007) (lf 127005875364007)) (node (lf 96718788228421268288241712) (lf 7822239238048180518958) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7315726437) (lf 1044951125986181200) (lf 7315726437) (lf 7315726437)) (node (lf 3359031) (lf 7231952435987167510576) (lf 3359031) (lf 3359031))) (node (node (lf 91277957943849737030778894) (lf 13691240524) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 128107668906121) (lf 8265060181606887161914) (lf 128107668906121) (lf 128107668906121)) (node (lf 7584194637) (lf 1062924286098374664) (lf 7584194637) (lf 7584194637)) (node (lf 3309929) (lf 1099005860212703292) (lf 3309929) (lf 3309929)))))))
set_option maxRecDepth 524288 in
private def p28665 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x126c1d3476f82ce15a42b8818d002a09a23abc013003606342b58268894b018c0c54043808612923a6c8250ff504d62f3860a826704d409980228e7f15c4314473982660c2a12cc59f0c15091e12c824687770e6421d83ba8e6b0e4c2c6849b075110ce2198528804b058483f80251bca167c70881db1bf51cc641a877c8e5f1cfc3ab40c98d06032439a88228e57017c26f472987320eea342c06309bd1a062d685d28cff01740c44663906a1daa2c3c72f0edd0b6e2f485eb0a5109663b588350ef5060e2bd8023030615ec011869701f20afa063c8370ee9009606382db1c0e08240b0907f0b0e367c2d18e15018e41dc2cc840504b200946f98e0f0d4215f42af872d1bb219fc705802f072605840c38189008e01746cb807f0cc61cac70382b11bda02d433280070d021a1439446638512161c6cf85a31c2a031c83b8599080a09640128df31c1e1a842be867f05b6381c15886628e5b0584100872d02de157c2b0907c8cff05840ae815f1bb237b4100872d02de157c2b0818704ba19fa396c009001606242b481c48e570bb46fd467f8402070a16dc58720ee382c1498e15004a37cc0b0803d02de16642cf8e0f1c221a8433f82db1bf5198e6f686650cc61a043be8685906a207216dcd9f093616346f983690d9e1a1440f872d0f0a40fc16d467f8b3e38442af80c702c20a240c382011bb207546fd4663816a0952205c12b06150f860b0816e818f031c70a82938b4605d60b0907e818f37140b080c702ea42047074175804a37cc1478e071bf6056c2d4819f02ea1b1c36786cb1c22385c2cf83850c1617742f385ed1c2637640f982911b2e01fc3ac876d0e5a1dd418b81ba8523083c1264175804a37cc0cf85a90d4216042c38d9f02ea173c1e982590d0a2074395876b004a37cc35085810b0e367c0cf85a902ea173c1e982590d0a208439887a50b960a4c148828f0ce6102c2ad83e11c15156e1cc80450b4a0eda1f0c5871b3e0f4c12c80251be6067c2c08c9719260e4c1cf802f07c20f5c1d484c10fae1ce43e0884d0ab617fc708455b900a1fc42d4858102b6325c2cf860d0bba179c2f6855d1c26376455d86630c761d643768623081e112a205c5871b3e107c2058e0b072600bc1d4440b804a37cc1478e070b0e32541cc80450b4a0ee425584f7081610ec708440b8c8e385c1c2872684b3125424d8e0b04930e6402285a5077105d60128df30d4216041478e0704b237b42c38d9f02c21fe43968803103e1a1433f84950936156c7058399008a16941dd841f1bf610ec708860303aa18cc6ec8e13010a0bec101862e818f37142c38d9f004a37cc83b8e0b07261634017849b2106383c35085a9033e421434286c7018e1dac395879f0fee0ea42e5841f0bf6183c70840c79be6067c2d4815b02ea102c0f180051b3e37cc124836705b240fc3c480c70e6b1cd43a65085833e16a40ad881d103e1cac396876b0f0a05d416c81e306ce0922841c1612103166483fc03d02dd09660ad85871b3e00946f980b50cca0a3412c877d0e561e7c40e90771c160e4c2c6802f09361a041d386a107a61764707458782c201042c38e110b3e05ba2c3c041004a37cc0b0827104fa37ec6f68e150d9e057c332858702de157c2b085991c1e1a8433f881d0e561dac3be907f1b8a420412b82e905de376404281c6a1030a2414581870412381a83fc15f033e0a34205800504b141f60c48013038941e626582be8f4713e42554749904a1e8a012c16120ee382c83c800b004a01046cf826b04f237b470a8dfb02be02d4332849b01921d24395877d04b60ba417782eb1bb2381c83dc203038141e683b8e0b02c205bc13b826b04f215842be859f1b3e37b470a8dfb1c2202d424d815f0cca1b3c341881d0e561df412d82e905de0bac6ec8e070406070a83bc161008a16940b750758bee023c0e350738be60712309c4f70a9d183e30785610c251d660ae804d03e205da059c8490eb102c60588013016541c6839907108e2118c5025073a0e227ac23389e4947b0b4416382d31479297616582d514b941c64f989f908d6278a837c04b0b5205da706c94713a22c060a78962955f2dc45b7867b16c11ece26284c302521d5604785288e7b19b42ca868c8e7720ac41687968bb7176c5578b030b8a2c0225ec82f10621cec39e87b30eaa0fac25e81089baf205c3d94abb957607cc70983dd1c192aee6ec83dd1bad176e2ed8abb0b862ae22edc5c70b922c722ecc5db0abe1762836c19b031e36c2835c53f08f2105422c5069824a0512829c54120a5419e2fa81c4a0cb17bc31350638d861b042bd5061825e008a205c5a902f1101620584c7080912961cc84a50b420eea2f8c399086e169406f83ba8bdf17c42f78528a0bf049c0948022a0bb140408e505b907a1f2282cc83d0fd1107620e845e8f8b1cf43e250578a820f1c20a847708b1415629f847b20a70f1c22e454d8a7e11f42a650518d7e1b92827cdbb1bc2067c6f3462f8be60722316c62f0ad218b2184c75d0fde214208fc1c1038a04ac2fa85f70a51045e08f84cb022d0c1e1848527060d17962d385e50c4141362ca85d0a0971814303857aa09304c40a3504789ea0b3435450458c7a18dc7fd504393ba2864281c15312dd12c624484b10a061282820c125028d40fe6cf81031be540f604180870a51) (q (ReplayFast.packedGroup 6 0x1eaa3dac7ef0f691f7641b87dc8fe720dc40f47a1906e1e823c6c8370f191d8e41b87628fe320dc40147bb902e1eea3eac82d0fa91f96416882a8ccf20f433347d9907a1f623dcc83d0f711dde41e87768fb721243ed47938f2620323f1c79310011ea63c987a8878b1f941e247478fca1d1a3a1c7e50e851e1e40587868e97202c3a5455d906a15723f0c83510091e3e41a878e8ccf206c333455d8fe215723efc7f50ab91f763f9855c8a2f1f8c28b47db8fbe145a3ecc7e10a2d13063ec84c08faf1f7426047d58fae13023d5c7db09811cde3ea84c0878b1eac1e240078e6e001a8aac5a902f3056c0bc42678a6e099a1d5c4f90755454e09280eb028d1bc629d86f0a08f1a448234dfb891a37ea862c53f21891cd60178734903b059440e467f82c619fa6f6c1651bd941a62a19068a0cf0594833441d8a821072317c1650c5d0ece1cc83b287730e641dc4671892219c205fc493017d062e0b1818a831b058c0c641c182ca07022a9c53f0aa5153e29f854e8313058c0c4418782c6061a0c2c163030912be24684ae8953123425444ad891a12b21dac39907690ede1cc83b688b3150422c45558a7e15521e8c39b07a107260b281c8838705940e141c782ca071a0e2c1650389116e2a0845a88af150422b445d8a82117222fc54108bd36be0128dae84d3059c134414b8a86052a0a2c5430289051e2a18146a23313f488c477d82ca1df2412c163104941d60b290748a9b13f42a651518046034407481188aa314fc27e8550a29f014c03a800b0159453609280f706b605362a1814ca083150c820514b82620d640a4c5430291452686786a8a28f00cc03a51458b2a1a348a1c56b0ba544ce29786b30d1e44ca8a0c0e5054112ae24680df095544f626e811aa23314fc89e47b1a2321ec289fc8430f7b1fbc3de47cf8f9e210a840d08107cd44f623e854ea26713b43869132a2770b2c34886a8a27320ec36a5137882a44d623c843ca26743cc36a513185c243c2897c73b06fd44b670a837ea2571af435d857aa253149c3725127905a1ec2892c6ad104e211e424853b108e1bb283dc6b90a760cd434986ec8f1741ec3c551238596445634886ac894f13ec88a449f8912127a1d6c4a707560eb430651218a7e154288fc3a1203944761df83eaa23719844159119905a204a88bc161050105be140816f05051cce00387e50e65445634590a482df01040b7511389b60462884c6ad0c32442441747cf8fde1f3a888c53f09fe15426e5ce1b1b6a06546e547bf90921efa887c6bf213d442e29d868f221542560b29094a21b0cfc881510b8c36197c3789093101d12de25b84b505410eae24683aa9be712346f951098cbe205640b8814a20f171435651058d121b92705c5431c1541262a19048a14b1234852504f9df606d4827510382e60a82880c84f0ef3205c3bc50f38d5220ee879883aa1ff43943544d97819e365a87ec4db09b20aea87dc6730dcd43e620a8528a1ef0a1c15282848f3b123406f879ca1eb14cc3e450f3907a20a215cc201056f0adc26e82b88f931acc347848909ce19ec3e450f181aa03bc877c4fb023543b6244867b094112ae34584aaa0ff150c83f50eb89fe43a607782e12169439e12e82e105051f2625087c90f9e20f43f788291096210c35286eb0c661b42872d05b1051438e3478e128f4712343d150e18a02046a86fc83d0f15437624483a10939436e3599088a1b300cc04a477f90921dfa84dc1250a8603ac27f904120d215441c1909b0271435e09590ad21ab09ec09c50d381a643460958138a19f424c41350cd877e1f4e42487d309811e7627d84aa8f371e743cd50cb909e1f0e40b87c2a1930b9408b50c785ca0e42862c71f0aa1430e27890638b861ab20dfd063037d427629d8343213943061a48388a17f049484c50bd81a6045a133c4eb08ea15220dfc35506160c3413381bea17716cc2ea50b9a07a008a85bc09d004542d6069811aa1671aec37050b18a860d3482450af8a4e1b823c0c82d0f011d4e4168752a15b1afc3704e159c2a211a855c48d09550eae1d584a6a153164c30550a7891a129a3f6c7ef0fd9429606a84aa80fb179c6cf407b80f6002403e50a384ba0c1a850c6b7062a1b5284fc25d0615427630d86eea1370474040805301a142662a1835101ee051a3c1c79d0f05425e83d87c8a12b17b40e250939092211a848c25d0575423e29d869306521bb2846c0d30271422e06a8138a11314ec34983410dd906fe0df857a81a303440668022a10f20f441d508587da42063e4883d0f5d1f2e41687caa0ff0d5c07b90489c2714ec35986fd1c261bb483ec83b20f720f4425507381d6046a82cd059107540fe077811a8ebb1fbc3ae4e178fda1fbc4184e1590921e52709c6fd1c231acc36a4e0b81d64122309c53f0c2537ee27c84a89be70eac2544ded810a08648394de580da1dae3b588350e8116e62dd85b909bd37662f98628894b058c2dd84a49b8b164c2e94d9f8b2618320b6c15902d9365e01d8022811b02342944c97810a41ea3abc1670ead325600480949927084c1264abb8b2616cc2e94825841616cc33f4823930e2614382898c904316b4314481d811620723d3c7e50f4d207610281c48ff7198c3b047f784da04e23c4c4350a511e160ca8dc48efb02142f681c68ef70e0414847758726) (ReplayFast.packedGroup 6 0x3b440ed8ebea4fb075c0ec8fe8a4f73a847cb81dd1f0d49e62cf83e09233249c481846b1231480638b9200a4ef49dc17982eb1ea549de7f382ef1ebd49d64e3894302a2257a939d1e90ba549c60b081651d3549be10385f3038549b60d08e76a4d713dc8904a678b5e1a62258ca67096149a64a88473129141b6347906ca4cf14b42a452658a5a11cc2a440a5814a027c01152598a1611228e3c511089142de20786190856471c37540dda48a496482081250292037407a90b6a4c71aa486786eaa4c3120c2408df389f237ca92fc4f9081149762b485d0a37f00ec8df525b8b8640ca730cdcd02023982830d2450296052407a9060a4b341049228125099603d40a484a9010200fc01152578d6e1b5292ac081015d494e1a6838ea4a31ae4423524fa3ee1b82926c5230879492e1a68131061549260988148a48f132c26d8406a41b1a3c9065245825a03c40a352438d260a7a920c34d029148fe0928138a47b173403687430ffd48ee22a8480a473103c2265237953a1bfc54b5235942e1bfc50e52338d7e0c2a8adc0f522b548c627384f114f1128e34884a2906320c4356522fa45e1bdc37f8a20a45f28a43858a22a45b0d4c0a550cd8a724332260c3e71bae1302915c6b70bf61b5a914c0a90291489e359916ca44b15c43065223824e04e28b1c5310742458a910c6010dad2f96348868f17c930769108c1d0e02304a910c6f70e1a30528f8c1cb03b2075c7aa4aed83a2074c7c740fb816e03ea560caed15820d0c19c8ad095832b0419d8b7a95db20cc19a8341158529d62e1880a90670cf4198833f15dd1f4653a815115d91cbe276922087af12241eb87c70fa2416c3e9872f105204241ed86aa89631a4c532425f877e097a251c6ff23e10f6686786ac87af122425884a307b204243a7872f0fa620cc1eb43d987b20f8c3e988270d55488627384f5151d487e29884a0a43b16c42d784dea433486422c521b8a561282630c471210913be54984ef18c148661128456a42f054458e52159546054458f521397be1bfc5ed51e98b2a47a2906c701241948460e881d71e69483e2398847908e1522904c68f241148362959198a4170e8424f47cf8f9e3842904c6911375481e3599149a2921bb2902c68f0d222f62901c7ed0a9148063548e170a91299e347869114cd47fe347869117bd47f64a991fb92de054450c51f989ce19ec2999198a3ef149c09c51f5a08e47ce867907aa3e3452483d4dfb875e03746fd4847908e1f9a8f7c67b0d5147b60058076800f1ea400351eb8c361bc28f4c5930dcd15762ae879e84b317b412c51e78d720ce437651e5810a07128f1c057228d47861ce8528a3bf019c20251dd8b461a321ebc3d70d55476e2638456a3b30ce48bb5091899613241a49090a21f04c488751d786924756095910ea3a70adc140872d060d1f7e3ef87a707494746106862aa39f0b542e286aea39b1ea43b451cb8b3a0eda097c12f013e05128e4c09702890f461e884dea2c712748b1842ea38f1ef442850e5a1ca1a928dec7e5224e1f5435683eb01c20b048de48318f5620c28e2c0e721b6470e34991c18faa21328dfc03f095146f6033811ca3770f1c22b51b981de04728dbc40f0fb546d601f83b4a36716841dc515f8a56138c23783a122bd46c60a6809d813a028c01151afa25204e28d6c5c9224546ae82f8138a2af1a4c8ab51a98ce642b22d2c5a50e51469e07590688e7b09fc39e8286a34b137408e51a3807e1ca28d0c511085545460769150a33f0f1c240519d8bce18328cdc4f7095542161d08531210a127a8ccd0ff0941465e30a86eaa32b037c2545193807e0eda8c8c7cf0da1463e29d80e50d261eac42886eaa31b112486586eaa31702948345189810202528c3c4fd0a9d461607b9068a307019c203518182561afc8be517f80a601da8b9c70b0d661a3c8b9517d8dc61b84294859b0bd618328bdc439012945e62fc842ea2ef186c37751758d661baa8b9c6190dd51a5621e803f077119c634a82610ce145c628886eaa2df40f404a516da112433c82340f38b2a41342b5868c817f03cc05f516b806602540098076a2d31ae434787010dd944561669114a2cf0f1c22c51658b36182a406c4db08b103e607c880ca2c71eec3e65161889e432c377515f893e416c3f48548a10314c41d09081093d145e28b88508f8b1f1440c515d81be1a328adc0f10045456634791578d661bb2886c14502620d7212fc7d5109a1bca05fc25f017d442e2d083b6a1eb105422b509d895e156c143506fa0b6127a831c71720c51cce39987dea0db1ae43764a5d878a1f7a424c597076d20f62078448906f097415b48358f7e1122416c61b067e1bc2415c6b32139207e01a80390951206e02c84de902f17e4368480d81e6008a1d6c48d0759202e37f910a8f931bfc3e444bd89e612f208fc165023d2016349910c90071bfc87a45f1807a17c2400c2d114b91fd60cc906c8fdf0684837425782be095a12dc15f04b509560af825482ef056c0bb417b82b605ea0ddc15d03750e961c983a4874f0e4c1d343a987260ea2251c4890945112e29c844a89431224250449d891212722a4c5370a911bb629d86ec827f14f409f46ef8a761bba375c53b0dd51bce29d86f288a314e4228444f8a72113a224c5390891113629c844c8a2f1fbc28b47ab8fde))) (q (q (ReplayFast.packedGroup 6 0x327609e8cb0993706740c8819f1936337497a8d84966b33ec6ac8977033a06440cf8c9c965f15042a189670a86257458cc543163225b258dcd59051e33ea58cc7050c32364467c8387051e3552587c24b15f20c742a0851b0a3214fc2a18b2f213e0c341038201166a32b458c8b0f15ae186467c828f1aaa0e1c58d86ff1b2132b629f834113652cd629f8a1c965f14fc50e831d0a8214fc2a18b2f15d22c6458783350c322b5c958820d04023472597c53f0676271a57cc51b0a320c740db830d15f20bb459792bb1669322e2a0853f24f92cd628d8519063a06dc186825104962be41768b2f027a2b044d3820b25612cbe2a1895e95f3092c128851b0a320c740db830d0a7e150c59782e5155a322c93a8d6b05e6083469e826b15f12cbe59a8cad1a8e2cbc09e8cae99db288c664c717144d32be2a18972965f2cd4656824b04a2146c28c831d036e0c342a18b2f041a35ac647c13d191e18644b64c8f8a82150c4b34b378a82150c55c861915652cbe18e8543256233b41478c8f255e2cba59ac24b04a20c742a08213041635ac9588ced1916351c1478c8f166e2cec30c8b34991f06740c8819f191e332497a8d649917094428d8519063a06dc186853f0a860e1c17292ef19152be66768cc91a32065495c8d6495eb15042a1833b15ea186457c4ca18a8604f456f4ac1995a07440ea8ca1261632ba419c54315824afc6c68833066e2f2a8fdd1fb05b94c4e4d289a10e02267296bc70525ad36362a192bf10662b0456e4c258c3e30925bcc53f16d62de2670cd8d1aea07746705311861a4c3e0429094a61b059c0b2830e9a33346468481d31ad134660e881dd1a311fbe0ad87ee8fef1fdc1854d878a3614641358d86a613146c28c813904da361e1858203061d34c612e8362991332246984d799a5e075c6b04d3b9a7633840eb8d749a9f09dc09c4d2399f634ec0c78199033632766708c9d25ea361a1bec1cb19910de61b3853f0e4e0d9c128837d06ee0de469d437d9a520df46ba4cf39ad234a40ec8cc899d335d469181d119c133566748d4f19aa06446794d4f833e06ac65b4ce999d2353c0ca8cc49a1b4c246bc877d1a1a0744666930b807a49e2984c1d503ba34346669307810a071c982c03d260715841f05301810a070212dc66504b54bd62cc8d25806e0f8264cc5690c19322e29f85431aea348c17692749913322464c81a519a932260d392f49907322c6418cbf03523222641c1af0346320a645cd25198a069464552ff85aa0b2c4a04c1d983a306a97ec34f071106062b68181004534c665f8c89035a34c297dc05700e92bde2d9818a95e32bdc1d08af0a5f325cc19189cea5a34b4457d4bc586762f12673d2f91a4a32fc0c88ce6a5f34be465b81a319d14be60cb818f19894bde2d9805703154bd60d98c82a5e7435437052f18b6e061a977d1fd0dd2287438b9214a5db33e46aa819119b94ac626a84d725614bae02e8184a5d30d0c5f94c85990a339c6448193197d3216642818f0332320a642cc85034a32da973cacf0c322b1a95fc54315822b3c95f8b84a5cb110c2f2509f8a36146484f52e3806a01e296fc29b25be4b94692819103524b8a96fc29b197e33140cb81af196e4b7c64152e5831e068c0d28ce925be322a971c29b19ce4b7c64452e180ae062296fc0570b66062296ed2dd25be32dc0d38cf2a5bf066c0c78cd4a5bb32fc698819519cd4b6e1778d4096d72dac37d86f716d12dae5ba870116d54b66024806ca57b4af455f833d16754af61a1833f15552cae5548b2b02a228ea556c54305be2ab495e8aab06762cea3fdc7fb25814b5e30c8d9095a30cbc194832515a14b561a0833515bd4b4e02592b4a5a30ccc5f952cf8b6e0622966c71b0e1e31da965c5690ba54b2629f8726a58f15042a18081254d4b1631f92c38b4e1732960c04d03f24ad295fc33317154af62a1833506662afa333c6670e6d4aee1a089cea55f0cec5554aad8a862ab49578b40a57316b42a085e70c4d4ade082806aa56b16ac0bb4ac18a862b02959c08101594ac616f82bea55f0d0459752ad82ee4aae2e692a98fc61dca953c05301594a9617290b4a547256425fc98502a224f214ec27102710a6e14d8d4f1a4a069c662429b853634c40d58cbe8537068c0d88cd482170a7425f829a81f7042c07d52a18116085c0e2529f80c6017422c529d8bda207210fc21f03894a6e03687a90e894a6630f86ee88970efc234844a921b243c4868022a52f1a3c37f86eaa52b13fc08d51598dee456201cc3f70b2e00e41dc529389b60fc408c516389ca458a05cc4eb08d21522044c0b90112008a8ecc6b923b14a4607b835102952d3e2e285c3169d485690a8c70a4c71a3c93148d1924e24a446e88c711a2171416581731e0d4a3e10381c4a51b0354254528ba5123adc740819d1b614a2694481910352371a944cdf503263c1a943c8150fd549b62ce85a10dcd36ee6dd81a7033606cc6d14dbba4da06b40ca8dbaa4db49b46d35285a50a3d4c76181cb1f194a1694281cd03ae3a4a942cea503a23cb277fc5f323c937be30386e29b7b37bc0d681951b7937be77f81931bdd3abe14380bb04d13a2675782ed1d114a0e7868e8103a23bca900c4ed08e64802940cf6f03a23b8a93fc9290b86240a93ec43909013a867948ea103a23e1a93dd27b24fa) (ReplayFast.packedGroup 6 0x245c34787c90d4a030441390d1212623a419d915899f70e641ce913492270e641ce9135122533be4528cf319dd33e627e847b0a9d33ce1cc8ce70cf62242677c5650ada174444f85fb194633b681785c3110133a61a7822e99cf13dc8534ce5999a1a3266ec619206933661cc8ccd89ee4652647cc8f1b9606840d68e84997f0e6459b4caf8d8a14a2651c5650ae621a43054aad8cf62ab2434cca30e3e21a464d48c781be1a2c8d7486999461c7c37a8399166e21a444f88c71122229445884e70a561a3c6578ac10fce424c65f86b921a621d265fc8470dd60cec30c8875111a32ee2a08bea995f0e641ce846108e610f444348c787322cdc494892d12361a3c27380d3235e434433988eb06761ae4376884d0fca1a942e288c6995b40847cc8639204532ae347925090d30b94651889f195a1b7c2fc86f5073a15cc2bb80210736007c2b6801902760e24069828321a2045c134806721d20d3c2708501015618a422f8869047232aa656cca3070e42f465182330bf20e6459b871f0dea004400c889f195a22446578078996318a422f4caf8a5622941cc839b0ada159428085d310c610042e284610cc24a1c5604cad84660e641cd856d0aca24a448d84e7195a32bc2e988c708021714230866110261f9489190e911b932be008801900f132b60088019194f140403c4ca3873a15cc2bb80210af20e6c00f856d0aca006409d8ca32222431c06982e5046604e48688117071a149c44f80670dc62c6c2fc860d0872329c13f826921d20d3c270850101561164655c8a5110222342e187b0994f00442b283e09947327464d4ca18fea218a64dcc9b11313276008801f0aa6154464e8479012932762b2856d0ba215cc31388b1114a220444f888d0c321bfc92d4c9b82a2216a648c5270dc5323e70d8f2103263b82644c52d24012cd693f89268feb36ec59a87f51d0206946e34c8585fe14a2641c6bf0dc52fae1ce848f16f304ac5b5c6bf0a512cde27d928c91ef23dc38d8709126d23de47b870111f92cd66dd8de71d4a064c77d4b1b8af62c6458d8705126e15ea597c4d5061d2c6e44c857a96331c5c37f892c922f245c48583a112452c3e04281c68f6311ac88e87b10cc12b062718548955b14cc8c884a0935f36ec94489af1d6e06bc6d849afa5123a9236cc6fd211d1b4e36985070db120ce2fe865c843f022c2f9821e8fef13d48f9911485370de456a8a6906fa135414d838886fb1fdc1be8d0903ae32ea1bec1cd06f91fde6948cbf03a233fa26ac085212a0d2c3be429b85360de428d851909aa34ec979853f16d62de45bb870d16d9135614d8ad506f2146c28c8383135e1fdc556429b95aa0de414d8ce7190a4b7416f84d50706146c28c8a69135e4b1c95c822f262220ca26acad506f20a6c67382e525ba32146918a69158213542a38ad505ca14fc2a18af9a46a47f2560c3fd087245aa14dcad506f229a456082df25be320c14d834f258e4ae484f877d04592b061bc8a6915822aec6444af58012004c04a4ac195aa0de4019805725ee01d4172829a94d333cc53481d703ba34d2534ccbf03b633621ddc03f0b3a0eea4d7cccd1aba075c69544d59af233421bcca690496135410889af1ad62b0457a8211040634741bc85430702361c13592db15bd2bd6104821119f2150c6aa8c9b12b12b0612584d5041208444d78cf9040634746b58a690a7e135c2628ac106960e046aa8c9b12f212fc177811b04e235024d7c4d5135e150426b84c515aa0e0457a8af902a22c3c30c90b512952c3e26b84c5216a254257cc9af0a7e2be430c8a1695f3150429f8a0295eb26bc2a0854315ea18644b34af58a8625b256ac3790a862584560c3790a3614fc4ec81510272034c4a24a69849613541088203135e146c29f8ac114d204e406984bf166d2b0626a825107020e141258211041e080c10489af25da2bd428c8ac119d22be456a8c8b0dc63464510863519b12be62a0853f0886151c5014ad595aa334257ac53f19d21bec37c8a1695b30c5c93a4ad59a2607446b04ac19582329a534cd6b1a3a074466e44d5849613546ae89af15aa081c1008d7b19de343456c8a692612352a56cc541130218644c34ad59aba146c28c830d1a1926be4d7854315b22b544b94ad989ae13149524ad58a7e28740a8895694d3067c0c8819d1aee333497a8c90935f0de44f044d586f226bc4f089af15f20c7412583790a36146426a820d041608041868ca71a3a2bd465044d5935e0de426a854312c113564d7831d06f2135429f84d706762b5484f82bf17d60b840a88a6895ab0d044d449af95f20c741258b0f135e2c6c59792b115aa0cec1a089a695ab0c7459792b10a82150c59a820716322aac56a8ad9191e18641c38cf91936355258cc5410a860cd458c8ae4991f15042a18ad525ae2b6259ac31d256233942a1895d0a7e150c19a828f24ea0b946824b2f8a86083410582011a3a323c6534b1b935e092c57c85431636082c1008ca7027a25ca58dc31d256232bc4e78333137526be2a189af12e626bc125851b0a320c741868201040a427c58d8387137604f45974b1b935e092c28d8519063a0c34100909f161e4c2458d8be1166a2f8e38b8be2963733b458d4b2f99460a3c65549af8496146c28c831d061a08041028207213e2c3c2a08b2f068232744d786191369)) (q (ReplayFast.packedGroup 6 0x1adc2e2931d0da14d8e18b91f11d894d862cd859d095d18262b185710c1139ae73581011bed4d7e2e284bea6bb1b1c390535b8cf6260a61fc4e709e230fa9acc673243d4d5e2f681c2897b172425e53558d72145c83d53539b0a04240d082a0a6a34bcc354534f860e4d360428094a6971acc9a4c60115594d1e992884aa68b4d1419d834317114d1660a833717754d0e2cd868ca6833d6c79a81d71d354cfe1e7845ea3bf0cec8ef533d8bf2458a99ac2d5097d4b6e0538022a44329bc5edc6b717b541e62649078817f049c05f51dfa2b21acc83e8bdaa0e71aa4081921e994f4b6c7b54c5f867641b25edc31724412d9e0428925807a0252399c733124a276c54bc0d301d641a417290c920e6014c0198ca6924b1ccc4ed8b6723be2a5c62184f5247e030485f8bdb124a249c06f80db18be14c490587c721264cdc1a68c7120f6303a8efd23f23be4cd299dc68f17c1477e91f80c122be27aa5b3d1df16ce2a5a5dbc0df247d2d9e85f8bdb01ca0b344928927247e036c638933706a60d345db8c0f20f621343c0880516cd4cce8c49068a3bf477c99a91df266619cc3d18a0ea3bf14b491f80db26621a4406084ed12a2226c44f8a23059a039499b831d069a272435c907b108e212c426846120b61f943a9849f1b0a04241cf85bd23bd4ce6539907b15454cde092933920814cce9999336a673052404080b6a66f049409c933581be283a999c4ed0a5a48fc06084a120b620a4998904712a14cc685f89b4a33f101c8cf84048e671ccc4ed43c187820eec20250c981a64322997c501265b00cc15f932b80ae01e2994c0d326514c96843905b0a6a139c33d849d264a4422994c4fb214a422c901905ea64f116c22f83c70909427684e90aaa64b108c368509d89f24272399c3c301a64234172811702521cca991c16104fd1cce01984ab883e0252237c46f13d5104e339879c87874c844b643c189f212aa17bc1b905ed0eb637284f90759031606090848187127c06280c322121f5424e841108260f0c1e0867d0cee1cca928c33b24a14c8650b815112a14c7e0a88a7aa63b20ec25a531b847a0c8430e837f0cbe20543cc4bcb8b8617144be4add864e0c8c5e54ad195a22b745775319848a24f288dd11b0d594c5e06080df23f22cf28d0c80f1022424c3dc86ed0a0e468298ac355106d4c4627a82d30d594c2635292f390761b42977c47113a14bb67538aed1e5d4b7e7e28f4705de3ec296ecf73200a07447734fbb8d221a3c5e74fb59c9e38cc0e88e409e773cec7b08fbb05de3fa279dcfb51eaa0bac79d4fb585e60bb47da52db9e8e1a847b952d78736123c26f52d58bfe1972963cdc50b2632628a8c4cb22a14afe1018201057d49762b0925ca577130c268811aa27b132489e51138742172480e4f899f123e4c24d8e669f03131c8894f7f9f0a3dfc2128f8087970f2c0324add86462b7295cc053256300cc03c50a5966e13ec8524fbd9ed23ef41778ff8a55f049c0b382690aee417a952ca1b02a625c294ac96902a62832949c501166e03541fa8118940711cc2338a02a51f1c8c8905109891214c43ec48358c321a9c32f84b3106a203a357d2390f8a197a353c68f221112d635384b50d5d4a3623885c31c214a26347927f8c321bc48659238955b139c556527d850e09fc3368268a4b7028420e5231914e284c4558dfb20bd48ae507889b113e37ec011520d86460c9c4d3520381da01c408c50a5a14a16848df83b6a2f345e48d7504986b241226ebc4711bad365e6cb8138a4031a3c1978e12a3e704ac8e7c0df0271465634786b90c3246326ebc53107420fb627a90c30b8620a4417905b1bae127c08083eca3230c4c121837ea22b434401d9114a26b1a3c298867b1c25445635f830d221f06f404a50ff86aa4752879c673216942de263854ea16b13dc06f90aaa10342044e78329134d427e07b835b2081425630c84670cb94246189837ea10b14c490540b781ea02dc0115081863e0c944dd50638b8a170c5214add863e0c9456e50359276408e0a9894ea03713b49064f218a6a48aa630c4e518c13bee27a91ce9d0313ac8314e1189ca42126e5c4e5210136462f6860c8303058c0c04d8d86524b52416c693105903c607881449b0f131c9494aed83962bb2277c72f09dd20ae37c882a9b0b13d488a43c5872a0f1269ec7031a792b062958ac08db31acc36c4d7b8b5a371207dc05501f535e62f9928e9aef13d49184d6b85be42426b2c357221d325e0b28c969abb14ec4014d5581d642c26a3c4f70951350627f90c49a7b1ae41928d289a6b0b8c07792949a5718648e386ee9a531a3c37647eb84ce11d43f58d23902a198268ec67b21fe127268cc469077e1122686c68f21e63842684c28704fe19b43464d058262150c5b54cff82620512679c399232933be38f926a99db17148174ce5a406210a66ec2e50711328e008801f0129245e42590870da1244e2fd88ff88ce42da3e4c869073215dc2b28ce50f92227c65185730ada23fc48985fb0c4e229444688b119e63372489c869115523fe43488ab114a23fc486d119110d23fe2b2856d0ba2227c6518cf30bfa33b23e4c89f194621a42b6856519f2174467d88ff122a244c67987c891ff33e44348cef11551f26385839919ce0044010801f003214f467d890d11fe14cc27385c32036) (ReplayFast.packedGroup 6 0x10a62148505085d018e03182c1004a10b4463874e8ea3424c694474f9536304c63b84f50d1e1ae419d9148897b271c19d8a1c885b0d9c39980251436107c96393610c1a17ac2f381390252025401f91bf1bf612bc2638485169e1b7c22b8a032049068e0d18e6a80c7009420f806314350af62e1902480c71a2c84e4025804a10b43a8880300c61d3c01d867b057a030420f826d05be4d3c160831d070644842a884e1167a12f2031c74f007619ec33982bd17a2298452485fb083e018a524ca49059a26c2031cfe31f8a02549a680811e8e018c1c28b41839a3e1225eca9516ca2f6462085c51b0a11c403484bc8e9f0af40608bd1168217ec33d8b610cf61d3a5a0c2c105be19ec2fd894d0cf648145b68b4106760d045e34b41a2b221343f28b4096c3253433d8b4d85aa260a5a0c4f516c21ab259ec68f22b221343f290c30d5a29fe2e28b4c94df433c86148499a4621023a7c74f1f89200e216875126bd19ae390839087e70fcc424442d804a0af42fd85350ea229fc21682c1018214f4335868f0d66200c9a884f5129919ae50a84e721da416c4c6895710523bea334c26d061d10b633482bd0bf6030429a841f17a23f84335803b085a245c09e91891cad10b60608a61085919ae2fd85350a7a19aa334c2bd0bf6030429a86c7083e010c9b7914501b609d413e827b14de4d3c18e8349122e10b47ec85c30b8a2c943344a6f8bf6030429a8a6f063a2f5a537c5fb018214d429e8b410cd719ac4018917067629bc16a8b3c96833f147e78fb11fb20bac2e28b410d1e4c5a216c535085919ae2fd8b6c885b2f8427390ed155a1f3482d85110f7620a4216842b074211848c3866a9813139c8764be1952a0b345ec4bd7922e2db64e786b7155a285253fc025057a17ec3638a7f16da2f4620f936896db1c8481c4a7f8ea2009415e85fb0a6a1b1c20f936f228a09ec3638721071a40c418e85c5122e2db251fcf3b24e919a67e98eb923f219a23a8c0df0049114e22985288cd72f448238a7e8cd300c42c883a70f4e1d9c0b642bd818214d436380df0cd60b0415e87510cf62abc16f8a9117ae1a440718c6521b60d0442686690fca1e049a947518cd6037c16080c105be30623a7c317138919ae06f8a3f0182037c33587510e9e29845f08c188cd72a8c359866a94c30d24860825d23a51d3e29a874f0cf630248ef8c64949329241658a608ea3037c13a80db0ce603043a84be1859a2f5c9a58be0983309cc8fc8a9118ca489c5eb49af85aa261a492c4c909960aea3a8c41f0e9e04ac9a68307061e0d24358936b0cd51d3e29a860118322ab46328c090676245a335d349152119a63a787512126416c8ac90ed18c912fe33586c4804b4c7425f80250cd2107c49285350bf626ba5b0c5c5130526be363860f05be0b0409c8129024e434404a8009007a00cc14282690ac615ac2e9818b16c226bc1c387f526b526be67689ae94e7014c03a49178d66245a334d0d1263a29cc160813902420b7c51f866894e70094492c1390252107c4928286947f19ec5074025897e434498e86c7083e19cc9b781390242009416f827904de451451f85fb14c62d841c3838314e52d862a88bcb206129ce09c812921a229ca4d7cb25135e4d4427384f514912c96348868f167529ce0e38f3b250a17144bc4a638ac215c43464a3f858219a615e853d183209cc3548829264a2f5c548916d18c90af627384f5152109ce348933a804b12fc98e86c7083e4dbc01291450526342413985610bf60af41c285511fc640c4739810320c50af68688b0f0bf604e4094841f0cd20af24d7c6b70d662d02334c0950066068c33485c51dbe06a470c466994a628fc18b833b1fd10af67e28f4703a23ae2139c6c721a2451409c81290242107c9b789870a7a107c04a8601006609cc9ae8b6105aa0cec53942739fb23ae40d68df68347040c0828da080c73f3c09e8e4a804b1b1c09c8127083e4dbc8688389004a17ec8a282930d8e342413f855f0ac2158c134834f038618a47ef80630b8a3b7c0d18f9e80c74bb411c9363164900963638389063a04e409481270a4a1484090841f23464dbc33990d10a7a30648a28987135e058413985a3007a1a342b585710aee19a482f802526ba0b548ac9347152100961c8898718320e2429e802526d62a445319347267100960b0853f083e0d3c07c8629057a19fc031805709be117c27e854b20e200947bf81b31fa926be684827f0ac609a415890d9135d2d8660c853526ba45644259087264a488416a8b60a6bb2a8c16a8b729fbf3e147ec863f1fbd2a3e2b08d08897f0d9c39985fb263a1b1c20f8a8f26ba4d7c25f860f207112fe9af935d070e4da47d38241097d4d7e33d8a0ca6bb1b1c9b7914526ba4d7c8184a8f86ce1ccc2fd931d0d8e107c9ae93750c1e3f8c7399039020619ec54753758bf61b1c20f936f1fc639cc081894ea6e700cc9a65371859a26ca8d1c5a123454dbe3049342a63b4c749b6c4f7083e04e48df812901294dae4da916d14454d9e29a842f227e1b4260cc6b70d663062159c2b50566137a98ed0d106ce1ccc2fd935d083e14d49b39369058212fc98e85c50ce640c43d185d8a6d31b1c3075367883e4274339935d06ce04ec39985fb0a6a43441c6831d24ea287435b8917922e45629b2c4c50a514c7609d9275097e)))) (q (q (ReplayFast.packedGroup 6 0x29dc735804f018a252c207884312ae1a3c197895108ce186493f86f10132213c49f87c3107a12e47e6894d0a6232c44a184b3058e43fc4a044b3929a14c423386190d1e1bc442787c3107a12cc42687e510961ee420786a90ce63dfc8284cb18a7a048c658480b84864b52062c843009e2544062894312ae0cbc7e6894d09ce33e486889470182170c2388dcb058e0dec4a090ff10153f368cd8842818b255c3478d3d10962134427905b0fca205467c894709e2170c23890c30d4a0dec3398661233617e44a680c5235d39ae0128e6b14ed210e027884312a93dfe2fc842a908739ac0278843129a255c19783192269210e735804f1086252c87989510f7a47cc4a147bd88ce17ec20785350f7a4282421ccf910853bee1979158908714d4735804f108635dc4a68957128e0e8433d832f22b2425c24e4e6b809e2512421c41f14b91ef642187bd085533b62e18d848187260c33d898a809f053c73582cd13b6030c27e804f13c226a467c928f0a9e27548ea90ff08c20c7467689929cd739ac4ed80c309fa013c09584f513c233e409c928f0a9e275c4ea868f01821184298840f0c32466433990510bf2383421589a90f6e0d0454d4eaf873e10a2735d1f3009d030e20f804f14ba276c06192ef09ea434406089d713a2372e29885c32416372c82d84bb1052430a706c6bf025643fc12e8e0c9c3b134426680649c1b4c3c1874bd18182434252ec0df10ef13dc8df8bd0809f053c02789bc818704ec08181051c1a4a344eb404f809e466c06181230a7a278467c89d70d720cec52e89d4818727844e8887b10ee030c4eb404f829e013c4ef40c3874214c4244812301c613d429e868f0185013e72a8e1d137a278402789d69caf1adc2fd93669cab13dc947404f809e0cec4258d289c93072c7654e1d8d661adc5f947558eaa047a6acc691058e1aa253bcd59004a408c53b4da1881e44225edc53517b535660a78d4a9aaf0a1c2cd8d088dab19ec36a4d31861e34c41864d4b804a2762691c5c308e2197a658c6b90a2e34f2657c5b9031531962b2856d0ba52f1e76f8fd903223c7a59ec56d0aee1a6496b4a7b8aee15cc1ce8cae949b15942b685d091274d348c482308b4b15b41cd8573073a32c2213c5670ade174a012c41f004a034c8648033012a04a409c43ed89ce4662031c511084d013e29e81230d6e4c92012c02500c6013c52683ed0b4a107c38f90c509fa0ecc2ec8947178e2532405c957101624fa2d2c02500c6013c4aa83ed949a107c1f690c50e3e13f41d98a7b058210b403d85d909ea2f2c80e88930b4a12f454ec3a1137d224e4c6889313e129ee86284fd0e3e01ec2ec8bcb18c916964f389c50b8612f21f6c3ed0aa216921f6c3ed046629341c38a7b09fa33e42a78461145213d44c58a090b8a0b543534a7b883e46d42ec8a13153a27ba2d2c07b0bb229ea1f6c4f5149a0fb42d28cf914521a3c1608a0913160b7c30c85c513721ab41a088271537424c37845a594262cf44f743ed949a0fb427e8cf90a9e11841c48a13091214c418e8a290b4a0d2c5048ced1345169629e89cd15362822022c0450b490fb64f78471142614c41d08a9107da1a3c5144ced81324a22632cfdd020a38725f2c5c509792f1e2e1911e967b0b046eb82df17c92a762e183a11fa22a460818105251929ee4c5889313dd293620f8a9d12aa431438f84fd07662a445268a7a94bb12242988a5c949b29342ec9112953b2884862871f09fa01ec2ec8987112627aa54dc1230d72297620785171a51292e4e2867d13cd224e2e480691c3919f62e484bc876749b41d940c38d720cec694884b109a416c06144118e3e0e42027c063004a0d9c399872f08220b040278a9b149610b42e28a71153a12f634786b906764492027c411004a12f4208806305820d9c399804f143912f650d842d825643441368b60884315849654411929e4cd450e8bc700c60d9c399841f0822013c095834b2229013e39784bd009e271a208ca1d08422f1c03183670e66107c208812b0d7e10b433e83851ab2355c8be467d8d7e04ac18680850cf910b68eb842c88231cbc09d9345082119f60958d491a96047c18644218842253a33bc0c10ce645e2210cbc7084204ac1b3873321824dc48ff8389143a0d2c18e86bf01c626744d98b3d105a19cc42690510f02135414f8253061d108e1fe85d88843018c1b387330cee0b344d9806306ce04ec399867707120c74397834f143a49d429e81230d7234a4081884b109e28344ce905b22122054298861b243e127c35084230842195a33bc389063a1cbc09d8a1d082349d4027c68f01c614f409186b91a52212c4268851141a224c44b905b22121f943ae8489081e1044839813f0faa19f433b804f1bae1ab42df8a5c98831a3c8f54c199d5e0a025f0c0810155018e0318673216a2f82609c5610ac61b125f0cbc7118e018c339841f01be1e8e25787a326c2464a1ecc68f1a5217141ec4bc7804a286a031cbc700c52f660c2818700c216e25ebd0051f4e075c7734bd189ee42ac8858d46903f3f3409e8e48876f0fd440f83b6978f037c9b64b6d826e14a25b2c5a12325018e06f806296c31afc187830b09aa0e0c3714b3da08e26744139093105929862b192249007075c774474fa02a04f472a442f8bda071a031d0d100c510b61a183411701) (q (ReplayFast.packedGroup 6 0x4b8408e50b9a19e1b6263fc0a71f991c5685c871518fd42162978711109130fe09592ae95a34834568476f89c6486a3abc4ed187d0ac62729084825b140490140f1825a03c210ac2b1042a0bec3ab876f0391319627891bc91a3319446843d789e60f5a876c53b2389439e1de84bb232e117a63fcc330e1231fa3f5c5c70fd543963aa830ca1b31acc36b4d2b8de212ec6954c35977a18645d64c2f986a1c1461750b9986a1bec61950b7879a1162402c2c9100942d65528705153d42ae82b82131df53f3620a933e837f0d547e681be8e5300fc39450a586864562850c48f23c1427629786d6a12f477413f503fa07e274232bc5c30cad41ce8028f59039e3e4a81fc47513b540960be9314a047059c99144a793be129c4eb47a5882a116a3a5c74b0f494076249849104d1212635b85fd109140562a090f89fc73f2c7f181d51e953f7e10083069fbb1e243724fd580f617643fa4fd3887210d422b40a181424b6a7e8d29b07493f360bf822e9f771e843fc4f7f81f20afa05fc0cf017d3c6e33d86a49df7105423b91ba8f471a2c06f87a30dcd383e7078ed703263c6a735d0e50941395e26880ed21710c26184813e9cab1ae46104dd7899246926a5c5c522452a465488dd6997f059c0b0827f050203049ac47298e5244142ce8728996304ac98647938f261dca61cc02516b1308634791248ce319c482586e48ea3209c2838750983f06649694795848a17143ca4a3b947602645234c0982ce05941834c0781be1a2c3d188c697f308a41168bf580ba062a5f9c0e7067a440a5f6c6b30d1e4c22418c4f5059a1a444184be59be609ec1d54b95866e2e525e6c5690c152f165e2847508d2301a5e2cbf508da2fe25a1c84d0fca1a924d5d159212e1f32441c5750c15212618b86d68f2f04146e9432380a6008a150c32306ce1ef40a9802506460a8477d884d0fca1a3c0a7836712922f1488c8e551aee2534354853306e648021d7c4e723dd0c8e1508efb10a61e6c0a78153027640d486989c7130a0b4411f832285432d0c5f284ff179a054c86980250a9e118490683af2232220c42480e711f20c64163837f0f2e1f9434882a1130e430c4be42a185422f2c163837f0f2a1e5c33d87e517ce279a150ca0f139214cc33d82a0909326d44d589b10632090c2fe85c30cf62124369488389fe153c21b8b36875f221c4d689c111060ebc4fa84e70a6619ec6ac883b21410ebe59b90a5075e4ca25f3c4f123592f965a18bcd02a604ec0698025136627dc163832721a6271c18a8985047e0dfc3cb87e517ce4a542738be497cf1e746f9867313d213c489d4be58cf635625e6cb4321d6054c50e4bc58ce619ec85a894c96b718542074b43829e255a59dc3cf20d52b7650989ef074227f253fc9a3047a288253bc0d7022d292e01e80852606071247cc23f0486261a47ac2e1207d238e06091f891b3017405548c1927e08f44a848358256422a3e6c53318111ef639191108f3313c42e183bf091220c23cad12f09691bb629990a08b43168461c85c916b516862e285c31695103e23c90b721e90fd623c854e876f0ec4673439f928e11ac4a5404f848620ca012c04f081e129c0278a77081e107c1fa8025214a13fc06a841f166e153c85585a1076e046407681170ce60e7c1cc84611bf6434c86a905f11c623d472b88f8881f009420789d707eb103c0278a7709fe153c20f80d321a61bb459b919b2156429465f8dfb25260fd43398cf9240603a408b90d50252417c915923110e21ef444446ed809e29dc86990eb081e13fc2a784610f2a11ec376479593620b1c5078a1514021e644c146ed8dda0b1c4d846ed942a279c2788a4b1305111e2e18a7e881f013c53b84ff01a6103c3ca8025088e29dc02790eb21a6103c88884ff0a9e107c24a8723236a034c2ec88c1153a3eec09d835f0f9a1ae4376884d0fca212c3dc853109ce118425e86a90ce645e41d08835183d1f365f687cd17cd230609d835f179e30846188bf306661f361d085c3201d103e012844714ee013c87590d301a614c4273848909fe14f467c9203027204844f0840f0f9a0b0408b8073255e09fc0b0905f11b20b2c4604a9d86822f12207cbcd18462fb42079354908b04ac88a48358b8a2d0a3e6c97b17ca26f233ecd4b235d111e2238a77009e034c27f867d0f2b0b0408b811b01da4ac233ec795065e111c53b804f21d6009409d90d306be139c24a841f236a176433e8bcb097a2a74807467d930e27ac33e89c88f2b29dc02790eb21a62b74223802502760d7c24a841f236a176451189f117960e848074447809e29dc86990eb09fe153c2308cf9088e1e543ddc2d1058e25da3cac53109ce12243ca87bb196212f420785c513011eee4e189790f33103c12285c510691e5650289c9081e32c2223c04f14ee43ac22382d1058e2cea223ca77009e43ac8698add19f2139c2448a2313761a440738a0b088e273a031c7c70f9a424c3dd80630dd91dfe06990e685431a441688315214220e441f88450efe1f943cd82a1096a066c1bf44478246119c29e919104861e543cc80b30fa6205409f844725a9372e11f837e9a9749e414243238646424253bc04f1a96287419790d3138e261469e82d110870c4c11f912c8d1334f4343ce15232112e634486870af512ce88081fa818b10343ec404f804a) (ReplayFast.packedGroup 6 0x170c04b809913ce415450043dba0fe25a217ac2cd218502de37f8a0e811328440448a0f0dfe2852044ca111afa28344e2823b13ae224444780b709c213d427890c5129a279c50982e522321adc4fa8bdb212220e44b4909301d6022450a831d1a5102de6be82f5142602dc4fa92251afa283411d89d70e3e15444f38d41129a27148a48a1513621ae419a82cd1842170c50742f59afa28344e286b7062e0f6c4b48123212227d488c89e7141e17f42e18a150676317c25e884b0582437c84382f50da6094c339828301a62d344a650919afa00923c5c33921221e2c8f3450f9096437c84843db8476275c6be8a0d142a1a3c29d89c50d6e224444790bf024a2a5c4d8894d02720cd483d82cd01ca030406d884b109a2144610933721be421c3a9835317b604244cd89f52122446428789e707b61eaa6becd7d1429449e172838ca10b036c99b4d7d9afa1c045084d7d941e27146be89b120f621443f6884b210e42144fa926509da2842842c0b7210a284a881c3530711201640289829afb08ec4eb8d7d2205416682c92669afb03bc11d89d705be271485f80d3219243a44b4913d0a020cec9968d7d069e266a881d1031299445611d89d7220705448814f199e3225a2881d0bf12d13c660a88a0c9afb034c6be923f12d135f64e28123142235f4509909121be212c62f8a149afb08ec4eb8d41141a284427689c5016e27d42968a15141e1ae4347920e97b335f45ec8f18a1231adc18b82f69883424c5078a151882284254dc6b322ed08ee54d880b0dea08ec9148968901708ec4b485451016284c50880b7004a27d2405ca110d8e08ec1508968847708ec88189e6847728445078719047626c488c84fd19f227d42a78a0108c228548488619109e205440551039422283c38c823b13621a4416390c3104e424c50a90918e32049434883292216455c69e899b142627141ac80b7222908ee50880f7213e410483f899b063a28544e28d3d0e06214c3cd90eb129a0b4c11d909094eb08f453a408989fe440c0448146847708ec4c1510989fe153a740d1090fcd0d5e1ab9152953728349138153238a25a23a8c0f720811a1e35f812b251902de50a8a11141e02dc4eb82430d0e25343a891c525291d463478707223213fc4f3854f09e2170c230847914021864353865f06de2a6c4074687942a28443478a0f016e275c3838891111e0b4c0aa814f141a25a488c89e72186209c8498d3d221627144cd835924fe434232bc68720f502de50891270ea227145078a15016e350450687051122223c34780d3247e04e44b485270252049c0498c5f0dca008c426884f0bf204b43f2881513ce3a0423a82c10cae045c30a861900a63f3450051278ce61d444e280b71a8228345078a151122223c0499127024a04dc82f8969025a0cec4f382671421449e84680b68ea3434c05b407181da01c482e426789da1a3c38285c304ce1d4435240b79122223c4a680b7138a1afc095928912d20544506853f0e3e431464184c30f1102de4a69279141e285435c80b712d2054450691190e3e28444f38d770aa61bfc69485c308c211e442684bd1402449c947c105223902de50a86b924f2283c448888f217e48fc048809313624cdc05b869306a641a44cd80970c3606e411c84b30de549e650a928f138a0cd419d9278a51f2854448888f251225a41a091d713614a363c48c82a51348fc1a6927f81264cda93cc969217e26c270ace1520f548c68038ecb2457074c7ad5229a222053c4a6522782aa2532912c02512d1488635986f90dd5487e07b81469cab0ce472a511f88ca499c88f87e68fbf0e4c3ef41c5838a0d2c0e3521b84261154316520d842e16cc33f520b929a260c03489e68773165c1dc51df884a0f7c1d24c7188764b1a617c4cb055a1292613cc2f18e2309c38b86ff18591296252818b00c2137a886c8f312561c3c49443f787ee477a3fdc7fb02d90d8e886836285431c3c150400b8026002c03c5205a40a1c043868a28a40b287437b8a1aa407004c0058074a40329cc0299153015947fe08a83ff00f5163e1fc85d8805b163c016816ca3df16140b64fdf832205b21c5c34905be4c5412e8fdf0715478637e90d8a3bf165c2eb51dd86a648a2695d0930f7e1864884813d1a55474e0299254a38b0494846514d815245328ded19f090940d681a8944a36f380c1f18ff0801f00740078094a35f00c43d085ff0749106e20d845ea06f005400d80ae986318fc3259036985f30bc61887070e3a31d2618cc6d0e1231ea613cc7118621c046134c718e061c6438d8c70985f30bc61450cb88ce4a220e4c4a5031616cc203408b8116072270bc70d0dee1c2c638426789da170c1338e170d49022608e811b00a600d404441c181160702227d0cb089d46b62bf85a907ca19242e651a58b061fbc8ccc3a5232f1e843b651918bea071a597c12b165d45f62a18125214144263df9093221145e627a82d30d5145261a8914585be0e32878c2e321e144ee29381271cad07f60b981fc88b7115c22d83cf015544d602681eb02ed4496092814887a316e41e851238bea070a88fc5390a5a46da889c6930e12211a885c32d23d52fce34882cb17e54426227844d097645c2228c6f121961142881c0eb029544061f183a48c5f0bec31750ff8bee0712872c6bf21c9425e84b8282a1f3))) (q (q (ReplayFast.packedGroup 6 0x295e84d8a5885eb43bc83d884d0fca1a4c52b82f516fe212c84390ef119a14cc4244b7f9096416c87786b9119a0d4c5e0871f1b1e154c23c8ba5129a0ac252bc35314ae24fc6a089a294af43bc83d884d0fca1a4c46683531342233e27285c31e3523365db90ef06a20d4c5d88b7f119e23345da91e723c2426c52b51e78dfe2eca8f0c69320f621343f282f5176532560408c9524a943be1a9834d1321036606c90eea38f2edc0444b99976e2e621f3c69d07cd363e1a9862d06a22e0c5e08bad186a431438f8d8f09c213f48c783bf17390f6635c83d882df445c0b751a9820626aa8bbc2e5204539a637b8d189b3b45dc73481051b3945de08181011be145c604b906884bb04c435f834d02920e34185830d04ba494a288c46d0c3214428b0c5c31841452e2e1931aa28b0efc2358619238e4a5a691c34f22892f66294843122dd29be34782d314de2f6253ac32d14e912b606c84ac907b0b8c8dc47c598ca2132231c3bf08c608f430e8d230f8a20f20ffc4670bf61acc8f0861903fe20e28a4c0eb209144fe054914aa277084c108912491231a3c35988908d0b039c3ea43d18d0a0f4288ac205038144061fe8484a1f30d3c9704559805615626e0c44f1b81408e06990229c873be472181f11e4d438e15392f084bb09bc12e40dd86a60372870d0d1247e0d9222dc125266600ec09c40b188b602c21f9c43707e5165e2cb9192a1b7083496750a589be0abc65750918b5206842e692a90eb1415602b91e3031601e407790e0a08b06848224f0b8066020495c82131e163bec04a50458b520f8c0158589234a1fbc2ff92aa8eeb00bc3ba4fff809616a40d081789ffb1cd4017849b01953c6602a810f00e93c2e10792009d3f06542d4804d2559096e05a825a8e9716a40bb40cb8e96032a35ec60f0c1a1af481e40c9893600bc05a866501910bde18982f691b3082c46c4e8d806601da740c7190049395e30f91608a233a04560444b8e0213b4234851108961efc3e187e7109e15242838d288a2313b434785110a0a211a25bc781096d376606a923e9b0b41a42a18019003e2cf484f80ae813f4424075906908fe03b404f8d7d81a248fa68cc67b0d1e481a3d1c68b01be12bc3d1843b0dcd02e605c861f0fce1efc84991711a31359607187d48daf44fc36b4c578e3e154a620c0eb2459089677d822520ad30ee8a8811c97e7261c4c686ff13110fc626f83f10239160e0b38163056d15662c1910089b715640bc44d389a6131c26d84cd243a0fc42ea4bdb97b639fc0d08e0e97b705a40d68e0e82ef05dc95485ca97b31c0c34786f083e740247ad81f31e252f36299867b21c52dee36382a0969b289c37d8a1881db03b48c5408da0ea17b404681c696871c7c1c64429874210a200ec017003a02ba188c16702ca0c4258fd05b0f992c4e02b92e2962303ac0a24aed943e25b41508a2091f323e44bd824113b528564b08a13804a274a506ca0d0bb528462e389ec941f03b440d45a18b42262462b85c71875283601285a09403157c5e649f594c645924f3c16302ca08aa0f7c2f303de0a545bd49d781d2395a229c4531626187458f44538c3e186c58841418282114a4d8c12b06021d524cdc99b208a3fcc3198ff493373fdc7fe86492005260e4c191f115da3c9a4c1ce9f1d8a073c74644c981de0b9487490c909924cba4b4cfcb1d960644789494d818248fa489c4d72275223e069829304fd20163478b4318bd1a9e0068268897712ec351869f1ffd12ee80586a12001113e0d4819d1cf50ae678581911d81097694e83870dcd08ee30c844f22e507fe3df9093107a12ec37540b7870e0ae2044ca11142a02dc4028a13142209744a6823b13ae0224353834913620d2c4cd831d03fe310441391a9208d2016044823b13ae1a9c50a8a1104ba25341a489b101ca0d344b4834b13364294426878110091a9e50a8a110476275c0ff8089071a260c353899b05be26c41c78379111e25a45f98781109a4294489488f930626c44cd817303fe2844044823b13ae04c40a384cb142a0cfc5ec86f70e02284c8628a0c8d4f08ec4eb81ff01120e344c1838f04660b04508825d129a13d450785c5111e25a4098814723ba132c50a8a010dfe1a9c890846d1419223e508823b13ae07fc044838d1306283c2e282df136209744a6888f1227435c509488f94221c2c6c288272126436c50a425da1a602220ffc08921a625345ed8a1304ba2f6c5098a11111e283450785c313ce28543598a0f142207fc4d886910dea33e488c8a0113ea224629a8912911f022411d89d7129a22444478b4c97b72534044823b13ae2244447871f141a2d360a88969138b0d34842923e84bb08ec4eb8a150d66283c50881ff13620b3427a86910dea02243568c21104e0d0419f909312d2266c8b9813123ba28020ffc23b13ae02241a482df1ad6097441b830703fe03bc15d86970712080487c41ff811208ec4eb834904ba0c1c16f883703fe0a041edc72d071107fe044823b13ae07fc2af856b23ae1a320ffc94d011208ec4eb81ff0e3e359478c41ff8ce6022450983db142213d4044823b13ae0d2416f883702e2097418386f5138a44540ff8a0c938b022411d89d710570d2412e830705be20dc100838883ff284450a868f141e06dc4cd8dd9068620ac30d884d109e1f943bc86a503fe) (ReplayFast.packedGroup 6 0x2cf418e82c709c213ec48d8d191a0a24aa234c85f0172050c5e088ea84bb1f0442691448173217c05c8b190286097443a444ba14e09f4254425d869a492483f825d003e0064057801100ee1514452888d0ada1594225820b0bae218c44984830e3a0f84707444b8022006403b856d0aca062c2eb886307c21fd212ec25d0ce60e64377890304ba22942a180890cf6241212ecbb110b6022445290bf04ba14ac276894d0942416c414904710dd02e642f814301722394485814310be02e4452888d01d6454c834831d012e11a4473844b11dd11a642f8501177d02e612e88a5111a18c423488fd0d1e2dfc47d852f19e6132c27c88f10172412446544698c620e6459b84688c6315145bf8725116221f445585770aca2dfc346808904ba229433d863102aa23dc86988b291ef452442d4631911a15cc2b681e30c3e18c481d480b9016240212ec8f7114a1c040a188ef114a1c0438686f504ba24e2486c53f073a123c5b5490b82aa22d2482cbeb11551bae30c86930dd5240e0a1887491a3171c88e48c9a0fe2cf2462c49b1cd91f1637d89368287050c45242bd8dee24b20a1c2bd02861f1464d42bd82861f2415e48939126170c2e488c8912724142e288c4902f247433d8930901719ec48447c587322cdc0a182bd111a1f24458868f0d72048c1cc839d11320224276852b0e021224928911f18be21a42308887109622ac21e90870cf6205a3abcf571e62075c74b45559ea23cac0eb8e9082870af4174848f0032050c29f885f024a152653d90c509962ca218fc52f19ca21220a1c85f063e152417480210aee0af485f8269024a150c2b6856500322cf42e9818b02861d5c91f90d504ee15541c38011003201d465045558aca15b42e982e9111a0e6400880190dce1df403a924709061f142aa89191f791f162b285730c191d5e17481250a86123c53d4143857a42fc2b680190316152444681430e422ea4679872f071a0c741a9875711a1050e15e8399217e150c2a48b3d0aca15b42e98019002201d4923848322fa062c2b98627073a007c3e28143015e0e3444986db08791f165db917d0d621cbc4469125063a22643abc71d11621c0434788470e3714ac04445558ae615dc2bc856d0aca2c6c2aa8701124d152615e801f0032132c8348a5b20810c7e58c82bd90fa0af445285490eae223444f8719113213f43e2885f10de1c6c163831f10b621bc07284f522fa1ac427e8399073622c45ce91f71842213406085bd0ea61f9e8c181088f8b2e1442f4757913e3a0448688988e3b11b444f471b8a86202a2a4c87d0a9211a2377c4f9214d152615e887d0a022efc5d142bd857a0e6459b887d0f8a293459a846982aa216a15ec87d0f8a1bbc526888d0ae615dc2bc856d0aca0af4480891d1636170c31387270e3a248a15ec87d0f8a1bbc44682bd12062414236871b15821f9c8498d3d12150af63e2887d0dde1d5c4468c2d0e3614ac23485490fce424c69e8a4d09061c9c15e8932985b1f145268b35966a15dc2bc85650ae615b44938b1b111a24b431387270e3b186481946ef911a24bc494871d08da247c56087e721261bbc49b483181ca20c2405c0eb16791f1643e87c5114a227c4468bc111620c9442d86190e3229bc44047c5913e229442f887d1102053c446885b0b8611ac1df87190a720e6427f8b371162202c69e868f09121f125e0c4ff177f03ac6c24bbd976602225dacf5b1f2a073c8034bb381be12ba17bc32105ed2ec627c8cf2975f351c13e8ce6975b21bc85f885e963303ac58c4bab85260a0a58cc01f00322c6248cc91908d211b44f54ba98d721adc49c4ba5858609141bf46ef864a1bba5d1c15310bd2e8604b8e56973f03948e1907a973b41ec4da86ef8d7218643774b9b80d237d25ccc399073a10f25cbc53f025642825c2c01f003203dc84f80af20d12dfe35f8b7e86bf04ac1af4b8389f612a25bfc543026242825bec53f17d52ca6820906906a64952256c4fb09592c668a9906914b70d4c0574a598a3e146426f4a578bda4a824bacbbb0642305246ac8d50e2a31d246ad2cd186e1c3461645558dea155446a904b163224ca46ace1718fa1c5c63b48d3841619fa466c58107c61dd217ac04107c1097e5db8353133e0d4c4d2825f06a6268212fc35304be233417a90ee919b13b42738bae85eb0c7437f906d109a1f941a88353131e352c4ba425f86a6097c27e90c513462edc17a835106a60c7446689b5177e234c46a8bb10dee139c68c82cd14ad233687786b7119a0bd41a883530e1629645c28bb51752139c299867b0bf61b4441f87e51a962cb252cc2f504be23341a9831d22b2212c82d8a59129a1f3252cc70b1746224467c8baa84bf233417a825f06a60c745cd8ba1172e1bfc52c8b9f0bf614d448b867b1731296618e90ef04be0d4c5d082f517361bfc836884d0fca0d445be90c509c2352c59448cd84be0d4c88c899485eb097c1a982f522322e7217ac35305ea2edc5d942f586a6097c17a8b9d178213f486242f586a614cc5de835317862e9437c90ef0d72097c1a883530bf62e745c18cf90d2623fc5d6425f86a626941a9899f05ea0d4c37c86ff17820d4c1a882f50dfe2e0c34986f521de1ae429d88cd09ca122418e8d41218a296c265855301ca116c23c8c3504be2eb217ac35106a6263c1a982f5133d)) (q (ReplayFast.packedGroup 6 0x34540d586a316ed0b6664381a91319051e0a382d7829a093a0b8c14d1a0e0004671837502e20b5c2d992e1190e06a4593861f16890b5e68a86a3184a2e4a0b8cd0706ea18540008ce30a3a133422f88251a2a1a8c4ee41478c2a0004671851d099a051c68583851a4205c422f88251a2a06ac351898882e305340008ce30a4213440b8814521324baa0b8c1471a16053422984c3070a4484690899d0e022b320a3c615029a148428f84d1063a0c340a3817106720b5c563861915950b5e0008ce30a3a133422f8255810223620b8cac30c362baa0a6c00119c6148428f851d099a1344106820b0412117c6528d0b029a0c3412a813d15ca05c457742558002338c104820b1a16329409e800119c61244290851f04120c342498d071a160bac680826902fe05f4268820b029a133428e820d08be095455981ab11ba371468a425589a20004671820b0a4208240a68ca5041a346c2218d1102e22afc0d581a91a2a321c0bcc3fd256105c60008ce3041a346c1058ca50886344426885210412053430c8ab9035606a468a8423190d041e09e893a81ff1a844c4405187c62d42000c48d02f205c43b3874304aa343c0188051051a34040b380010646321c02580fe800306440b882551a1e00c465287fb1a36000402882891a0e041c15fc1d719f9041e268810717e6348212bcd211a2a1a8c8fd410784220e141b140ff83224ada028cd0702e2095468780310eca1e1c0c8837304ae0b6416b8cb301fa041408380ff0076014464342bd8b2a4572028c52109a2130c0288d1514e601ec0a283fd0a9e4a8a028c7670f4e1d8433182c11902121c8aa869b008e014402680770e6e32941e9905b06460e9465f83a684af0dcc15e42558ed21f8c3b387430322123401f82571a22095468a80390772321c1e98029009604140374257807e12341f984371a2a468c1da85a91a3e0f4c35085ce84ab12341dd8d17007e16a432485cd0b960f4c35091b31a3d05c62468171091a05e2000c48d000205e62c8858b1a1e0eec68b400180021db43b1848d02e33f7c0188d0f0776001646e8d068003342c1478191091a00143988761000245540bc8d150aae3f7c01880291a1e00e4643400183221234000804b1fbe47bc64385911a2a00e468740059a0e342c14784cf058213440b882bf0322148428f849109260c341348d0105d6095412b800509b50c8e019848f0926020419148df91ba335c0ea8cb891bb07740e88d1691b7130c9b248d783261e4e2d592c10f26188246ac55f0ac218a2465c48d0a5102ae00c801f0155232646a87090e021bdc61548bf89ca4372154c2a90556296245ec9e308e627a2384c8d50e121c0c37e8c729177289437e8a2691730c046424647933a08f450b46358c6a3e843238fa48c6b18d431d8f9e89bb137461740b7870a02da45bc02b23491e562c891ae8e271c643ca458d8a661c4a064c58d019122d62c491de91671c1c88548938ca630c21d4c5910751224611190e2911b179c85447758b1a1dd2317c21d0c5d16962d280b8811f023c87f486f99f602e233fc2170cfe15a495041bf93ce06fa0c1c583030521a62738e6a8f2b0b443ca48638dfe4652357c4670d5d1c4e2738d1c809f1c4c027439f873e25423f3c6f7122d1f2637f90ca8f830cbc54e43a980620ea2392c5b321f24bda38ec17f057d1bbe02b90da8dd70d7412f83648c6300fc1dd843b24be472a2ebcfb1052a3f3a0cbc1970bae413c0d881af1b8d175e0cb8dbf1dee06cc7834197832e175c0cc819b1be9175e0cb8de103423e0a0cbc197033e06746f345498a8614a4268814689f3119450244a9a4d2253a234c50100e604621f6ce771d5207e471442bd82060b5a150c6a116dd09ce2b1914284771c4c1968a9a8287050c38687011271050e15e892a8173050c05c823b1936434c481423b8f9202e20a1c87d028602e445282a11155050e0a180b90476054c44c423b817221a443e414396fa240a070c5c50482197a05cc8a508d2050c11d88b504e62394169885f22fa1ac427a888d07320e6c47787030172132c07080f711ae47dc4768329211e030430c8c21109a29bc2de87530fce239a05cc143047609cc47288a511de1c0c347885f024a02e44758469116a0b4c8be86b1111a41040a2831d012e34a442687e511da430c86588e7223223a2139c85f028602e411d88eb024a150c24780190a9108ee23480b910be150c452823b11722fac4958273217e42c446e84cb0d220b34679891b07da030415e91f887db48fc42f4273847602e442f854317d624ac4528469117213d4479910d05a609cc46e869107da13e448d84a9075d13e62a18beb12560e6425786731ab212a685c892c87db22e446e869111e60b4c886892b018247e406f891a84e741fc42f423b90be41fc42f8131121a11a4452888d0952132c8908b9719e6153c37a86b108c21c8c92090d1012e030411d88bd11be24e4498892109ea18643758489109e463c3e183bf2472242488c8914847709cc1f6823b117e357445b43ed91c2357446d423b89ea1a4416691f91246186411d889124c60efc4879119101509ce13989b5102e247445d82cd0a660fb2254c85f003e006482480af19fd11a642f854301d611a425484ff119112a642f84691aaa03ac05c8543114a0e7424788f3125a1c0c83f8e0b11ba) (ReplayFast.packedGroup 6 0x2c8e347853b0b8609741df8c6496330e0c1c28f7c96071a4416386ac95d71a3c8f590cf1a952b962e48c4295c71a847c643f391aa0fca570c3bf1409197e23585c30cbd2b361df87d504b92b2e339933c8e771c646a5873b174905b62c8816c847b08f4459832d2259197e30c865f101e1efc8499144959308f4459861b096507fe29a81fe911f0b9444742cf86ce0b3a53dc63d14f52b1e2738e6889bb134426e4ab9834246b245ac02b11692aa6019905487e314041f84a9d9812421237ec12b21c907fe37e81fe94df1bfc53749d789ae275a0a0c5410281290635f8b2e92eb29044ba48cf8e16233a54dc5851d3d29ee0fb92e488c71c642314a7980ce2f6a532c44303f21e4a188d15b0621296e5138707143d0eee11e89a4862304c41ac83110775296622c80b88baf175c7844a4d85b6182a520c32d064a2e2251ec41b08fd28ee57083a115c5279e23c90f49307029c59d49399c2a2e9249bcc0305622ff2498c35b243d1f3e3e784a0925b171c630492b8bfe17f462c492387422c0a1b6cfed06da3f2a490c23d13412476218852892372f146078bc517ee2f142358c0489e711ac27949198986405201cc0390879245e0549056906314e434882cd0b8611ac86183bf104e20c43df9258922b41f48ec490f8c0217fc631490da64e1202485c5230a4a0c2a286c5230dc10c2609186b906760c22285c50d0a152346235914a8ffb1ff45ba45b9836a06ac6d943d187a216e434c450b8a16463204cc3430132395a279c4f300d22342484c1951e0523ee7018ecb035a400247bc8e7031e064c48145558aaa23ec0e888f691f723ec76042dd833607ac12382dc920b012c2d4923c9207378c0e88dcc9203399c0e58e6491fb1afc18746bb8d7609a247dc555039a3a8a47bcf5103963e2a479d34111e639247ca48f3a4220734756445787360e7422b80b891e3324437390d507211ce64c1873911e207340ed8e9491e33a9c0ea8e868e73260c8f881dd25d9098e131873891df02143be91910dc523b604281c4917f14c445f48eb806216443fd48e99cea39dc0e68e7a91cf239c77781cb1df1239e0eb81d11dd51e462c3879091cb07ac77748e1813a4182214c4710851237646d90c491b3236408081031ba123666cd81051cc520862f38820919302148c842bb89a2133c15d43eba1ce0faa45bc5b925c11ff65b885c316a51e1e4c380891aba26323b4cabf15722af46ae8ab48e7f09fc93e8139002a30fa2b5c56b0e7d1d9e4c3847312fd0ee695e83b916451d96172807a8ec31c8c2a9430988ae116430a809706121bca397c32922251c9623c85528e2b14cc35986fd05a61a3c33d9139075d0b3e34d8a3d059d1c467a48f4b0d3a3d12167c2cf05862992384c12522b6462c6cb44b9897244ac37046e9a06a1ba40aa814f12d51ba64ec86d782a2258234dc69b148228f4527469b8d362cc41668b488d370b1451e8b388d2b115423f406b80d61dac96945158abe3262289c5990ba510ae28985150dae10aa315d1db0a9d13be277872f09c613a454c44db8e22136a2e7cdf91ba60bcc6f545cb86622b222cace011c061b246ff45579fda3edc1798f5a89b711cc82c8f208923064c6fe44878b8a40020bbc04d0b5207ac0bb4453a4ee3eca204ccbb01710fce23c84150d290eee1ac91b08383086c0e043b9965a0d0455443b5850e1b7c6ab43a7a2321c821bacd831b121a846a8436383360b72150c1b10541088e2f3859b0dbe182a110c2a704424baa0c6c5b704460632064c4d109860472028c48d099a130c2038409086e0112000c00119720a4c0648d1f06c6000465c80411a3e321c26684c320ee09dc1f08d0f1a06166468a84070d4206d40284363800232e41b190831a290d8e6598001197241dc687849b019213442618119099a130c06485bd080e321c68783e3091a040453c40c98192340c0008cb90a42147c1b1827d1a3e349497a855f0b3e09c468a8d070dca345c680830f0d421b3c5ba8c1b033e0c4c1758ce31866342c02b92e1069e062a1b1ccb30192340c0008cb9091a349497a90770b4634546878d1f09361a845b1819f19c64aec8f140c9800232e413c8d1f04ee32cc69290770b3e09ac6878d171a0e340436780c885bb16a489a42d98b0a06542d485cc85af148409c400583da307a000c00104a2001215fc76d0ec647ba12bc8c90e121c546144255898644820b8c3e3116d051e21c860e8003051c33980050002340c290851f09860e041c38d0b061a348437091211a0e1b2c248849305be09a468082eb1839051e68f80011a06148486a400599fa075c68340019a0e0afc0008ce302c6124424781471a3616dc3778c87005206a416b8367000a179c2bd857d0b26166c0b68d151a3e1d943508787020a0b720a6c5e70c55051e0a6824f02e2051c09d800119c60e14685813d04aa32920b8c1470c2a05340008ce30582147426684d10986348416c86e91a1605c412b88250e4a329422f8c87023a06a40828a3a84af130c69091211a0e0dd40a3813b1a2a16140d585a70d4618ec2e587fd0f0e095a0a3c00119c6133428e861506c6117c4128d150356051c0a6852125d6093c84c8abe86c7051c0a683a7190e06a41b143a7828e05340008ce325c216cc68a81ab06c72d7c596861d16e50b660a6800119c6348416c92e10b66))))) (q (q (q (ReplayFast.packedGroup 6 0x1e0458007005a002c38e8eca801735d46b8802d006602540659001010e0204094934d1eb600bc7fc800b08de14548b39064801716147fc8e51002635c46ba90090c7a110c0fb85e510121d3400581ab032a01e49018fcb1e26140408783ee8017169c2e683d30015032e2c986bc805f032c0168033012a02047288087269a3d6c2a28d711aea4404104802f0c1e1204800926d264e3fc437780311e2616a415f875881974c2c0168033269a23ca016d30b005901be2218792805f1af404a402d805e400447d802d1ff2380c6b88d751946003c0658405007e1674318916f079217a48958610805f00b47fc8e031ae235d42c98d9f0d7a0b6c09b8e6f020215142378095095200fc2808d87080500b67018ecb005200bc11985f90a8a35c46ba846109ba1214240860f0a2a0f4c1e386951eb601bc8008585005a185491d85e7233a39449368ff1080e138431481e3041a3c4c84881710cba4a1c932402d9c0600a41e983c71aea35c434a860f00de4004127859b24da402c3708ff10a464c9c0408095007639bc01691cd1199093e6b88d750d7a183404a82db007600fc092924708d24a8a037cd711aea164c8ce8d9f20120b6c20d8137104a39bc78981f30202012c969876b00dd00be985802e81970f944be402f91e64d34042842f00764342003c0070066093c149809520ee402c00592031fe20f4c07e80d31cde126c3ba802f0195093e1278eca87df0b846574209806635c46ba9101200206ac0ca8208855f0abc26f424fa00e00cc9a6922a84133c4c7e58057016b3c6403c83ef07f64292024d0071f2a076476540078116380c212803d0cc6420c8008209034206d4149907707c23c4c7e5900b1fe2157c396826b04ee0e4c01588d31eb63edc7378e5102ba01fc05a88cd0092001a104ce030a8a401c12783d3210640042bf803d269a02547ad80811ca20824789909103e241147f885f10c923fe22f8c03d012a04a42f88138841300f404a8013269a35c46ba829307c21b9c2af85610ac6062c0c4820921461b148b7424f807a02540408e51009212141278ff88cc7109401e934d1769156e64188ee849f156c1278ff100564a6c45a44f989f227e2212d00701163b2c21281d91f2910967658e03200e35c46ba81d31eb602142128193132d10968038ecb03a63d6c7018545084a198c7fc934d007e3fc41e980851af24024240843f0496177c0f182050402394478988d725821e543b6466387a6074c7ad80851af240240148d711aea118449c8e51009201b43a086632582265e7898201023d24e60428d79103a08142fb91bb192910962a28425090a3fe2212c4251fe2243e01f934c884b093c8038425169513767658e031ae235d447d819303523c4c7e58481090a16cc2c784dd078e137c157827314cd22f631992c28e3b167c69246958c1e4604937935724b610ba2cbc3dd074911be2cb847308dd165e4fc847513c5093e1f283df2002165c7f8412f9c063b2c47d81930b2642ec789408b825e093c045464784e239ba22ad08320010ece6b88d75176a0cc6042811e849f35c46ba9181121d063613690d0825f04bc0454141831a285a097cd711aea460438e40ed810200ec04a40eb806629ca045c3b31ae2049407591210aa6132c27b84fd208205148da8ff116621a5405481412012022c7ad80ed025e093a0f4c0bf004504be0f4899701120e844ca40eda17e097c97581f2811717d404540eb81da0ecc50b812f229a03ac4ec8647049f093c7ca418d866227da097c0eb13b2049409780a903190cc623888bc831b052418e89c7143a26cc49c8984825f0d747f68975031a2c8c5c740ed942e12047fc8a0313ed03ae1b380ed01d642fc0978c5517fe313c6288bd315021fdc2e28b58825f04948ee80eb217e28640978ff9095226cc1668b28825f04948ee90bf06ce1ccc09791251fda48ec804818d0c362e2419a8b80831b30545ef8331177504be12f8a1d0c36402422a8e51028a03d40c68f1303e207ac7ad926f1f2903ae1b380eb01db12047fc89f714061ccc63640eb81d604bc0768899112a35f2509c9bf00d225e2491c0d30dd1242e61c898887672b7459c8af30dd20ecc485814f1619242e50989dc8767242c890926b0aa228c427083b31fe22c1c51d892305a62cea491cb0b12462c5251dca3b15cd2cee19286b90bb63082485d26b0aa20ecc4854b0d92a600944a44a31a4d615441d98a3095e72b7459d8b3915e6154489084f7236a176403d9001236e168401289ec95e72bcc62b4b07961a2c5c1d08b06967b00944ff4af3a24215442c78af296772ce44b589f7004a47f259cd111167625ac59c9042967735c46ba908d2192149c019916e967300944fb4b35982206e45dc4a319fe228b451883a114552cc6838847f1ff12cbe192895e9217242c7f84b2d8a6a4362579c5db20012b7638e890f921e183c803490fa4d615448da8ff115ba27e448783a10c02311a56ec5fd15b91c7630790070e3a31bc2ff8c5295e3158c2b8860a954317d4362490b95e22bca20bcbe917de19ec5f841c5882e41d40e2890a8e3b17f43008c4e8d2f1a5c38e4a87950e2a843008a82950f17f42ff8a86965328744e38a19142e26144ce84f50b8a3952593cb270c3618645c64b279846187c5c84b2386720cfc5e4450b8d1e186459183bf0a15) (q (ReplayFast.packedGroup 6 0x7a205ac03d2311022e0458dfd035e3f0a045c1b3036237c203fc1cf1e81012606891aa808f07647fd403180ae00cc05a402d8a8e285a005c8b92601001e023930b005a002c02380071d9600c40248e030dde3c4c0ca8d7b2001012676585e700ce064c47d812f1e2616b4412905723a100c6023802d0016001c03f8e030092022c7ad86ef1e263b2c21a80c71ca2043c80085a90062465c3ac410f8bce164c2d684d308b2189a063c213049501fe7658047000e01fc78980491ff2012c014841f08763fc42c883df1fa1022e023802d0016081c987407f805a011c0058007041a16dc0a6841500924a7c0c440498116011e016800b000e401c09990010afe107c0378f5b02ba178c0878ecb008e0a4c83b900b1fe20e4c03f8e030dde3c4c2d4804880ff41dc7f881a1036a15647898fcb0f3e224413b826b0e6239bc7db855704b5011e0878ecb00de3d6c2f1841f008e380c3778f130b52092c83b8ff10526402c3778f1300de3d6c0f18f0b0422394403f87590eda031c3d081bb0e6a191c2ab4047821e3b2c20f80471e2605647fc8ab90ff21e842ac821882b301bc7ad841f086e3fc40b881f124363942023c067041a16dc0c49077008e3fc48db855900564a6a099c02d0016401c8418ecb021f48ac037c2071dfd00b6016930b005a40240038ecb021e40040378f13087210ec0188ff91fe21e9c31e83dd0ffe0b62018c585083e10e421d8ff91fe200c42cb406fa012043c80085a71d961614016800b000e107c0998f5b087210ec7fc8ff10c7a00c41ee83a50f3e1e9c3f087ff14f61734728806f11f504ce0ac802c821f3b2c01690090016001c20f859315763c4c08781f3087210ec7fc8ff102d6380c26990f50266092c4b48f0b1ca2110c4c0416b8b2200c40c9804b07be466495a41598016080498741338496094478583810461043e01680071ae235d42f690a90d0e1df2016d0090016001c20f90070bbe00b40878f5b02ba074c765803d21060a4c6929001201641dc2af857d0b4e3fc41c9813302b201247894159a00e4024800863300ae478c0c582e11f9612ec50f41339fe20e4c8039009200218cc373900b083e056478981f30266011c02680791ca23bec785925482b3478c2568aae821f401c2ef841f021e4bd4692872d20ee40042b0857d0b463c4c7f885a7103a402c0ad83931ca201340fc81330093067c7e5827704d60124737413382b618cc2d385df256a1d2c3b687f10fba19d4301410fa00e177c6b88d751d96162c042811f040a08047288f1302b2400431981950266043c7f841599d9600cc0428d711aea047c1008f130b560814728804d04063fb40f1858b0bbe107c6b78d7302ee05ac4b4842323fe3c647fc921d0c6e110c3108809100e161c3a487f102f6180c14b8299052a05641fb8ff082b305641c983a9074a1f74272867907aa1ad433341778b16177c0878ff1026610dc31b8ff8821f00c43fd402da012401c2ef8007083e380c08781771eb6057484190010afe169c83b8ff1236e00b401587df036a0a4c7e5900b04d619947db41779c06401c2ef800b000e107c3968f13210640042bf8633034200b4099cd711aea04ca087ce031d96043c0bb8f12826710dc0998ff914ca39420bbd0090326401c0e98f5b0052162c0bb87fb1ca105de0058d711aea04ce1028330821f401c0878eca805b380c0168ff0821f074c7ad8085001608046b88d75023d01be105805324aa3bec95c40499f6e1cd4332855c8017002c98580488017002c0378ff900923e540038ecb021e400432a88f31bda087c21d930f1e2639447f881e307ba2a6a087c0490016179c00385ad11e6223410f877d0d7e189c37090572099002e0378ff90092002c00384570e3a40247ca841f1ae235d476588f308763fc40188591021e40040d383dd074a3eec962410f886a1df445c85ed02ca4c3c019810f045e014c09987890d7e42a2087c59302ca4c3c02b92f7241a00cc3be8133037d01be045804982ee3fe4803810f200215fc7ca864b0092002c03782091e26066c2d48bb5043e39441b187730fc617341ee8219a0ee3fc2104c5b725c208645da406f821e05dc7fc8f95200e40043258049001640242ef8bb5010a0824789819b03da01bc72883b304360e3c47c420988ae00dc0b0805700460f842af80bf031505de08780490016001c80390011f2a192c01b841f1ae235d421b84311fe205dc5da80851bda087c77f85f31e26394410e81c706c604ac3b68bd90f420c14104827904ee402c39a8e6e84133fb47898fb7052a0adc4da4177a00e40042bf8f950c9640242ef82091e26066c5da83b30ab605dc13c8277201612bc5574177810a40247ca8f1303da40040cd8d711aea3f2c1278e51045e05dc3c988b9097610fc0e3827d14c62ebc930424f9f2a086c1c8836d168d082601b8f9500ae01d486388f8821f002c97a8048805f015c0bc400b805e4c2c005408b8872001a017d0070016380c7ca8bb501163fe40178eff1bda078c789908320021fbc9548ab8805f402483b802e8117380c003841f086e3fc401790091dfe37b40f18f1302e21152017cff10b12380c003841f210640040d9802da36e15647dd88bc8017380c00380491f2a3b2c0d28029083e10e421d8ff91fe216441ef83a511e61ea43a292d900da39440258a571e25) (ReplayFast.packedGroup 6 0x477405c80dc91cf13b4655475d979a0dcc56344418812239a062c6b90d260312184c75d01ce048c09f84410f5503160738123018a0c22482d245013a449247dc093009123a633d91f491cf0d3454e923e8623064478641bd837a0c4243bc0d510ee239630984371a8d233611988cd0c9d23860ed81cf1ea63d643508f4091af2ed40e681db1ee9234e91888d31dd2075474d48d383a207747ba476b8ed63e647cf86371f411dae3b586490c7a3e923b5c76b1f35193e65686450c9e40b2466c63f0caa409a326c6430c9a40b23c2ca791c1e1e146d748bd83aa389a259c2390c3606e48ec8339096522ee102824a916b23640d181d51b3922469808738889741dc22547a78f4e2a7a41dca7114da457c535446f967e302c60b8bfb125a3002031c0630561050623781409067315c2a8847e8f531c145ee433d8f520cf240dd0b318311cc627a87309003171c62445838b062002404c12b061920060638f7e8d6b31ec62d8c6918961ad45bb45a58b4a289a3efc7df21151ffe8d48ac68ff719ec3f347a98ff6256c19f87a8867b26ec4b9833d13491f0614380bb05010b2616a82c9136d0cde19b8ae9066e2e2419e8bc8896f48bc3e08a2685ef0b2c0b9882d067e0bdc25b884c87e30fc42ec47c18f8228923fdc3410f511fe63998b088fe31bfc25e47df81aa37ec3ef47e398222ba40128bfe8fc317142e489f9223227aa3d7c9550f5e286a3efc12d20bd1cae1a08ac68b97034480043378b962b5c19b8b808b970ccc2e546cd8dfe1caa1e4c6cd1c3d0ea61e483a88f9f09b418347c18df2287a37bc68f0dee47e233ac67515491efe54c8a33004a2a023d9c90b156d06360c683068f5f05444b847a9931e0d0c4ae47a78e662a0a3d0c68f0d661bdc33d92f3075d169659e897284cf19cc13340ab815616923cfc2df0505035e06b8117006b00dc01a82868f332c647e54795a15625923c9c61b24411dce0b3911681b3036408b8773002a49f4692856304d2425a2f1c3530bc51dd65e58a108ee7046c2808079001a00dc93e476b8c663e72382c9b50e0a2f8a3b3c8ef11e507f611a81fc8ddf12ec7e5455d898a1bba289c6ff0ab910662c58512838b10640e24759865a2b2211ec7070479144638285108b9b0b342e644698dee11a227cc6f709f1109624984248cbf1bfc32f473fa1a21cfa3a6c1a1120910ae284842a8d7b024435e474b91ce23a204ec0a90172027217bc33f15d50b0e0688f94847f08fc16141fb83721ae419082370c364764425884f21be1de417b81fb02424722310c3250c411d2630f84b325311d162fe82390cb11d064aa815513bd1cd64d180a914111cc616a91068e5717143fb471d82a625b238bcf051cfa06a46e146ef8986047c89187b28dab1c2c01245878df2161a2efc7190e161bfc61b44498f5a1ebc3df905b0891128633d8533075e20ec92b444989421122282cad10bbd128628284a08d6b171c708469581be02221f7c09522de020426890688013002400c8e8c80133a341f78009002e014c0b542c385860dfa344c993213e26a233cc53b173d19d651c80251511199e044866381823572323c4ff237118c68ad90408c430cec19c8ac48c0728544ee45df8bbe4b445e745f193c2144e28989608bbf1f042ef45e589e2458229cc5390f31178e92288e08bbf363456945cd8d2245022d4c67b0111169e87980888b2f02242c8c55b14b9162e1978b2e8b131864695880f1065161e2fd8b2c8b0b25040a7895c8afb15fc2be8a348aff053c4a8457d829e25b22aec3250d11156e66684370c2515660a789728a270cec4de44f989ce19ec29987ce89cb41f426e44dfa082132c2a744dd8a661b52269c953029e25ba25fcd991b2a06546c944ad93da01a44a94485961a24ea234c5330cf6139c686445788e6274a003c0d1000d0f564ce899f132a11b482b899883eb3f947fb81f51ea10abe01e83d4855b0ab4157445589f2285a227c43909091096093852887f73d3c732849b1eb10d7e092835e87ef0e6c1ce8a5887df004c8f641c386920d3c0e143d5810245ea1d4d2371531034606883a8879342d41d9c7170e022a8a068c0d10e0a33221d4d235143101260488048874b16cc939408b81163e347be81b51bc5091e4cf8a050c3e288a002c1ed048e001202ac05510350db68ff8f19243905760ae8e4286c706d40d08f0285b3120c7e68484859f080c1c642bf8b66144a15cc03326550a6615c8fc0852f3d047e281d31d610a563b3898483d307a46e08f0283d307a40c9844f1d6107a66d581911be106ee0dd81e91f860644761425b9d8e074c7ab41e783ce3fea127cdab1bfe074c6e941e983d206ea10fcaf501022f8404a8219807648fa0d7c1af1fe908261048ec31b5606d47584209841206a40d58dfc84133f0c0d68df083e7200416789dc83df3d3475f81d31fd107a60cf81951d61061e0c381850abe00241f041e79d86074c7a941bf9c5a074c71e41bb9e1a39ec0d58f02835f3d440e98ec0831322ec3878703145105f677c81ef1ef105de36284bf0cde0a0a0b8c9e10df2277a0b5d15b20d105760ae8e3d03ca38da0aec1e711c9056601b92fa80b702b402d872a817b02f4134414d9302252c03489e48267131c22f412fa40a2d34512410fa222154403d405b80b602b2068ca17143e1c0451140c782fa))) (q (q (ReplayFast.packedGroup 6 0x9c413e83e10b3e414437386e50dea1c7c055838507c2158458785990b3e08940338239254647f404582a1039a23840d98f6a8473440c12f8187032e26241508239130d0a861cd82a103aa41cc5718f7c85433ccc79286a11e5908961f08561161e16642cf855f02c20894881825f030e0a84075920302d50a860cb8989054223842298de285430e6c70c8e1f1bee08e41504225863a2c3c83b8365254647f493a8225032e022c0c58af508a61e9c52492de88a723841b1c1d51b9908960ac80eb228e01ec1158af5044a189a055c50f04fa036c1f0859f20a2158458786e70e3e1bd437285990abe09c406f8557003241dc0b0838912221efc8fe92751e7602ac3f181591e16451c03d823115ea42ac31340ab9e764a8c1b1818b15ea493423080ab03aa114c79c81b51e6d114e1759277036a3d0a055c08908a649dc2e29215136a0cd405544539f6606d47d643638fa20d8c22947e38b9e07546ea82eb1b9d1f4679d81d50fa20bac79c81a11dd91f462d081a11de11efe12583888e6709f42d18d25022d1c3615b907904e223d22d0d0131ebe07547f3455787b6143c06d827d07c2167c37288c90a1e09f406d83e10b3e1b94373871f0dea16641ed827101be034c06082df217e41dc1b38557063a0e141a788d50b421c343d387330f7e3cbc7bd8f8f07362cd417787d08f7f090411c8b2a8f4f493495191fd24ea11841cd824101551c363d3924d254647f493a846111c202ac2e2870c815748540558a168f4f0d9c3df87338f4e1f8c399921718d91f8e5848151189d1efe2ff87bf16b22ac40a88a448f7f09042b6808b03aa3cc43198f2c8f67075479645a18d2a143a2b6d2030129155e1f085990b3e0b7c85f907702c20e2449282b721fa478c20380c7011228fc2ab87e30f661efc3cc856d24ee0b547d740c78122031c125455786ce168441b81510aae17fc4b2483786ce1e9c41d85ff24ee2a24516833b1f7116862d085db22be17fc98f450f82724c2c0ba85a322510f6e1a482df21460f6c41b450981a2401a0adc15b06724764284850e82b7245442440118022056a0dec01103791f7e00887de8b0700442c140a180220282052c0110149178e00885e28093004402440c78022031a0b5c01102d51c2600887088973004425c4927802230ea48fc0111389245e008915a813f004404f49138022275a338c0110ce124460089084921300448a849078022365a07cc01101f1239e008906091af00448d548b1802244aa0c1c011030522ae008905e8af700442bd40238022008a452cd6f0706350a44fcd6504b910a63dc84289133040c27c48879c0618ec6fe488390021ff2440d06314fa171c52745c9900231e42e48c469003171440047fb8a661fea43ec271060d21be0e68ca687373e7c1cd8f8490bf159c441485b9b4a39d40ce8e8a902f077440b8df70322372240bc1a903263c222e8c1d10ba1202e4058edf03a23daa405c1dd03aa3a4a3fcc7f9035624223fcce7b033e3ac2188cfc306223b0a3ccc7990b8e171462247c5a0423c740cf8fd68f332b9463640478f323b0c0238f8c8f331e640eb81dd1f3d1e6676f81db1d491d9e0e68da48e1b3cb40ea8f8c8d4f3b2477381db1d551a3617d8388873b0e7439c467d8c422e5457d4631a07e27622e8c1a91bb50ee65fc83b88af302440498577802218c22b9c1a91bb915b662885ff18d915966678cd10a51155e3fc8b1c88ab1154501855708da27da2abca0313e504ce8908133106512ae46d854e893715d40b281610ace182c39c448f81a2155a204ced91db61b7c76e43f78bfa3cea1cec38511a50e6635f8cb086571e248284143a502400205cc0d11fd9008675e879903a23d2a00fcc1902de1a9c1f0401985ca423486480d30a4e00cc39f83e126164412008c0190022336444c4019803200441cc8b370a8a235a00ccbb70023328c00880210ae61594305886e8023008419581430022007c39080950ae61594010860b0aee1a3405c83990ada00645cc84770ba20e7481c901f20620fdc204891f120e126c1f18e7325c63882204c0210b86202a1fbc021102e24ba1cec5fd113d0e6e3508fa686570084455414380420cac1cd814312690e6e38687c4865700840a189288043008443e839b065612ac2a280b9114a00944438479029e442442d439b8af2217a195c02110fa15e419540ab8a56239a010c0b90af200640088ca300422e6423b886f00f2432446b40218af2328c05583f70af212ac2048ca3015602e42a0839d091e0e6c21c921926161d9c36d86df0a5204dc1c48409002215dc010867d10eb0b7c13445798956022465188a51162102443a813b122641b442687e509ce45f4358889f0af222048b091c510b60b4c676891092270c9419a8911975a21f2392c8d304fa1b9a2bcc0b90ae615b477d89170c5112ae37a84ab0af224bc48887251226249a392c725017115e62b685790aee15942b98b1b0dea3272255c011003e12aa489c70112650dee489837706f63f12489cf8f06e63e121eec3dd1c1123ee0ee8eac91af326c42f43f781720e6c21c8fd304260fda196c8d7176a3cd40ea8fa886572e8c44c415f82be2b0c5c5832f170d057e0af832b25d1057e577832d15bd056e09688fa8217056c0af810a9217037c27d8b3705ca45dc8df83990236244c8e740dd824a) (ReplayFast.packedGroup 6 0x2bd4351869f22421544888855324d6131c265847f08b62f840f383a101e64b740ea81dd1d3103ce079904d1922241c2d6841c874345ac8da824f020a254437f855d07423fba2aec9510bfe2a220f3c80b03cd0bfe39982ff0ab9112e27b844a89771bbc25d8fc30d3a3f22464d1870bb1006e00d85d8917f01ec02b8b131a6a062a452d1190c1d006e27e90c504a1003600d800d012922460d58e8303aa39d23fec7fd03aa074476847fd9d1e07747b047a1806629da199d35711210c2619985370d2641ec928830910a11cce09c803b26991c5657a91468747466c1d141bd82ca06f22f2c6ff0bc917262e487fc8df309e4399415b8df2056a1f3c0d307cd0bde37f82f68def14cc3d043058cde0c12379c1630de507ee38381fa8b131be42c4450b8dfe142a065c09101950e8604489490742251a155cddf0a7e07448b7803d1b6d046e5598b5d004a2d5a08cc3131b9503be290835f01de046408d803300f20aac50744f986321c521b4c9ab09f20da437b4899a39e02223ffc9e10be21ffa3f0c9031b4d1f6e00087db039a075469947db9a4e073c6b347d9832a370a3dbc06500450a5e14b87b71d1607747a347b783a2075475c4305860a2a821aac35521451a6e34d8cbd19ae076c663469b8d36075c0ee8d328d37359c0ec8d268b2b237c0008d6703a6331a0f9c1f30d350f262ca87b70792388a3dbc6cb0d9e38823b5c76b17851eb626383f48ed72cf4567475b81b6033c011474da5161fe43a68817034206d473c474d902e4a2c6d4819f1b451c963a6875b0e4a369a3adc1d903b636aa3a6cde91b66075c6ff4737829e2562392c1dd1bc51bce040805d00451aae35f8fdc854f02244e883a113a50a964de89e10672264a151c2a5054608a2116c2a704591a1e2d685b30451027604e816a8d0b276423989da8cef081410191248c9f17f43d74581848625b2153c2a7045514be04b84b2818b1a4c073884b018a2132209c41301110dbe297868f1c260dbc899457f8d7e20222adc5f3038d0d962ad83651f2e07347b0436583b60d922adcfe91e9a073c7c344a182620d64919449f8ed62334325864e893303446b844978872154a215c91907e90fa61a6857887af054c12343a38e4e1e8a158d0d30746006415883a321e20b8c06984c921d20d3c1c2855d01560ed439c42b185620e8e4ed83a3077b151412343a38fa2054c50b432b81521152158c019218e348c12540c58faa0ef40624247813202cc4ed8a230e06287a059c099142e02cc4ed889b1446287c29d868f0656272469e884d048e13fc3df87d10112009424484e713f244641fa90eb13d628144da83bf0d09091e4ed8a23139234f442687e50d1e254498891790b02276c51189c91a7a25440a7896d247e030444d891105a613d442787c3109a1e043a9884b20b60c948cd808907ae27e429882b1093e27ac1d184fd19f2153c2308247213e26d42e680e50e9a0422123ca0506ba091c07b917124710f5e20f87e1130d0cae059809913b6288c50f868f0a76226c50b853f02561afc86880c100760fa44b6907f122226d41ac82c7133e1f444a880e5233602242159119012227ac126870907ae08dc123862d0ce634dc195442ba1a200ec35f83ee87d304ac846857e8167026450b8a210e46276c5118a1f0f7a1a3c4a882d3143e2bb4935923f11c6022204cca170166288c25b8a210856026422289508133288450b8a1f11360264309854f01120fa44b69331123e23a44e443e98d1e19ec359916d136a35ac4e483171132128204cca17144210ac88c89eb143e1a3c359889b08c211e450283bf092e25b404c899f09320fa44e490d10182156c04489af23f10fa627a83170676356c1f4449989ea0d3c1a589b5139243b416683171149125e91f803b1222024418e825f174205aa215ca17143e1a3c44d89f9004a18044b6923f08b6247c48884cb1392097c2a783170f161184215444581a6024c1f3c1390a4e13fc8bb82e51226046a059ca1f142e1c7c862853f098604fc4e48a1701660f9c38f8cef18ae4314265853f098604fc20684e11a82288c4a8808912da12241f4440da47e116c47784390e490fa6347853b142e00940718c5f13f2213423c8ae10fa90f9e38f855113d502ce0598a16827f1a1c8c040b39192315c23090c509c2130c38f855119de350429f8a2312a2287c04489eb0d1e038c24483e7230227e44e4853107421ae4091833b01661edc3e382b10cee22fa059c53d0e3e02cc84987db027e1bcc20680970c2a04ca1f3c48901c61a3c29e84610a7e11e43438a0513920efc86686b902460cec3ea8737104e1eb43ad884d027e1bcc22287d907ce125c35183d7020212641f44497a51e1aaa1f3c49707cd232686284cb0e3e154462b8cef1a82288c4a88a1f011227ac4b6853b0d1e48fc998845b01820394166843921f60f5a43acc91159642ba41dc0d11f9520de488923e8fc70ca49214049812601223e8d1c512d91efe3ce8b3701aa1f7c4728b648f6700043d981cd0396331a3d9cd2703a232f23d4d23f0a090fee7c483fb039e23147f747a7a4f61df475047058256049c43a4557807604dc3c4916e8a1f1ea4382921288a712b44c4439b9f8a1a847fd436583aa3ca211cc2390f663e7a11cc1cd03b63daa055c0ab044b09dc28740ab8aae143c00c80df01b6)) (q (ReplayFast.packedGroup 6 0x376c71f8105027a28da15fce191ca63f6409e82bb820a24ea107c5d90a7e266c2a583d11ace358c2fe88828237045c08d86f90abe09c40b741c99ff637fc0da8fc480a301cc1c383850e3e03242a280990a7e080402885d903920a5c07081e7131224ac2dc41c995ea058c01e81751156157c09c818b04e20f6c15d80ed982645ba028c20b224a2bd42a280990a7e080427e80ed20ee00f40ba82bf00a207248b783db182503b6070896f1256143409e8fb48193478c01983e680e703b41058385070e4c2c039860f0a2a1c7c36d8abb043a083c10492a30f42047406484c522dd083e28a830523c501ce98580ed041608341c38233087210ec3d28abb00e611148f182b90a02083a222c209080a26244c3898d1302197c4be40739576083410584390f4a10ec98580ed070a0e1c119821d00e6082420284452546151438f8613013226344c4817f1b3a03043c3898a888b4324039d1e300e60ae221fd1e30837015c02443478dbe1b6c2bf8281203a155a039c073070e01c40b1831b91564232076c0ed06362aec1c38501041e0474182c30515510c6e15c831a85eb167c17a431b81da0e1c85e4305826e4232107c5150b7610e421d8400823b032408e8dd7107a135c252411b8a7e13fc45f80c91bae191c25240ed841608341008385070e08cc08d85450e3e0264500860f1576446420788bf02ae03e410785d1060a03b4256930b1b610c1621c8612841f083c4c4421da522052c07a818a841f26340bf81051c3618644c0417f948e197c52141578eea2f2c4c4411b8e42046c1e192a304020e1c05586df0db62aec8fe8379050e171407c91e30aae1744669411b84160e1489240c782c600f406340f99e8a3f0c0e8930b1d6d03b60b185f90dea0b54165895112824a440bf80ed0e3e44642078af126860e7c330880f212603e451c8a2b0cbe28ba07cc74f01f2046c553867b1529046e32f917313dd03e6546867b151503b639086df0db619c205bc0e1012244640b280b7261e1df494e843904024344884854f00f6131c26580650eb502de070844501c203b405b824b040222ec88c8165070e0244049807b023603e495f84cf09b2055c03288aa8237038488c807b02ca0244049873f026e1d6c70e8156816f092c100838501c205942bc83872232151404c871f0dea1ac42938305027202dc0608591088a176403d8a490e9a2c941408673041e21a4299898a81db0e1407081650af20e1c04891190a8a026438f86f50a7e03b410282010bb2046c27b887711ca184c03d8137086210dc3a688cb214e1ac41828673016e083c40f8fd90bfa2af2107c5db0b86418c599916d16a903b603791e5023e4974076411b870a03840b2857900de0e1c88c854501321c7c37a824b0bb222ec10080ed023604e40ab80c1060a02dc14085d90ce6223c03d8d770e9a2c943b486a9103e20a42238b1f0b91046e09581370235055e0b280910126446429f81390a522f640e291090a9e02ec03d84c709961eda076cd511aa618cc6a640e1811e02b407083870e3e183c0ab829681c302b404780ed071a44842a88553041e131c23f80e1052d03b693580ad070208cc2a28099049615442a980ed021e176423f8461063618541038625041a0d1c2ae860d0bf2183c37f859b108a42bc09c80c104da08744c692830cb6106c408905b092224dc606431b8aa6154423f843f0bb2448426380ad0496078c087838101da496c04a803b0272149422f88bb04160d1c3078a610d8e42bc382859b0c1a177418d855d8bb2151450681428637151404c83670dfe08744c69283191e16ac31188070f1a106c18d8491a4ee36f4744441b89223b0a1a3c54511a608740f340ad815a44842a9858f015a4484263838f0aa615442a2847f01c223cc942821d81321bfc2e2898c81c31574476821d0436106a056c71f0c1e1ce49a68085007e00ec3998d4721a2071c2b0857114c602b43828284815b183c39c934d00763422047c2c1011e10441c4860f0e721ccc2ae812b024e04dc1a7927c811f023c1c2871f0dea0b040078af5015a04e486888ab007e00cc3d08d4701c2046e5478b0e81c303b43078545116a1212056c08f070a03b4056854501321c7c30786f50a7e00ec9a69189012a165481e86b10236171416a81e70bb213f42a7846101c2203c849929707ce19d208dc60f083a3ed4286813d12b103b689280ed247d02b60478385001e20dc047871f0c1e151404c824b15ea0b0408d88bb0102462478580ad00761e8467c88b50bb222040f3411b811e1c7c1608af50236055e399934d010a04ac09b803f038e351c547411b811e1c7c30786f50a8a046c67c85d9141a079a08dc545011e026438f811b0bfe17f462e86191899046e125808f070a1854118871f0c1e078c2a280990dea0b041b38fb50a1a04f408d85c505aa0b2c0f381570bb22bdc3af84fd0f1e153c1a383fd0c32191c517411b8236186455f46ef9ee2400c0e88ee48abb4c0409587328a1b1ff47f4441d8bfe17f44fe43a18c1e17ac1d0408f8582083c04743a18a1a087e2cd860c841f183c890838d1066130c26380f30742117c107821e8743467410888d485ff083c5f040f38a7e148c29285570271023e160808f0aa20e342ec820303ce1a8c469408f85820bfc079400b811e002a17fd12105fe0e32079c8d3001e) (ReplayFast.packedGroup 6 0x26405d90d1027205d414981270ac60a0c0398268817709c415b89770bae17f44c540878156021c390408f811e0a0a043c3870df2035c1f340718176021c03880ab00a202f44c440cd82c24a8c01e85e2817b0a2483b82cd0e4225445288a53175e17f452487fb051e0a2c78040bb810e0e1c37c80d30505023e05e80d8810f01c4144827102ea158c868922304d101c60288385070e01c44bb807380a20e1c1c280ab02c208cc1bc82710e1a0f6c01e83e1120a1584951854513122c3c0bb8099131a04e429088ab22de260c88c817f00f622d2038c2b712ed01860438eb9032a3c22026c07300c2023c102820702ca0e141c382330dea024c892804d00e2019c05d85d900f231fc16c898912fa13c44c389811796266c3d881dd1dad02ee05b92a280e301340398205070a44940308093010a023c0b28051070e01c4028807302ca08140428061012605ec0478387070a449402680cd1156235c05d80c7035f4644294417b89a2133424987b68177024c0428165038a02ec011807180e2019626384cb00c903362628070818f2de43904071924e4a8a026c061011e01cc102820700a2078c1c28387009a01c43fc831108460a62038c387070a078c0288073040e08140478061009a449403880c703ba3f5c7848423032a2f1a063ceb51d763ae47598e2b084604f4063863312d901c61c3838503c601440398207040a023c030804d00e207740d58191178e108c78e4071870e0e140f1805100e6081c102808f00c201340498165019a2c3c21081af041e01240bd8c7f00e2067c2418e7e835f4494043817b1d9e38c477091fd00f604f416a90ab145e18644ab40cda24a0334043817b23fa01d416a82cb204a25020bdc04918fe01c424185d91dad0336869820e809b02140b281e90e9a205c2ec8421161e013410780b780e20122026d125009a331475a8cc31d723acc71584310bfa04f45bc8970809b0ba4892809306ce013438b8e7f196a368c65b8e831c4a04f41fc8431020a17f44938b79146d01360ce8dad1b6a364c09e828f0b5601340bd8791068901860398051070a0e1c030934d26e600ec3a685d9084237ec58788450e7901860478073070a0e1c102934d0f420182047c073011e02dc4c4408f8a8a026438f8073040e01441c3808f1192266c3c287c526e607742fe911910023b5a047c051070e01cc066874d0a96151404c871f040a05941c28233011e2f1c188803303ba17f404280b702d63b3c718813d164103362ec842122321ccc0958b0e818f2f1c18881dd1d6d023e0b285bd0b8e17143a6808526e600cc88c83f502d6176c2e48c4b0b1230f2043c19f03563a0c3198e8480e701441c28387052e06bc0d480730a8a1c7c04c808f010e03247858423020e31040f3813d0b8a067c0d58b210bfa3a0a043c3870a8a02640438296811f151404c8387052e01440df80879312023c88c85d9018d01ce0d78051070a0e1c03980cd010e01840dfc297019201ec1fe81e70ff2067c4484087870e0e1402881af00e6033408381a9027a0a5c62081c903de07540ee8e75051e06fc043819f041908260cf81ab1d0507be1c38051052e06bc0e486f500e610dc1c280cd020e06a409e8c4112da08cc11886150cba20643f681ef010e019c3da880f212610c459b9177009201c4241820915fe171c106c42303cd08265608b1715fa1fac27585c70a0e0faa0f7cab7166e2b0455a41c9870e0e140288073019a310408381a9027a0a5c0f78ec503923c3a0f7c051070a0e1c0f78e7b051e06fc0f487f908460c420f7c1d31dde07260c8828f037f132455541a98ffa07ba083cfb5037e077408340cd81023c2c06481a90f42045c06691771212028482e84828193032414b41a9a54621842bc4073870e0a5c028848100e6462478580a90f424a8c064c1e9010f205c08e885b033a0754741407395ea0e1c14b8051070a449403992a3228e06a40f481d503ba216a039c3870f422bd4007831a80a30e1c100820d041601cc02880c9039208243d08095010e4c9c4868455035f06bc10e81d503ba3a4210ecf6703a23b62104c0ab00a21c820e4c0c900a201cc1058385070e0824892820f0156107405587af2546056457a81752106157c0e4818b062e0f6c93a420981920144039820b04020e141c38297041e478c89292a3035217fc8fe82d5129106a628681a9041207442b941a9849e06a4762420fa24a0f0a064c0510192046e0558720819301cc105820102c60e141c3829701921ff408d81e7041e041c09e821d087e047210ec1b50439083e100820b03a207740d58e41027a083c6ee821d820a24f46208958841f058c21f411b84020e1403980c90ffa0e1c14b8051041616cc08d821d23c64a8c10481d103ba15ca104c107027a0aec08ecda503aa36ca083c8bd1f6903261c3820100e60a5c028820b070a03240f385b3043a046c8f192a3049e06a40828ebf020e38b208dc5b3040201cc2ca83870236375c08e84c509960fc208dc163083503261c3807300a2082c1068163070a16f4064804900e20b644cd82b10e4103268f1820900c34494951405180e608042a2809900a244642ec8061018f055c0f3406180a244642ec820d081e0e1c1c280730e3e03242a280990416080408d912502ea031c2af85630316018410781570b420afc2fe81d51e8a)))) (q (q (q (ReplayFast.packedGroup 6 0x1ebc1fb9274819b18b406680d7067a3faa06bc62d01ae39347f281f501f1033631680cd01ae036c0e88e2f1d9a07dc07cc13d25cd036e19e8f5c81af11b423a83d50c36282a066c0cd03a20cf47b140cd867a3b4a064c479081e184c1f940c3a2ee012205bcad90f5d02a646a919c814f44942bc918880c338646fe81d51bb5014641b9274809b2bd446b401f803e092a01ac46108aa414c0a0401f803e11841c28035014e0134028871f01762824233846b13fa44644f7405180a20e1400f8461006a029c22a8061112a15e2030c46d111215e2028c385003e014401a404d870a007c2308035014e013422a8061113615e2030c04d0d8e0e1400f80350bfa0182053c0a923ba052c292880c80c3449433b80a908aa15e40b38c0910e2217c79d405182761f4444d820f0af20caa026c035003e11841c284de806b00d405d871f003e118402685ff0bfa27f488c89ef0a9e11ac2638a0913ce084c835404d809a00d405d871f003e11840288385070e1bd40308971014e035c8848954814f1c7c37a8387070a014400f8461017601845128a290d1e184c04484e70b8a08cc3f886ad139a20bc40a86590c2a1864504840f01c2183c1ed8fcf068226e2030c613011214cc03080a70b8a19ec37b84b51052416c84387cd1092030486889ce814f153c27e84ff0bb212b43ba807b1be90186030854f09fe41e4164895280c3184c04485330b8a139c33d82d517da44244ab404d803e118401a861301761c7c4c4898b131a25643c380c3011217f429987e701821bdc1a0810312ee34d449e4035803e0e1c01a92a322ee0a5405b897d130e11d44c240358236007c0288385070e00d4390804d05620f0a026c061009a029c5e385d901b6033407c813d019211cc4b540619176018207cc46120a60334063c13d018d036e78b8ed103223f3a066ce4b1c66064471c40c792ce11b44b540a7809a18dc2ff80a7018e03247428ee11da63b1c0ce84270bb207546da8e9726e63c2c05b8e3523fa04f416a893a8193081c10981a903ce041c2d685d9084204f43ca8626818f074c0ee81911e22081c77740a7852e029c10381dd1f8d029e14b82071d75018678580c8809b1924030820704120a5a01ac035009a0e1c02cc0590f3a05a2038c3cf014e116202cc90b13e9013601a83870dbe034c1434035806a4b1c01a85d90b26007c2308051070a0e1c855804d0dbe1b6c3028dc51af609cc8fe85b100b201c41bc8287019e306406d90790d2e060c20184d1025210ca038c12b086a10ec46d840280b3480c1ff92a7046210bc86891d701f60de490e805925fe3524654813d0886259a02cccdb1aa6064467b404d911a42a42f685e9046220248a78176806b007c0288385070e33541e1846123fa1714945920300f6013439086df0c0e181401a812b0d5610ec26184cd080100d636f842f0f820a041438035068e09840c1404d8c1e12a442282d5085e03e200fc051070a0e1c02680ff00e24c2c00f85670b36016438f8607106e47f495183c30b8a4a2c901803501290166026801f0b3a159c985807101fe01441c283870c1e15e406687af254633540dd831724ea434421a843901221d6c3c2805900f6100426180c6819b007c026860f0b364c2c03880ff0bf201441c382330dea02ec05e83b700f603340ab928a819b26344c4868f1aee2f2c33088130fca030c352401f870a0334026817f0c1617a44048051026a08c43078af1261603fc1c384391e1605dc309854f13ea41e400f417f819a05fc026930b00e203fc0288385070e1c7c36f857f0ee624148fe92a3078649d42e280f925060c440c88ecf05da3a4a066c04d00e203fc1c282050cee17b46c8860b0e3e1b6c8fe820f25461df421c85c5019a43420bfc04d26160e1c01d80930c1e1b7c1434071809a164c0ba807082ef217c307857925461ebc93a831703d101c6026807102ee01341c283870dbe371496385af0122024c1bc8583068e0a1a0bbc04d0bb201cc2c985bd01fe17e402882330dea19dc2f681771b2242a436f86db075a37142778c710efa10d421c85b1025643448eb88db0aca4a8c1e191fd0806482407d8379223648740c88cf082ef02ac12c40ff809a03fc307843922121c820b4c0d31aad03fe1c284c9003103366bf8d810aad02f638f88a4810f351407f8d6c80e71c7c038ca011b8901360268087009a01c41bc907700a20e141c386f500e600f41f085990b461f1405e80bb019a1484293813722de107c88c807b0346055c73890191ffa40ba066c03d07c216642b185610abe0de4055829d019902f60b0803d120a08cc05e40cd870e01441c282b70176152c34c80cd1b063f6478f819d1c32036602a8074819b03345ec86c5060e4d3488c8156819b35440cf8cf4817b02ac1e187af019a198440887770179033606683c2817b05a40ef81e1036e0c5c05e9274819b17148fe40bd90fa4342039c385009a02ac0b080bd0af201cc32783c280e70e1c1c2804d015601c405e81610af201cc1499083019a02ec2fe895501af0b5451240cd9f863f6c0ea86cf1e8a1ebc1029119103e01ec5828b9b146d02f60558387150e033420e80bc819b05842f18677008200dc45a4073815605841c2857900e617f405ec3c30177151404c40738f5e44642e44071809a0e1c1c28051015601c404380cd0a8a) (ReplayFast.packedGroup 6 0xc740a286b90c36025c2f2845110fe33e444540a9912e0e4c2458395015221b485f88a310ba14f444e80cb11521c7c6a08c5719de154442c84611aee22bc43f80e30d1e170c26040cb912e228c44e80a910da42fc42e86d5110a22bc451911910fe13c444e870b217e217429e885509160e5434780cb10b2038c3ea884d04ba45d45ad888a81971efc3338d34815322bc44b88a301520224273889d0d22122c1ca853b0dfe032c42e80e7004a43b43e988851152209c88c8d4110fe33b442c40cb9146227437f80a90112139c42a848b072a247c54b88730cf22162054c8a310aa122c1ca8cef0f7e22a445784b710b213d4876867910ba247c439408785ae0bd4043827105ad021e04385210a3e0c3c18582031495021e0658001020609f408981d5008202a46a290831ac6046c13e8086823706d40cf8c8d057233aa089c0a92106147c37280cb0002123469f83751ace36241778c1b06321b2c20b801f1b15040e0548baa819700f40b0872d010a2c3c88a85611a4a05ea054c5211a9d010683b82d7008202a426684c32106101c069856c81530b5c84184c3015209dc065816104e2034c28f827d0dca040c089847d099a1344203832320d219ac374411384a2292c083c01f059d040e054847d02c2148428f84cd09a2130c3ed830f2106101c1918251003e41a405b8498819710e4054c4cd0986100c97a8400812b05f4793407d91e6155432892848043008403e8381070e4c2c05480950986147428f8521224215243998139000e2024000803b04da07448c48cc11996327c179813d12bd02a61bc807c812b183c03e8107007602540659189269a155c0108381001e24440608af501520e1c98586bf04da040c07085510aa649ac888846105be14544c4818b095a12fc23786b50b9e044c6d681d11ba9044e09e833515b5040e08385570d7e00ec04a80cb026e0b6c306859d01a2008403e838700764d349858143004201f41c0800f122202a408180bd0226467a083c07d00420e1c307924f0b36467409c85250dba43443be80a9261614541258dc5020e151407085510266444404c820b131212b46478887055618ec6d881d11bb5041e010807d070e493c28a8dc5027229843828af5001e22ac01f852521a248fc010807d01520e1c003824b0b3646743be83812616040c8cf84050a02243493a92a3017a082c2484103804201f40548387000e14543be8af52616050422781031ed2074476e410390461e1416f818a81530084172871480fb02a4010807d02221c5203ec0a9026e01f43998021070602a498580cd001e244203ec0a9026e008486a826d05be4c2c1c784d506fa1ecc16d88f3020e001c01d8af52312208c081811b0b2601f457b86110e9608ac47b8a4103320fb4375411b82064a143fa81b3035a06147438e9d1d560d2c177869d1395041e010930b05be041c1c784d5015a14549638af5250a062c6dd8988820f1c7c30741038fc2075c08340a9815203ce868877c8163337c0eb8d38815300841728715001a183c058802126161ecc17280a90dbe1b7491f868b01e623cc8fe83b3129d03ce05685510aa603cc46e8a7d150a2a4c23088748163008416f930b050a040c91f80b1085a1aec3704103850a0b7c30490d104d102a69858035820602a401a8101020f1d9c6d341038206041c0808900820f240c0e58dd28207397c0808daa8153075c0e88e60806b39740e68e5a8043041c3b9860f0a2a02a42cf803d1162008409c8521023500860a580a9020e183c3b985150b3e29842bd80210822135409b80350a82322c22a81351ac100d60a580a9020e183c3b985150b3e22c409b8a610af617ac8ce803d0042104426a85290bd646244868035026a357a054c02102961354307810706fa1ecc1c886db0206155c91f40218296183c08383850ee6145437088b10b3e42b40108351103500860a5860f020e0e148578139007646243b985150dc222c42cf8593074208cc26a8169015204cc01a890d211a47f4068814300421a848154169870a42b41a7881a82970e24094c01f0719041e08386df02520e4209ac13505b634bc0e68d12826b00040e68d2c8253041c0948139024e149429090d1247e0de436f838d09aa166c8ce86dd0ce617e457a916f05fe00f43d0803302662434003803524ea49f4691813503a206e49898408826b3da446c83a882530de408386df071a13542cd919d0dba00ec09b827d043e17ac16d88dd093200040e89189006a243466741078b3618248ae859b0c2217a42f68a63091a2edc08380cd007a04e408dc51b22dd041e2cd861114c617a42f5930b12162edc14d88cb025649ac05b800681f3235409a40cd803e03e408186df0c1e10e42aa843b22ca17a450082230f660df42ab810713ea351c6f9904d250a03341e141078dbe183c21d8b8313e9033632a863d0199040e00f80b101f21ecc1be8389050e155c29386db01fe304c17e8280819b1d5c0668f9081ff0b6c526860d0db61e22066c1d11d5102f68fe83c30b8a4a8a058c383003e1ecc1be80f905ca0b7c05e91fd07864a8c12085c51d424a142c98dc50bb24b1c6bd86bd0d0e280477d8439086a1bf419b80b1019902f607c801f017602f40398157250903ee16080891312263437b898a81f3007c39c40db8bb64c844408151169e1e645b440d78786)) (q (ReplayFast.packedGroup 6 0x6846d6418584b61bba0c1c75b00ca44820bfd1110aa2114a0bec8ed071d01861e485c900c105ee25d815b03aa1c447b6869f1edd05a624b802082b7056c7f18fe10d3a3f620adc15b20721a84818415b8d461a7c817413f9426250a090c5f30bce1ce207cc14f01bb255c06e815b1275037607c8121128a04a44aa813f062e250c1a5885707d203744a4814b0112180416086f712a5056e07c8121128a04a44aa813f062e250c1a5814b105647cc160894101121cac4a9413f8252255409f85fd12a104fe0908945020603e4094895510ae04fc41c909302b6250c83d8941069e052c160895318be11a449d80dd0111056e09f815b129603e409089451072424c09489550d66040c415913f1282422449d415b827e20e4849812912aa254c8b98950827f04a44aa86b30206427486c86d3027e253a090c12912aa2544090894102d224ec5bd8952827f14cc2d341218252255436c884f102a0484089894f12a20d9c09f894b0c321d84230804e827f0d9c23c87608243040c09489550226253c4a886b301f2252429a85fb024243448f9803b0112443c1aa89410d261b6447f884b129610a467c8946824304a44aa8943062a04a44aa81030226253c4a889490b0e07fc4a58cf9128e210440a83670ec211842fd93190cc2171c49e40f982422514094895512ae2544460893f0c360c6412685fd1f2203e47c7412192ae040c49f812912aa215c090894f12a61a3c4a8861b02b61e4c4a1884f123e205424287452232418a090c12112a6255c49f812912aa04ac8e78089027e24ec1a18bd1135504fe090812b025225548e7808912a6255c49f90bf069a25040a5833f05822b1a090c95712a61a3c09489550d66040c49f894306720c5c8b4878b109604848e7908709ba0222094c957024705ec4a28123128604a41a5814b02f610b44a2412992a224f40bd89450246250c4a9893f05ee475c4a0412392a204fc0bd8945025224ec19d895309da45a4425884d21be1f94094893b02460cec35c8103015624f46a585c51282201425e867305820a0412982f9036e06e40668d23127d04fe0bd8945025224ec081894f0a7e1c7c6778c570aa244844a98485128e35dc2618479027e25444a589430b86197c25e8233058210420bdc1291276054c0be412982fe250c2208945025205ea0bfc10305d205fc4a7817b128a431438f8c57099610320bfc10310ae04a44a2923f106e097c01d817f004202440b5852f12a105fe0818129128a215c41b82e906a64c04055839c82fb05ec49d8103129e02cc4a984852232251c2e184f102fa250c25e82d1127905f64a7817b0206121488c894712a602cc09586bf0856090c32f894a82f7040c4a780b30a7e215c91f8169122200ec4a0895309620b1c0bd89430d7e0d6449f882d109a1f94861894722320fba0bdc103016605a44a08953058e144a0b4c0f7213e41fc49f81fb128504a6092889912a6044c4aa8125027203041b38545025219cc0b481770626250a0b4c11312aa049409c80c112a604a4339854502d2254c1b38d3d128605de39390ac82d3049409c84ed02d22504163885712220c74081884d10a2214c3f287ed0f362c0c560837f0caa25420b4c1250272033c42b803b01ee41a404b80a5129614444a841298ede406c3e382c72126250469e907f1285044e0a98113127604944a991cf01121d7433d836b06dd044e094811322a6469c6ec831d01121d7445080d3017e04f617080810f42045c099c0530045044e094815312de044c898875d011104a60a983670a8a040c8e2895d0d261b6442687e5208613b41638d59075e104a08dc0551155044e2c5832f0efe19cc18c836f12dd040e0548c2701cf151412380a90e0e1bfc4ee40cb8dfe0262054c4b701521bd4068854518ae091c37f8953019611e450386190dea03442a889ed18ae151412380cb08f2281c677808908720efc62b8461224213843738c910ce604e4060844909e62622065c55113da315c2308cef011200844fd86e70bfe19cc8b140a98dea444406840199146044c43d88af0206032c054853709160e5c38080e7011214ac00c82e3023621cc1a481292181046e09186b90a2e317a00cc11310f602a4457870109da040c065848b072a21b487680191151039e457868f01521c04276811310f6040c065853709160e54878886d01ce1eac428883520f621ca089c0cb02a602a2081c0cb0152054442c40cb820621ec05480cb238a2172081c85d1146040c42a825f106d040e05484ed115e1c04054848b072a42fc4368a9710b2039433c810310e6110445441038a6e1a4c19f86fb2382455a065c15510b102a6451811310b213d4054887b019622a4387839302661a44436811b011214cc33d849d0f9620fc376887320fe040a099c0a910f6044c42c82d3019622a438783930b1a022408dc11b176e217208dc0a910f6032c5bd88a88227032c05487bd112d032e054887b112e0e541cb80cb10da0b1c4578329113a044c42c910908c2434c43986b910c61794445847b10fd044e054887b115e2274381853b019621b434882c709160e5407284f50cf21f5c3ea88730f0621343f188b304a6219c0a784a110b9040e0a7885c819722bc44b80cb21d62162065c897015221ec44e868f0e060e541cb82d3029e217483f909f0ea203dc092887310ce) (ReplayFast.packedGroup 6 0x1cc8c380991402189c07d807b04823f545fa81571c8a3e847cc819d1bcd05460ba856121a22c3a098c0910eb50156006826b001a09c400f8389056a0d2469a800d008a02ec29f808d02ce007c01e9301009a1f6c88c91370262152c06e8055116901160229119049104c6316849f25ea4c0445a80dc811b4c2c006c01f02620544046800d04de0e22006c01f010a04c433682fb042a0704317833319d20032046c01f02620544046869b14d202143368093023e09d409c870525fa1cfa046c66d0dbe166c046915d0271054609880cd04ea48fa098c167003e04c4010815106fa03343d981250f1215e4337838302e1054609885ed003e1df4132815102bd05c61a683511831057e1c482fb03863062046c5270a361484181808c828b05145eb41318262007c0a88738801b0034134415184da434409c8b0f0ae21c120a2c6a703ba07647c94131803e1ce4346801f0e720ccc587857125fa3062096c10501b9015602a8076823726940dc89ce822f00ac1f1804b1bca3ffa07ac13106b2098c0de830c81df014c02b82270ab608ba071c0e314b6018c0b840e38e321bfc4f040d582be19f419086210ed5027e8468125025643ac282835f04a2027c3de88f9044a1e9a04fd023013d03161218010814b0914008409f81a613fc29f8139257644f408b87a1023500560b081650e71004e0cf818a8023004c00880630f79004e00a80a50025005643c86e9002a02240a2908b01ea1f7c06a8b3709f617c428d83b1087603bc0ba825124f5005603189dd039627844ef82030d6643444de85f120da0c5c27240138022376404489dd0026027a008c011024a005444c401193ba2584008854502a2074a00ac06301ba27744ef80c5002a1ffa062c9df13ba278491f866313b5027e101923e80c721e40718063013e031404480f58f3a2cdc3ef8b6480c7038c4ee801100c6274467c89d502ee03d2031c8790396038c4e989dd002215140e98837063a48fc06089db13c21a3c1e9847107460224153853100c5038e36389dd01c6027c06284a681c7276c0e589e110f20374008911913a2170c0a88961024a024c048816b122e025c07189bd0fee12cc34440e3a23227444ed81cb13c241fc35f9049135210ac593883113a9027e4ed89dd13c221e404f80e313b21c9c0fb804901a64344096924f0be2099c4e840e3a2121184071409f90f2274c0fa854502ee44240e989d508f6027a0fac9dd13c21a3c0e589d90d0a07dc29684ed03ea2582052d07f014907de1ab80a483eb49440ff417793b615144e981cb0c06278407b907f213e41a415289dd012e1f220a8d11913ba165c09d854503a644644e889db13c21a3c0a887e5119e277c0bb84ff21d2004a0bbc9e10d1e072c06e873112f5054629f81cb13c2213412e8c5f13aa26f420a83f508f2130c5bc8760828b20d437440e389fe0fd488c89d50a162742008c9e1184e00444ec89db01ba1c9c0718145014a1b5a0a2c01101eb0e8c009808881c71a3c4ec80dd10f242b433986e920fe26a416690471912209c4e99093105a264c1ac8578802b03744b080e313c21a3c274853b0912276c37481510256074c09c9119018227446ae89df0d7e10ac56689d4802703144d48879040e25840928139007605dc07a8013002a0514384809d03ed05de1038961024a04e406089dd01ba0b3427389e104122764295901b0ce605dc0fa89da8413081c4b08879106e0c744ee80dd059a278434981cb13b608244de86b90bca274488c8cf913a627542ff853111fd08260928139007621e42a186bf120e02441f7420793ba037416680e509ce278434981cb027605441a089d903a644644ed89d10b86179429c87f10d6227544de812b085503164ee84e71352072c24a848910f2434c10389bd238a258402486030e360312103c9dd1352072c4f090d3137a41ec42687e501a604b44e88be712f507fe86989bc818b278435c81cb066a1a4c423846120f614dc18480c513a907d64ec89bd10f227840e586b902a2258441b81f5014a086418e89a906ba1a4c04e88470122115a0fec31d106d07de04b89d5135227840e58993067e187c34986f1109e1de40fe897a814b07d44de812510f2427c07b89e103960a944c981450d72025c10c80a513aa06e43a4823512f507d609280cf027100460ff80d303fe276c0fb81f513a626f412b89df13b213b443c80110c620c7a0ffc1ff040703044ed81f7137a095c4ef86950d6e17f455641f793b6277c8f98089040603040fb4203a1a607fe91f86e883ef35744f041f593be26f40fa87bd13b213b418b84da83eb277c29a85fb0e1626f435b80dd09ea07d44ec868524ca1fa43dc90870da219cc33d808901be3abc25741f593be17ec20f870b137a151430191c70d6e253455641ef827246fc45540ed82ea00f407641858dde06140ea81dd1d2d07a620c92f90be1078635f919083bf251c0aa89e880d301a44f8411d849e04740ee81d11bb901a6034898c83af380c0ee8e2083a7180c0e5c10313c1072624c8cdf03ba362a0ddc275026e0c2a0dbc9dd063228920dac437121d02e676a80b903ba405a0d4d233040623f20d1c155022506860d08ef30326376a0d0c1ad032a36e20cfc19f1e2a064c704419f835a1f62034c06901b9062e0c58ece833b110c0a64191930a054c4ac418b9cfa))) (q (q (ReplayFast.packedGroup 6 0x18142f48073010e00f429f854f098645ba045c1370955021e04385e70bd601cc3158605230e41c2043c605004217b4043407380e617ac30280210bce46ec2f6856102ea1154043c2510aa901ce30280210bd22b540a08073007a021c6af916e810f01cc01e86050bd2008456a8141010e14848b740878bda0b6c043813480e718142f485eb004217b456a814100e6022c09b80e116d9022e3028021184e01cc30285e90bd6158401085ed15aa10940a0857100d21b7c04580ff01c315940e8800081170a1c1428125025609a417086e880e718142f485eb0ac2008456a8425028215c42b480d11ff2357c36f82db16f22db41428125050e09a42ea82e101b63fca034cedd1ff207447b4402582f6056c35181d50e21003e096802500d2003c0bf80e12106022c13b807280d300940968067219215142a6809900d205fc2ec80cb090d04b603390c9025a009603390c9004a15340348545013244842a9926b099613840bf84792416032c244813120d242c48208097027e12cc12f41318d1e14ec06e897d029a25641df889e804b019c864854522421544265817f00d225fc22d80cb004a2562096c545025a003c010817f01c205d484180ab16ce01cc04c85a304ee10740ad412d810644842a2809904821534034806702fe176406585c51f4640c40ee81d524e23b8c7b7809101261cb445d818300ca235a045c06701160944149801f000e12ec0bf40f387020a02078c69d0d962892077c26d081503b6096811c81bf1d0450d40d9922e33fa06bc5fd206103360198081026502ee31a86530c9902b60569033206218e47d140ad91263ea4319864b1f5501fe2cd807e812b03840bf810f0239020e006816880ff17b43054073807a0132009c16300e6004c461407380e6381c80683e3202101ce0398e0507ca403a039c3df07b9016e83a81ae80ab44641cf8011029e15642c0857d09a6011e4b1865f12cd003600f8073002a0154023808500664dcc02d800d14d21a6c0e2811f0bc601fc1c4808300ea01ec077911902562de45f290d501ae0512041c3890222030c86880ee80ff007c039804700aa016c34d937314d200340e2838311da17d403f4047803e011c02a805b001a01cc0428083002a0d4c41b40838666419c92540478106011c29390d5015a0154039801f00b60214006804703c2149c3928145050a00ec9a691cf01ae02ec88c85d9012a114a056c01f01060e0c66e404781060e0c00f8cdd00e6016c00f80830e4a015405692a300e6015402d801f0e4a020c05680cd008e0f0a066c05500b6020c1c18085001a0332056c383003e021400680bb015a011c066c40b038d011e12081210842011c0d68ea70c663aa2056c0bb0e3e0e0c00f800d1312102c0568b0f074e108404acbcb008d020e00f807300b601541c488ed0bea17dc00f869b14d2003403fcb6d04fd016e02d827702a2015202dc01f0712015498288ec80ab007c039873900b60e2402a835306a2097c0668083234e061c03f4083803e01cc04180b50e71020e066801f00b60e2402a80730e7200f400a8091247e05ac54b813104be017403fc01f00fe025406e8083039a07947874095812a037203fc07f01be037203fc1db039e01fc3cb80dc819b01540928073003e1ce400a80cd162202d40298048819b007c039873902b201cc00f873925ea016c1c48055069a097c1a88353007a005406680f102d6057404880ed03b6075406c8e3b1dd607e4798801f0e7215ac1348f23051a26d491f85ff04fa03cc5ea40ed803e016c1c4805504be057403980ed039a39040f58ef481db015400f8073002a016c1c4825f0e723cbc77e81f11c8e033605a8053026248fa041cf47020a377202ac01f00b6015403980cd0105037e00f80d9020a0d8c6f140d9803e01fc0ea8f24819b007c03987390df201cc06691292119033602a8720811b03340464083810647f2047c17501a61be42b1808e80ff3f1403f8b1881af1ebc2d491fc81071ce40ba90830b4603ca02dc055003e01cc39c838302ea168c02d9129024a04ac04182e501ad016e00f80731a9e1ce202ac073003e1ce402a827700e6007c39c805504fa09c402d856302dd02566f481051f09016e00f807300aa1ce402d827104fa05ba02dc073003e1ce41c4803d00aa04dc05d871f0a7e1f6c2af8599211a016c1a58c1301da10ac5ec9065093d016e039801f0e72015413e859901e626242af813701761c7c29f803d0fb6235424f854b17b2304c8608699030e03640cb4055803e01cc39c803d002a434409c804d024e037c02d808307120154134856302e901561a78054810705d42b1870480b704e42928073003e1ce401e8015009a037c022843d0a9644dc88c8083247e434405d853f0fb6057c1c18175210609e41b2855f0ac2158c3cf86270d320ee4252805b0482089c04a81570471057e5d5873881f73e3c7fd863f200503ce15080cd11c221bc1cd40df8c2610dc5d7408da0e602347d340cda0e6076c0e68f72811b07547994073811a03340928543004201cc00f87210c0e03fc98587b2819b01cc066408d80e6008421c801f0a7e1c7c24d854f09860234066d30b01990236010812507d21e246098a4c80e703cc3be84d5011a008400f8389026e2d840b2930b0bda4c3c0428439086a17e466e82df0eb6037c03887210a8a) (ReplayFast.packedGroup 6 0xdb402b4051817a4a8c93a805124ee172c00b81631d12451c6de405180a202f493b85cb1d12074479c405780460b94006842d192204942938439215e09bc04180930496049c04886051bde12e40c08525115601c402b8381000e0f042d6806300cb03440344063a4ea0f0c02ec05d05d60bbc7b186411ec9017674481d11e7e190479e405787020b9400687650bb2001c01a891b01b61244951403580d21e144114031803e42b435f812b0061008e0118727006901560a989c6806b008c613825111e5008e011849700b9008e02e86db004600a691f8439086a022a011c0290046093401f8555013e0152011c05d0db610e421a84ab00ba008c36d86df053614842ab8287050a027c12882a305cd008e014805d0c0a189c2da85ad0ade1b6c14d84350876109401a80e10536017421a86db084a10e430286270b6e15bc81e809f0126008c88c854f00f6019201acc93019a035401a92848053017436d86050536105423c840f00520934410862901aa4a142b783cd00ae10ec21280cd006b00d40964029882a017436d86df053610943d6906b1926035401480930141011e06e84d30ab2053c023405d84a21ce202bc415216d0006043800080a70244049809c807f10e439c40338e72007c3714031901223f41a5834904ea4382017d24502c61bcc473402982ce0a12013c2110c5900560588498801305544c24005805e00148018015001208447c78027005215141238bf3200e1c7c0624009802a009c6b38d69001200bc031871f0016401c6418f550206046a017c02b096e401a015c00d0e4500261b38009143e24841268f8e8013009c1b3809f01ba151416982470012053c4b9895b0d1e08f2004c005200618b446a80270a8a091c1b3809f01ba0b4c0148d671ad204942f7862919f216b42db80c9232600247fd8f0f1fde37fc2e1811713e22654349823c802b3fa400a80290061005600a80108053009c2a28247004e09047c78251003e15442ec87751ff5009e284800d0e4e142200ac37104a23e3a002c0271f1e00147fa8645002a261a013c02904a10016019802f1bfe05447c78461002a0014068803f12f626141b8815302aa3fa44ac80dd234e376411080891e1e138c2958ac100d61fa4013802b20dd00fe1bd897a800b00bc6ff8033000a3f140828037813e0372002c02f1bfe00cc002809f01ba040409a4033802a00c60068bf3200d00be0a88f8f000a1854017836725ea3fec07d80311c9e00cc0ac82dd1e1d00ce00691110a1100c630a8005005e00dc0b080cd010202d495c8efb254e40dc1a98576805f001401b83e10b4641dc0a88fef002a00144bd837b02622ef2014c015003e401c054898c802b005409f814d002b3e3c00a81331bfd00560028f8f002a0564787819b00510056002802f1f8a09e480280fd022239b400a8b6720ee107c7fe8fee802b00bc7e28115000a00f478c8f8f002a18546b38d6900623fec0cd8f0f00ae22dc1168cae8063420c002402f800a3e3c0d88028802b001400a8dff00ce00f40d981991ff63c3c02e8af7017e1bca00ac005027e3e3c0408161019a0054014d0831ff5005601b8a7301d2014c03c85011ace35a40d8819b1f8a3c3c1108caf248a0ab41e392a6800b3b1401780ff000a00546ff80531ace35a40bc8ffb032a06ac0188f0e802b06b40d2819302ad001601780290e723e3c00a80ff007e085c10d8f0f1fd20dc40198dff00ee0012019c053019a4dcc019924500924acc23b917e807f1ce46b38d69066100a6014813f1bfe051412640299d8a04fc6ff802901fe00bc0f1820b1e1e4b4c3b68763028210dc01f918881ff03fc6ff813f005e03fc6ff815d1fea3e3c322898682bb3b1409f8f8f0e72069c0c78ffb241a3c3a0abcf8f1ff6209478740ff81fe019e0338f8e81ff00bc119873901fe19fc78740ff805e08cc04087391d8a06947fa86451ace35a4002811f043603fa0a0c16d1fdd00be0a88f8f005e37fc76281a5130e01de32188f9001a401a018c0311f8900be01981511f1e393c30a802f1fea110c3228a0520a611743d28141079e442403b402f805e3b140a88f8f1e1e063c7278739036a23ac7f7402f82a23e3c7628615005e3fec07d81a7130d05460338dff027f04fc128406780ce05361288dff028b007c0078508827f007c087850880d7066402581ed00d504d613b8e6c826706cc0d28ffb21063b12098c27904ee231480240ff86e23fa203fc00d072101062cd807f01fe010430640ff80fe1b7436f827d0c0a10e42a980d5161e4c3c0be81bb06b2248a06ac37d0f66155a03fc27d00fe183c8b2837d0f6610d42f48b6c80e74c3c69840418c0a008412885ed0082148428d85e90c0a45bc019803d026e00d407f803f0256049403985e701aa113c24083c7026103560108545013e254406280e31d4223cc06a87a90dbe43dc11440ff8aea181457a8041026e03fc26381ef0a42146c2f4916f00663e0401e80210bce17b4128812b024a1ba4890836106be1b7c1da82a3050903fe02085210a3617a4302916f007e00f40198137024a01cc2f680ff006a04c601085ed08424a14096844f0dd214048de412d813e254444084fd080d03fe302802104a1010609c85e900e6181401085ed1916155c02080e184a21eca043ccdf03a235c2020c4cd0bce0abc0208a3c80e7)) (q (ReplayFast.packedGroup 6 0x14fc450803f020601ac02c89b7058a1a4c0a7896f106e48fc092803b0cae272c1ac89a1047a019435f83ef0856005c5034059914200fc037883720fe427c8c280591396070403489a080df004c01f806309a501ae450803f063a0cbc41b896e802700fc50c80130a0501a618981b9046e3c9a000c00100e5019e00080a480cb00040db40638002027a030c00103d1017600080e280b700040f9405980020a4202bc0010bbd01460008760809b0004964403f8002277201ec001135100e60008960806f00044ef403580021c9a018c00106b9009e00082e6803f000406f4015802a27c200dc001028e1d8200ac9ed003626fc0008027003e00544f4809f006200d428982c714be427c07b81fb14a900d6018801f00670b4c2894027804e000400a803713d100c61238015803e151400a401ba1a600c4091801a8063009c000801b21a200ec1cc8ad50d7e007c41b80f507de024438489e5002e007c0aa8246802f000409586bf04861864126862d1a6e3e443c489b10d560dcc47e826f002d008e2fe8319028e001200dc0010e4627b400d926b004604ac09c80c113de007c1b48088805f000404081250872016c148832c804f2c0400f402393de000400d87610a8a007c12389bf062a008c012c439005d008e00f83150a8a091c4f185fb0c1e0012010c15501b9006e00f801b13dd007e00089d08037068c4f4401583be27a40a991c512c5004e0aa91c501b9004605f91a701a604f2007c00104a10036000801080171ba4000c00d0002003c477800f21ae002a007c013001e04ba009c00b05ca003c01180150392008c00a8001001e006c0058381010a3384009812b02ca007c8688733023e2444013891c803f003c01180150016006c1c080b9000201bc0428ce1002604ac0b290d10e66047c488820507861ebc3d285fd2052031c72c4015801e004c0008165001600842f683e911da4344987802701dd003e08784b70106008c00780308003005404180150042008c000812f004600540108001002604ac00590d10cd200943e740158046002c39c8381031a004c087800f0239002e00f800b0026320c00f8023002a002c09788d2802b052c00580130602005400f800b1906004a005c01f0016320c477800b003e008c00080948017007c011800b096e234a005c033029614fc12a800a8067041c03f403183ae36da016c0e71319007e04180130042008c00f8001029604ac8e7802d05fa0052016c30f05021b049a1401f89aa052a00dc02d0036007c765401b8036200a016c2c300363ea2013c0130a32148c28f88b9058204bc36190d1071e030440e8201005a10ec8b282e51766009a016c12f005a0b941e180bd01ae1eba016c01321a20304160812f0d82176415e83ab004e044408683cb0185009e00991fd0f5e02241c5920923f1009600986c300460c0417e839d11e645940794015802604ac011800d02960d2c097824b002a34ec3aa88f2804705d42b08023161e23b40a5827721a1008e00680232222008c8698012804700b40ba85a32106003498580ab0066052c0188013069a47f490284bb02b600940118026806300340ba85a321064c2c055800f00621c542a88060806705d42d19083007a4c2c0558161070209dc13583070026003c02680318a9a01ec030402d82ea168c006930b20ee02ac1c8832d011a09dc01680d1000a0fec2a2844b0d9231ac0658c66805b4c2c0ba85a3011a0cb484180ab01e208e2011c6a102f5007e0ec80048027008c9858013003e0034031401f8efa008a009c0230efa007c01880230042004c01680931402217c12585e31b8a02f40a1403180460084009812e805b0b9402c4023806a00b400f80330072058401e802305ca0e0413580a7016e123c93a4023806200b401c9083003e00cc149824b0046348c0474031829600c40164039806a00b400f88d3006604ba01ac02d003e00cc64b9301161e449c2b085690cee174c05b80bd0b9500b60068391001a00cc01a82e5001a4c04983802d071e0d4c1e14035825e0cb2019c00d11e2007c6488033002604e400f86e704f609f4069829715ea451c08e8105025100ce00f88ee80630d4c125402f8bfa0012016cb0f0242108405d80ac804f07547bb4025804a3f8a00bc01703aa2d02011d1fd016e12ea00dc1db11f5005e79281db1e8d004e05580018026008c00683910496005c011800d00260e44018814b0036024c14d834f0e7e206c09b86dd0f12034400040178046003400987a3003600cc4698c91052e148c84680ed052e024c048807514e6478c00b816b23fa4a8c35181bf0072079a00dc013004615142088c5701322d0c0418479073a009c0c2863b0036079a009c023001a004c087800f01060472009c023001a019400988f3007e155403e802c8027019402b802305ca003421680930702092c09c90d504da1b9c21c843b00a220dc89d91dd005e05240758007078200d4009891b05d60bb402e8e890342261a032c023001a015c16f80930122109c1d290d50dce10e4032883704be05ac3bd88f30e96143c0b9882280cb00348f4868105ca10b409c826d001a001c1e1927500c60e0402e806480c70344479405780460b940068c91024a10e4041805711e615542a38af880af008c0068c91010642bc13781250a420b94216809305360e0402884271b8a) (ReplayFast.packedGroup 6 0x30256001409c8001000e092c13a81a8800f0034001812b0272000413a8003000a00040958139008209f434d86bf000e12845348529007645bc20a8c83006a15140319119048e090c0234001800a000c85680350012004c0018005025604e482886bf215a01342ab848d0112139c28e85f90dea1514031808b048e037400684610872090c1698e0d000221142d2814f24120c744b2911b234242542ed8cf912cd00260018005025604e482886bf215a013401d83ef005200d2003ca690e721a6c3aa40038012004c0038103000600348e280dd02aa0b4c4e38985064a210c8364009800600340048061000e004c0818003001a41b4429879b03220b4408c400980aa257a003c003001a28740108007238a25ca003c003143a054c0064003801a018c06e814f00c603740068003000e26ec4568559139e48fc8c2803b01021c2484f89a500c60374006801305a61514123805d1416002488c801506262342004d185213e001404080af00be151412389a5141618748e9800d0776025c91f801300ba27fc35784630b7a005427e84070086003a003c00300c60374006801305a61514123800700c60374006801305a61514123868f001608f4004909f0a262642004c06301ba003400982d309ea151412380610011002e03180dd001a004c16984f50a8a091c1b5800b0012004c03180dd230a427c04b80111322186c537801519f244644e187c913810046009806300660372007c7510a7e009c39480450a3e0aa415982808017000c03180dd001a004c1698545048e001e28989a68007018c06e800d000a004c1698545048e017414480e50d224204003800b0a76000c4af8d3d0d721fdc425884d0bb61e040138cf922320a7c044896712ca0bc46d040038512001c005800d06ee420400280130d221514123805d00c6037429f86c7003248fc060803b001e078c0018871004e033c044805307de270435885ff152214c400a88ff19f2270a007c12500261514123800d006220dc26f814910ca00742308a7519f20052001c69101ca0b4c27a8d3d0d9a1ae43fb84a3109a213c2f285c10b7e1d4c3c087c3102a0054084810b0b9a0a7c27e804b0fde19942a7876d0ee211843f987dd0e861d1c341861700da12248c7865d00060f142f0809b0899002e0068313139d001e00580130512003403180dd09ea42042a282470e76003c003803080170034144908100c6037400982d309ea15140048246800b006c07e8005001600340a78011002d006e06e801f0036004a00fc00d000a005c089806480370014031896b001a2dec00b4005801a04940028155211a0372002c189000a005c00d801f0db2214c3cd8329063208fc4c2401f848e01440118016803704ec00b8a1d002300fc27b8038800b005c002800d003605540d180dd115a004200dc00d0056004a002c01f002e00f44d38315005a03740aa89b3136a014401289ad0bf6006c002402d807a005c031802d1365007e00b907f007a007c016c1a31375007e83f886b007a005c4d9802d00a2091c4dd898f08c2186c11d884f102a013a00bc02f002e41fc00f89b8802f00dc4b880172549007e00f90d3005d007e453802f005a268c5148693020600dc06e801f058a48fc0288a2114fe00ec23088b30c3608f442788150cba012404881d501b2025c3ac4049944217fc4fe402f9452229c01b89cd0d7200bc06e806314364a946ec9153234e022429584e300ae26e4018872f03c6028c39a804908ca27f202bc02f01ba018c01b92a5114e0042017ca29139a00dc0a78971144200bc4dc909f01ee07ec4d1402f806e288451489cd064a040c1628656805b0d6441b402b8056286c5bd896b024a41fc49889c7143a25d418a8bcd113100ae29f806301ba053c015818900a2091c2a8912124d6118400a84c30996022401c8a2912e21a3c53a812520fe1d444989069005e2a445d340278d16231c5d9843b180d0026006871912b225cc1ec895e800f001c33991c50012427c41b80270ee5003e43088368013471406e831d06b60d6402d800d001e25dc004898d12f200b42a28657048d003e1ad9209001a471402d831d01ba003c2a282470e3209148978730801f0d6c013805b006a20ea003c00f00c6001a007c05900ae003c0068067136a21ac0fe871280cf003400787bb004e037402c805700ce17143898fc3063a109c41b4067913620dc1ac8a231392040c8fa405980ae0034007805901ba161403383d712d9019e38983290ab10166007800d00c601644d9815312b901660318057001a01640338a1712d60c9c3894067801a01960a9897280b3018c068832900b1015e006805712b2054c0a7898500c6037202bc98d130e003c4bb800d0f76015c0319149130a25e427684a280af003c4bb800d131a0ca44c387190f76037401391f51f7e0d644bc400f801a015c031909f01ba1cdc02b8545001a003c18e8713048d003e0068057213e1514123871900ce1c4c03091d5001e00ac7ca4007806a001a02cc7130e3a02ca02bc057006a0034170909f10760b440c84057a13e002a01cc6c70026022433d8039247e03043e6905b1052018c06e854500260034123805700560b4c25a8551179500e6044806301ba004c01c84f912e500fe0159120802f018c07c4013944e004c03180dd077a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28665 : (runProg 6 (evenMask 217) (s28665,get4 s28665 0) p28665).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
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
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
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
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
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
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h70 h72 h78 h84 h90 h94 h110 h120 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u86 := (R u22 Z1095 22)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s28665 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3800,(R Z7790 u94 94),(R u1 Z3 1)⟩,⟨Z1175,(R (R Z4883 u8 8) u72 72),Z1175,Z1175⟩,⟨Z1884,(R Z5729 u124 124),Z1884,Z1884⟩,⟨(R u22 Z2754 22),(R Z6854 u94 94),(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R (R Z4016 u8 8) u72 72),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R (R u90 Z1355 90) u94 94),Z5031,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R (R Z2099 u72 72) u120 120),Z5903,(R (R Z2099 u72 72) u120 120),(R (R Z2099 u72 72) u120 120)⟩,⟨(R Z2970 u26 26),Z7406,(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u16 Z576 16),Z4600,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1507,(R Z5281 u120 120),Z1507,Z1507⟩,⟨(R u107 Z2277 107),Z6406,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3270,Z7518,Z3270,Z3270⟩⟩,⟨⟨Z981,(R (R (R Z4792 u8 8) u72 72) u84 84),Z981,Z981⟩,⟨Z1656,Z5527,Z1656,Z1656⟩,⟨(R u49 Z2524 49),Z6656,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3575,Z7646,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3847,Z7833,(R u65 Z32 65)⟩,⟨Z1191,(R (R (R Z4899 u8 8) u72 72) u120 120),Z1191,Z1191⟩,⟨Z1944,(R Z5760 u127 127),Z1944,Z1944⟩,⟨Z2810,Z6880,Z2810,Z2810⟩⟩,⟨⟨Z342,(R (R (R Z4038 u8 8) u72 72) u124 124),Z342,Z342⟩,⟨Z1385,(R Z5052 u120 120),Z1385,Z1385⟩,⟨Z2178,Z6112,Z2178,Z2178⟩,⟨Z3067,Z7426,Z3067,Z3067⟩⟩,⟨⟨Z618,Z4688,Z618,Z618⟩,⟨Z1574,(R Z5310 u124 124),Z1574,Z1574⟩,⟨(R u109 Z2324 109),Z6446,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),Z7558,(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z999,(R (R (R Z4823 u8 8) u72 72) u124 124),Z999,Z999⟩,⟨Z1742,(R Z5558 u127 127),Z1742,Z1742⟩,⟨(R u113 Z2556 113),Z6760,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3633,Z7679,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3877,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u22 Z1214 22),(R Z4942 u84 84),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2003,(R Z5806 u127 127),Z2003,Z2003⟩,⟨Z2848,Z7103,Z2848,Z2848⟩⟩,⟨⟨Z459,(R Z4276 u84 84),Z459,Z459⟩,⟨Z1413,Z5223,Z1413,Z1413⟩,⟨(R u43 Z2225 43),Z6306,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u109 Z3150 109),(R Z7455 u94 94),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z764,(R (R Z4739 u8 8) u72 72),Z764,Z764⟩,⟨Z1591,(R (R Z5372 u84 84) u127 127),Z1591,Z1591⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6524,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3351,(R Z7588 u94 94),Z3351,Z3351⟩⟩,⟨⟨(R Z1089 u86 86),(R (R Z4851 u8 8) u72 72),(R Z1089 u86 86),(R Z1089 u86 86)⟩,⟨(R u43 Z1792 43),(R Z5584 u124 124),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨Z2639,(R Z6797 u94 94),Z2639,Z2639⟩,⟨Z3683,(R Z7735 u94 94),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z3986 u8 8) u72 72) u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u90 Z1284 90),Z4996,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2049,(R Z5854 u124 124),Z2049,Z2049⟩,⟨Z2866,Z7215,Z2866,Z2866⟩⟩,⟨⟨Z512,(R Z4512 u127 127),Z512,Z512⟩,⟨(R u90 Z1442 90),Z5259,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨Z2242,Z6348,Z2242,Z2242⟩,⟨(R (R Z3207 u94 94) u110 110),Z7480,(R (R Z3207 u94 94) u110 110),(R (R Z3207 u94 94) u110 110)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4774 u8 8) u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1622 u127 127),(R (R Z5404 u84 84) u120 120),(R Z1622 u127 127),(R Z1622 u127 127)⟩,⟨(R u113 Z2507 113),(R Z6580 u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3488,Z7608,Z3488,Z3488⟩⟩,⟨⟨(R u22 (R Z1121 u6 6) 22),(R (R (R Z4867 u8 8) u72 72) u127 127),(R u22 (R Z1121 u6 6) 22),(R u22 (R Z1121 u6 6) 22)⟩,⟨Z1851,(R (R Z5704 u120 120) u127 127),Z1851,Z1851⟩,⟨(R u49 Z2687 49),Z6819,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3735,Z7764,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3821,(R Z7795 u94 94),(R u65 Z19 65)⟩,⟨Z1179,(R (R Z4887 u8 8) u72 72),Z1179,Z1179⟩,⟨Z1888,(R Z5739 u120 120),Z1888,Z1888⟩,⟨(R Z2781 u120 120),Z6858,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z4022 u8 8) u72 72),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1360,(R Z5035 u127 127),Z1360,Z1360⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5984,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u90 Z2990 90),Z7412,(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨Z589,Z4616,Z589,Z589⟩,⟨(R Z1514 u94 94),(R Z5288 u120 120),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2301 45),(R Z6416 u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3274,Z7527,Z3274,Z3274⟩⟩,⟨⟨(R Z985 u84 84),(R (R (R (R Z4796 u8 8) u72 72) u84 84) u124 124),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R (R Z1672 u80 80) u94 94),Z5537,(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨(R u49 Z2528 49),Z6694,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3586,(R Z7653 u94 94),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3859,Z7839,(R u1 Z38 1)⟩,⟨Z1196,(R (R (R Z4903 u8 8) u72 72) u127 127),Z1196,Z1196⟩,⟨(R Z1966 u6 6),(R Z5780 u124 124),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R (R Z2835 u120 120) u127 127),Z7070,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z346,(R (R Z4043 u8 8) u72 72),Z346,Z346⟩,⟨Z1392,(R Z5194 u84 84),Z1392,Z1392⟩,⟨(R Z2203 u110 110),Z6130,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z3075,Z7431,Z3075,Z3075⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4700 u124 124),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1579,(R Z5331 u84 84),Z1579,Z1579⟩,⟨(R (R u109 Z2328 109) u110 110),(R Z6460 u94 94),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3317,Z7570,Z3317,Z3317⟩⟩,⟨⟨Z1003,(R (R Z4839 u8 8) u72 72),Z1003,Z1003⟩,⟨Z1756,(R Z5565 u127 127),Z1756,Z1756⟩,⟨(R u49 Z2579 49),Z6783,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3641,Z7684,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3881,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R (R Z1249 u84 84) u86 86) u120 120),(R Z4946 u84 84),(R (R (R Z1249 u84 84) u86 86) u120 120),(R (R (R Z1249 u84 84) u86 86) u120 120)⟩,⟨Z2017,(R Z5814 u124 124),Z2017,Z2017⟩,⟨Z2852,Z7132,Z2852,Z2852⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R Z4300 u84 84) u120 120),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1421,Z5230,Z1421,Z1421⟩,⟨(R u107 Z2229 107),(R Z6316 u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3169,(R Z7459 u94 94),Z3169,Z3169⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4743 u8 8) u72 72),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1599,(R (R Z5379 u84 84) u124 124),Z1599,Z1599⟩,⟨Z2456,Z6538,Z2456,Z2456⟩,⟨Z3412,Z7595,Z3412,Z3412⟩⟩,⟨⟨Z1094,(R (R (R Z4855 u8 8) u72 72) u120 120),Z1094,Z1094⟩,⟨(R u107 Z1818 107),Z5658,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2648,Z6802,Z2648,Z2648⟩,⟨Z3708,(R Z7739 u94 94),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z161,(R (R Z3996 u8 8) u72 72),Z161,Z161⟩,⟨Z1306,Z5002,Z1306,Z1306⟩,⟨Z2054,(R (R Z5861 u124 124) u127 127),Z2054,Z2054⟩,⟨(R u113 Z2921 113),(R Z7248 u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u107 Z542 107),Z4524,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1466,Z5263,Z1466,Z1466⟩,⟨(R u43 Z2246 43),Z6364,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3220,Z7485,Z3220,Z3220⟩⟩,⟨⟨Z883,(R (R Z4778 u8 8) u72 72),Z883,Z883⟩,⟨Z1626,(R (R Z5409 u84 84) u124 124),Z1626,Z1626⟩,⟨(R u113 Z2511 113),(R Z6588 u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3496,Z7622,Z3496,Z3496⟩⟩,⟨⟨Z1152,(R (R Z4871 u8 8) u72 72),Z1152,Z1152⟩,⟨Z1859,Z5711,Z1859,Z1859⟩,⟨(R u113 Z2712 113),Z6825,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3759,(R Z7772 u94 94),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3827,Z7803,(R u65 Z23 65)⟩,⟨Z1183,(R (R (R Z4891 u8 8) u72 72) u124 124),Z1183,Z1183⟩,⟨(R u45 Z1898 45),(R Z5744 u124 124),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R Z2785 u86 86),Z6870,(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(R (R Z4028 u8 8) u72 72),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1368,(R Z5043 u120 120),Z1368,Z1368⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6000,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u43 Z3009 43),Z7417,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z605,(R Z4636 u120 120),Z605,Z605⟩,⟨Z1518,(R Z5294 u120 120),Z1518,Z1518⟩,⟨(R u45 Z2309 45),Z6426,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3278,(R Z7536 u94 94),Z3278,Z3278⟩⟩,⟨⟨Z991,(R (R Z4815 u8 8) u72 72),Z991,Z991⟩,⟨(R (R Z1677 u80 80) u94 94),(R Z5547 u120 120),(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨(R u49 Z2532 49),Z6708,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3609,(R Z7657 u94 94),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3863,Z7845,(R u1 Z45 1)⟩,⟨Z1200,Z4931,Z1200,Z1200⟩,⟨(R u70 Z1973 70),(R (R Z5785 u120 120) u127 127),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨(R Z2839 u127 127),Z7077,(R Z2839 u127 127),(R Z2839 u127 127)⟩⟩,⟨⟨(R Z350 u72 72),(R (R (R Z4048 u8 8) u72 72) u127 127),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1397,(R Z5200 u84 84),Z1397,Z1397⟩,⟨(R u43 Z2211 43),Z6160,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z3105,(R Z7444 u94 94),Z3105,Z3105⟩⟩,⟨⟨(R u109 Z660 109),(R Z4716 u120 120),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1583,(R Z5353 u84 84),Z1583,Z1583⟩,⟨(R u45 Z2334 45),Z6476,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3324,Z7575,Z3324,Z3324⟩⟩,⟨⟨Z1007,(R (R Z4843 u8 8) u72 72),Z1007,Z1007⟩,⟨Z1774,(R Z5573 u120 120),Z1774,Z1774⟩,⟨(R u113 Z2604 113),Z6788,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3654,Z7693,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3885,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R (R (R Z1253 u72 72) u84 84) u86 86) u120 120),(R Z4950 u84 84),(R (R (R (R Z1253 u72 72) u84 84) u86 86) u120 120),(R (R (R (R Z1253 u72 72) u84 84) u86 86) u120 120)⟩,⟨Z2022,(R Z5829 u124 124),Z2022,Z2022⟩,⟨Z2857,(R Z7144 u94 94),Z2857,Z2857⟩⟩,⟨⟨(R u78 Z496 78),Z4404,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1431,Z5247,Z1431,Z1431⟩,⟨(R u107 Z2234 107),Z6328,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3179,Z7464,Z3179,Z3179⟩⟩,⟨⟨(R u16 Z784 16),(R (R (R Z4747 u8 8) u72 72) u120 120),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1604,(R (R Z5387 u84 84) u124 124),Z1604,Z1604⟩,⟨(R (R Z2484 u80 80) u110 110),Z6554,(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,⟨Z3433,(R Z7599 u94 94),Z3433,Z3433⟩⟩,⟨⟨(R u22 Z1100 22),(R (R Z4859 u8 8) u72 72),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1833,(R Z5679 u127 127),Z1833,Z1833⟩,⟨(R (R Z2675 u120 120) u124 124),Z6808,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩,⟨Z3715,Z7749,Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z176,(R (R Z4006 u8 8) u72 72),Z176,Z176⟩,⟨(R u90 Z1341 90),Z5007,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2061,(R (R Z5865 u120 120) u127 127),Z2061,Z2061⟩,⟨Z2942,Z7283,Z2942,Z2942⟩⟩,⟨⟨(R u107 Z551 107),Z4556,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1472,Z5268,Z1472,Z1472⟩,⟨(R u43 Z2250 43),Z6378,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3236,Z7493,Z3236,Z3236⟩⟩,⟨⟨Z936,(R (R Z4782 u8 8) u72 72),Z936,Z936⟩,⟨(R u16 Z1633 16),(R (R Z5413 u84 84) u120 120),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u113 Z2515 113),(R Z6598 u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3505,Z7627,Z3505,Z3505⟩⟩,⟨⟨Z1160,(R (R (R Z4875 u8 8) u72 72) u127 127),Z1160,Z1160⟩,⟨Z1873,Z5715,Z1873,Z1873⟩,⟨(R u113 Z2719 113),(R Z6839 u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3765,(R Z7781 u94 94),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3831,Z7823,(R u65 Z27 65)⟩,⟨Z1187,(R (R (R Z4895 u8 8) u72 72) u124 124),Z1187,Z1187⟩,⟨(R u109 Z1925 109),(R (R Z5749 u120 120) u127 127),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2795,Z6874,Z2795,Z2795⟩⟩,⟨⟨Z320,(R (R Z4032 u8 8) u72 72),Z320,Z320⟩,⟨Z1378,(R Z5048 u124 124),Z1378,Z1378⟩,⟨Z2173,Z6012,Z2173,Z2173⟩,⟨(R (R Z3047 u124 124) u127 127),Z7421,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R Z613 u80 80),Z4656,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u22 Z1534 22),(R Z5303 u120 120),(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨(R u109 Z2320 109),Z6436,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3282,Z7545,Z3282,Z3282⟩⟩,⟨⟨Z995,(R (R Z4819 u8 8) u72 72),Z995,Z995⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5553,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2552 113),Z6743,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3617,Z7673,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3873,Z7851,(R u65 Z65 65)⟩,⟨(R u22 Z1205 22),(R Z4936 u127 127),(R u22 Z1205 22),(R u22 Z1205 22)⟩,⟨(R u70 Z1985 70),(R Z5792 u120 120),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2844,Z7091,Z2844,Z2844⟩⟩,⟨⟨(R u65 Z437 65),Z4104,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1408,(R (R Z5204 u84 84) u120 120),Z1408,Z1408⟩,⟨(R u43 Z2216 43),Z6298,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u45 Z3121 45),Z7449,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(R Z4732 u127 127),(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110)⟩,⟨Z1587,(R (R Z5360 u84 84) u124 124),Z1587,Z1587⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6490,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3333,Z7583,Z3333,Z3333⟩⟩,⟨⟨(R u22 Z1044 22),(R (R Z4847 u8 8) u72 72),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨Z1781,(R Z5578 u124 124),Z1781,Z1781⟩,⟨(R u113 Z2616 113),Z6793,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3672,Z7707,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z3975 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1278 u26 26),(R Z4975 u120 120),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2044,(R Z5835 u124 124),Z2044,Z2044⟩,⟨Z2862,Z7169,Z2862,Z2862⟩⟩,⟨⟨(R u90 Z501 90),Z4476,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R Z1435 u26 26),(R Z5254 u120 120),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u107 Z2238 107),Z6336,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3184,Z7475,Z3184,Z3184⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4768 u8 8) u72 72) u84 84),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1612,(R Z5392 u84 84),Z1612,Z1612⟩,⟨(R u49 Z2496 49),Z6568,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3460,(R Z7603 u94 94),Z3460,Z3460⟩⟩,⟨⟨(R u22 Z1108 22),(R (R Z4863 u8 8) u72 72),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1841,(R Z5697 u127 127),Z1841,Z1841⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),Z6812,(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩,⟨Z3721,Z7759,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z4010 u8 8) u72 72),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u90 Z1348 90),Z5023,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2077,(R (R Z5869 u120 120) u124 124),Z2077,Z2077⟩,⟨Z2952,Z7401,Z2952,Z2952⟩⟩,⟨⟨(R u107 Z558 107),Z4582,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1492,(R Z5273 u120 120),Z1492,Z1492⟩,⟨(R u107 Z2270 107),Z6392,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3266,(R Z7503 u94 94),Z3266,Z3266⟩⟩,⟨⟨Z960,(R (R (R Z4788 u8 8) u72 72) u84 84),Z960,Z960⟩,⟨(R u16 Z1641 16),(R (R Z5417 u84 84) u127 127),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u113 Z2520 113),Z6616,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3540,(R Z7634 u94 94),Z3540,Z3540⟩⟩,⟨⟨Z1167,(R (R (R Z4879 u8 8) u72 72) u120 120),Z1167,Z1167⟩,⟨Z1880,(R Z5721 u120 120),Z1880,Z1880⟩,⟨Z2734,(R Z6848 u94 94),Z2734,Z2734⟩,⟨Z3794,(R Z7786 u94 94),Z3794,Z3794⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3811,(R Z7791 u94 94),(R u1 Z4 1)⟩,⟨Z1176,(R (R Z4884 u8 8) u72 72),Z1176,Z1176⟩,⟨Z1885,(R Z5731 u127 127),Z1885,Z1885⟩,⟨Z2755,(R Z6855 u94 94),Z2755,Z2755⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),(R (R Z4018 u8 8) u72 72),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R (R u90 Z1356 90) u94 94),(R Z5032 u120 120),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R (R Z2100 u72 72) u120 120),Z5972,(R (R Z2100 u72 72) u120 120),(R (R Z2100 u72 72) u120 120)⟩,⟨(R Z2971 u26 26),Z7407,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u16 Z577 16),Z4604,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1509,(R Z5282 u124 124),Z1509,Z1509⟩,⟨(R u45 Z2297 45),Z6410,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3271,(R Z7522 u94 94),Z3271,Z3271⟩⟩,⟨⟨Z982,(R (R (R Z4793 u8 8) u72 72) u84 84),Z982,Z982⟩,⟨Z1658,(R Z5529 u124 124),Z1658,Z1658⟩,⟨(R u49 Z2525 49),Z6674,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3579,Z7647,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3848,Z7834,(R u65 Z34 65)⟩,⟨Z1192,(R (R (R (R Z4900 u8 8) u72 72) u120 120) u127 127),Z1192,Z1192⟩,⟨Z1949,(R Z5770 u120 120),Z1949,Z1949⟩,⟨Z2813,Z6883,Z2813,Z2813⟩⟩,⟨⟨Z343,(R (R (R Z4039 u8 8) u72 72) u124 124),Z343,Z343⟩,⟨Z1387,(R (R Z5053 u120 120) u127 127),Z1387,Z1387⟩,⟨Z2179,Z6116,Z2179,Z2179⟩,⟨Z3070,Z7428,Z3070,Z3070⟩⟩,⟨⟨(R u45 Z634 45),(R Z4692 u127 127),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1575,(R Z5328 u84 84),Z1575,Z1575⟩,⟨(R u109 Z2325 109),Z6448,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),Z7567,(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z1000,(R (R Z4824 u8 8) u72 72),Z1000,Z1000⟩,⟨Z1749,Z5560,Z1749,Z1749⟩,⟨(R u113 Z2557 113),Z6779,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3635,Z7681,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3878,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u22 Z1216 22),(R Z4943 u84 84),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2006,(R Z5807 u120 120),Z2006,Z2006⟩,⟨Z2849,(R Z7109 u94 94),Z2849,Z2849⟩⟩,⟨⟨Z463,(R Z4278 u84 84),Z463,Z463⟩,⟨Z1418,Z5224,Z1418,Z1418⟩,⟨(R u107 Z2226 107),Z6310,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u109 Z3151 109),(R Z7456 u94 94),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z767,(R (R Z4740 u8 8) u72 72),Z767,Z767⟩,⟨Z1592,(R Z5373 u84 84),Z1592,Z1592⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6533 u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3357,Z7589,Z3357,Z3357⟩⟩,⟨⟨(R Z1090 u86 86),(R (R Z4852 u8 8) u72 72),(R Z1090 u86 86),(R Z1090 u86 86)⟩,⟨(R u43 Z1793 43),(R (R Z5585 u124 124) u127 127),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨Z2645,Z6798,Z2645,Z2645⟩,⟨Z3684,(R Z7736 u94 94),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z3988 u8 8) u72 72) u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u90 Z1286 90),(R Z4998 u120 120),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2050,(R Z5858 u120 120),Z2050,Z2050⟩,⟨(R u49 Z2898 49),Z7217,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u43 Z519 43),Z4514,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1445,Z5260,Z1445,Z1445⟩,⟨(R u43 Z2243 43),Z6350,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R (R Z3208 u94 94) u110 110),Z7482,(R (R Z3208 u94 94) u110 110),(R (R Z3208 u94 94) u110 110)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4775 u8 8) u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1623 u127 127),(R (R Z5405 u84 84) u124 124),(R Z1623 u127 127),(R Z1623 u127 127)⟩,⟨(R u113 Z2508 113),(R Z6582 u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3489,Z7609,Z3489,Z3489⟩⟩,⟨⟨Z1148,(R (R Z4868 u8 8) u72 72),Z1148,Z1148⟩,⟨Z1853,(R (R Z5706 u124 124) u127 127),Z1853,Z1853⟩,⟨(R u49 Z2688 49),(R Z6820 u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3739,Z7765,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3823,(R Z7796 u94 94),(R u65 Z20 65)⟩,⟨Z1180,(R (R (R Z4888 u8 8) u72 72) u127 127),Z1180,Z1180⟩,⟨Z1889,(R Z5740 u124 124),Z1889,Z1889⟩,⟨(R (R Z2782 u86 86) u120 120),Z6863,(R (R Z2782 u86 86) u120 120),(R (R Z2782 u86 86) u120 120)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4023 u8 8) u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1361,Z5036,Z1361,Z1361⟩,⟨(R u45 (R u43 Z2113 43) 45),Z5992,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R u90 Z2991 90),Z7413,(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨Z593,(R Z4620 u127 127),Z593,Z593⟩,⟨(R Z1515 u94 94),(R Z5289 u124 124),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2306 45),Z6418,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3275,(R Z7533 u94 94),Z3275,Z3275⟩⟩,⟨⟨(R Z986 u84 84),(R (R (R Z4797 u8 8) u72 72) u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1673 u94 94),(R Z5541 u127 127),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u49 Z2529 49),Z6698,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3591,(R Z7654 u94 94),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3860,Z7842,(R u1 Z39 1)⟩,⟨Z1197,Z4928,Z1197,Z1197⟩,⟨(R Z1967 u6 6),Z5781,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R Z2836 u120 120),Z7072,(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4044 u8 8) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1393,(R Z5196 u84 84),Z1393,Z1393⟩,⟨(R Z2204 u110 110),Z6132,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z3076,Z7432,Z3076,Z3076⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4704,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1580,(R Z5335 u84 84),Z1580,Z1580⟩,⟨(R u45 Z2330 45),Z6464,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3318,Z7572,Z3318,Z3318⟩⟩,⟨⟨Z1004,(R (R Z4840 u8 8) u72 72),Z1004,Z1004⟩,⟨Z1768,Z5566,Z1768,Z1768⟩,⟨(R u49 Z2588 49),(R Z6784 u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3649,Z7686,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3882,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R (R (R Z1250 u72 72) u84 84) u86 86) u120 120),(R Z4947 u84 84),(R (R (R (R Z1250 u72 72) u84 84) u86 86) u120 120),(R (R (R (R Z1250 u72 72) u84 84) u86 86) u120 120)⟩,⟨Z2018,(R (R Z5815 u124 124) u127 127),Z2018,Z2018⟩,⟨Z2853,Z7133,Z2853,Z2853⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z4384,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1422,(R Z5231 u120 120),Z1422,Z1422⟩,⟨(R u107 Z2230 107),Z6318,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3171,(R Z7460 u94 94),Z3171,Z3171⟩⟩,⟨⟨(R Z775 u80 80),(R (R Z4744 u8 8) u72 72),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1600,(R Z5382 u84 84),Z1600,Z1600⟩,⟨Z2478,Z6540,Z2478,Z2478⟩,⟨Z3417,Z7596,Z3417,Z3417⟩⟩,⟨⟨(R u22 Z1096 22),(R (R (R Z4856 u8 8) u72 72) u124 124),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u107 Z1819 107),(R Z5662 u127 127),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2650,Z6803,Z2650,Z2650⟩,⟨Z3710,(R Z7740 u94 94),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4002 u8 8) u72 72),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u90 Z1335 90),Z5003,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2055,(R Z5862 u127 127),Z2055,Z2055⟩,⟨(R u113 Z2924 113),Z7253,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u107 Z545 107),Z4536,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1467,(R Z5264 u120 120),Z1467,Z1467⟩,⟨(R u43 Z2247 43),(R Z6366 u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3232,Z7489,Z3232,Z3232⟩⟩,⟨⟨(R u22 Z895 22),(R (R Z4779 u8 8) u72 72),(R u22 Z895 22),(R u22 Z895 22)⟩,⟨(R u16 Z1628 16),(R Z5410 u84 84),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u113 Z2512 113),(R Z6592 u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3498,Z7623,Z3498,Z3498⟩⟩,⟨⟨Z1154,(R (R (R Z4872 u8 8) u72 72) u120 120),Z1154,Z1154⟩,⟨Z1862,Z5712,Z1862,Z1862⟩,⟨(R u113 Z2713 113),(R Z6830 u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3761,(R Z7773 u94 94),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3828,Z7808,(R u65 Z24 65)⟩,⟨Z1184,(R (R Z4892 u8 8) u72 72),Z1184,Z1184⟩,⟨(R u45 Z1899 45),Z5745,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R (R Z2786 u86 86) u120 120),Z6871,(R (R Z2786 u86 86) u120 120),(R (R Z2786 u86 86) u120 120)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(R (R Z4029 u8 8) u72 72),(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1369,(R Z5044 u124 124),Z1369,Z1369⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6005,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u43 Z3018 43),Z7418,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z607,(R Z4640 u124 124),Z607,Z607⟩,⟨(R u22 Z1521 22),(R Z5297 u127 127),(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u45 Z2310 45),Z6428,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3279,(R Z7538 u94 94),Z3279,Z3279⟩⟩,⟨⟨Z992,(R (R Z4816 u8 8) u72 72),Z992,Z992⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5548 u124 124),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2549 113),Z6733,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3613,(R Z7658 u94 94),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3864,Z7847,(R u70 (R u65 Z62 65) 70)⟩,⟨Z1201,Z4932,Z1201,Z1201⟩,⟨Z1975,(R Z5786 u124 124),Z1975,Z1975⟩,⟨Z2841,Z7078,Z2841,Z2841⟩⟩,⟨⟨(R Z351 u72 72),Z4068,(R Z351 u72 72),(R Z351 u72 72)⟩,⟨Z1398,(R Z5201 u84 84),Z1398,Z1398⟩,⟨(R u43 Z2212 43),Z6182,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u45 Z3108 45),Z7445,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4720 u120 120) u127 127),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1584,(R Z5354 u84 84),Z1584,Z1584⟩,⟨(R u45 Z2335 45),Z6478,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3325,Z7576,Z3325,Z3325⟩⟩,⟨⟨Z1008,(R (R Z4844 u8 8) u72 72),Z1008,Z1008⟩,⟨Z1778,(R Z5574 u124 124),Z1778,Z1778⟩,⟨(R u113 Z2605 113),Z6789,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3656,(R Z7700 u94 94),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3886,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1254,(R (R Z4951 u84 84) u127 127),Z1254,Z1254⟩,⟨Z2026,Z5830,Z2026,Z2026⟩,⟨Z2858,Z7163,Z2858,Z2858⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R Z4406 u120 120),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1432,Z5248,Z1432,Z1432⟩,⟨(R u107 Z2235 107),Z6330,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3180,Z7465,Z3180,Z3180⟩⟩,⟨⟨(R u16 Z787 16),(R (R (R Z4748 u8 8) u72 72) u124 124),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1606,(R Z5388 u84 84),Z1606,Z1606⟩,⟨(R (R Z2485 u80 80) u110 110),Z6558,(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,⟨Z3434,(R Z7600 u94 94),Z3434,Z3434⟩⟩,⟨⟨(R u22 Z1102 22),(R (R Z4860 u8 8) u72 72),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1837,Z5682,Z1837,Z1837⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R Z6809 u94 94),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩,⟨Z3716,Z7750,Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z182,(R (R Z4007 u8 8) u72 72),Z182,Z182⟩,⟨(R u90 Z1342 90),(R Z5008 u120 120),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2063,(R Z5866 u124 124),Z2063,Z2063⟩,⟨Z2946,Z7289,Z2946,Z2946⟩⟩,⟨⟨(R u107 Z554 107),Z4572,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1477,Z5269,Z1477,Z1477⟩,⟨(R u43 Z2251 43),Z6384,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3237,Z7496,Z3237,Z3237⟩⟩,⟨⟨Z941,(R (R (R Z4783 u8 8) u72 72) u127 127),Z941,Z941⟩,⟨(R u16 Z1637 16),(R (R (R Z5414 u84 84) u120 120) u127 127),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u113 Z2516 113),(R Z6599 u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3506,Z7628,Z3506,Z3506⟩⟩,⟨⟨Z1161,(R (R Z4876 u8 8) u72 72),Z1161,Z1161⟩,⟨Z1875,(R Z5716 u127 127),Z1875,Z1875⟩,⟨(R u113 Z2720 113),Z6842,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3767,(R Z7782 u94 94),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3835,Z7825,(R u65 Z28 65)⟩,⟨Z1188,(R (R Z4896 u8 8) u72 72),Z1188,Z1188⟩,⟨(R u109 Z1930 109),(R Z5750 u124 124),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2796,Z6875,Z2796,Z2796⟩⟩,⟨⟨(R Z321 u8 8),(R (R (R Z4034 u8 8) u72 72) u120 120),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1381,Z5049,Z1381,Z1381⟩,⟨Z2175,Z6020,Z2175,Z2175⟩,⟨Z3061,Z7422,Z3061,Z3061⟩⟩,⟨⟨(R Z614 u80 80),Z4676,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R (R Z1542 u14 14) u26 26),(R Z5304 u124 124),(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R u109 Z2321 109),Z6438,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3283,Z7552,Z3283,Z3283⟩⟩,⟨⟨Z996,(R (R Z4820 u8 8) u72 72),Z996,Z996⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5555 u120 120),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2553 113),Z6751,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3619,Z7674,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3874,Z7852,(R u70 (R u65 Z66 65) 70)⟩,⟨Z1206,(R Z4938 u84 84),Z1206,Z1206⟩,⟨(R u70 Z1988 70),(R Z5793 u124 124),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2845,Z7095,Z2845,Z2845⟩⟩,⟨⟨(R u65 Z440 65),(R Z4108 u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1409,(R (R Z5205 u84 84) u124 124),Z1409,Z1409⟩,⟨(R u43 Z2222 43),Z6300,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u109 Z3137 109),Z7450,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z724,(R (R Z4734 u8 8) u72 72),Z724,Z724⟩,⟨Z1588,(R (R Z5362 u84 84) u127 127),Z1588,Z1588⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6492,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3335,Z7584,Z3335,Z3335⟩⟩,⟨⟨Z1068,(R (R (R Z4848 u8 8) u72 72) u127 127),Z1068,Z1068⟩,⟨Z1782,(R Z5580 u127 127),Z1782,Z1782⟩,⟨(R u113 Z2617 113),Z6794,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3675,Z7708,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z3976 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1279 u26 26),(R Z4976 u124 124),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2046,(R (R Z5836 u124 124) u127 127),Z2046,Z2046⟩,⟨Z2863,Z7189,Z2863,Z2863⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z4492,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R Z1436 u26 26),(R Z5255 u124 124),(R Z1436 u26 26),(R Z1436 u26 26)⟩,⟨(R u107 Z2239 107),Z6338,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3186,Z7477,Z3186,Z3186⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4770 u8 8) u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1615,(R (R Z5393 u84 84) u120 120),Z1615,Z1615⟩,⟨(R u49 Z2499 49),(R Z6569 u94 94),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3463,(R Z7604 u94 94),Z3463,Z3463⟩⟩,⟨⟨(R u22 Z1110 22),(R (R (R Z4864 u8 8) u72 72) u120 120),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨Z1847,(R Z5698 u120 120),Z1847,Z1847⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),Z6813,(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩,⟨Z3722,Z7761,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u84 84),(R (R Z4011 u8 8) u72 72),(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨(R u90 Z1349 90),(R Z5025 u120 120),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2080,(R (R (R Z5870 u120 120) u124 124) u127 127),Z2080,Z2080⟩,⟨Z2958,(R Z7402 u94 94),Z2958,Z2958⟩⟩,⟨⟨Z559,Z4584,Z559,Z559⟩,⟨Z1503,(R Z5276 u127 127),Z1503,Z1503⟩,⟨(R u107 Z2272 107),Z6400,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3267,Z7507,Z3267,Z3267⟩⟩,⟨⟨Z962,(R (R (R Z4789 u8 8) u72 72) u84 84),Z962,Z962⟩,⟨(R u16 Z1642 16),Z5521,(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u113 Z2521 113),Z6620,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3545,Z7639,Z3545,Z3545⟩⟩,⟨⟨Z1172,(R (R (R Z4880 u8 8) u72 72) u124 124),Z1172,Z1172⟩,⟨Z1881,(R Z5722 u124 124),Z1881,Z1881⟩,⟨Z2748,(R Z6850 u94 94),Z2748,Z2748⟩,⟨Z3795,(R Z7787 u94 94),Z3795,Z3795⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3818,(R Z7792 u94 94),(R u1 Z9 1)⟩,⟨Z1177,(R (R (R Z4885 u8 8) u72 72) u120 120),Z1177,Z1177⟩,⟨Z1886,Z5733,Z1886,Z1886⟩,⟨Z2768,Z6856,Z2768,Z2768⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R (R Z4019 u8 8) u72 72),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R (R u90 Z1358 90) u94 94),(R Z5033 u124 124),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R (R Z2101 u72 72) u120 120),Z5976,(R (R Z2101 u72 72) u120 120),(R (R Z2101 u72 72) u120 120)⟩,⟨(R Z2972 u26 26),Z7408,(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u16 Z582 16),(R Z4608 u120 120),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1510,Z5283,Z1510,Z1510⟩,⟨(R u45 Z2299 45),Z6412,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3272,Z7523,Z3272,Z3272⟩⟩,⟨⟨(R Z983 u84 84),(R (R (R Z4794 u8 8) u72 72) u84 84),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1660,(R Z5531 u127 127),Z1660,Z1660⟩,⟨(R u49 Z2526 49),Z6680,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3582,Z7648,Z3582,Z3582⟩⟩⟩,⟨⟨⟨Z35,Z3854,Z7836,Z35⟩,⟨Z1194,(R (R (R Z4901 u8 8) u72 72) u124 124),Z1194,Z1194⟩,⟨Z1955,(R Z5771 u124 124),Z1955,Z1955⟩,⟨Z2829,Z7068,Z2829,Z2829⟩⟩,⟨⟨Z344,(R (R (R Z4040 u8 8) u72 72) u124 124),Z344,Z344⟩,⟨Z1388,(R (R Z5055 u124 124) u127 127),Z1388,Z1388⟩,⟨Z2201,Z6118,Z2201,Z2201⟩,⟨Z3073,Z7429,Z3073,Z3073⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4694 u120 120),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1576,(R Z5329 u84 84),Z1576,Z1576⟩,⟨(R u109 Z2326 109),Z6456,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3313 u124 124) u127 127),Z7568,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨Z1001,(R (R (R Z4825 u8 8) u72 72) u127 127),Z1001,Z1001⟩,⟨Z1754,(R Z5563 u124 124),Z1754,Z1754⟩,⟨(R u113 Z2558 113),Z6780,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3637,Z7682,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3879,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1219,(R Z4944 u84 84),Z1219,Z1219⟩,⟨Z2012,(R Z5808 u124 124),Z2012,Z2012⟩,⟨Z2850,Z7113,Z2850,Z2850⟩⟩,⟨⟨Z474,(R Z4280 u84 84),Z474,Z474⟩,⟨Z1419,Z5225,Z1419,Z1419⟩,⟨(R u107 Z2227 107),Z6312,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z3153 u127 127),(R Z7457 u94 94),(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4741 u8 8) u72 72),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1593,(R Z5375 u84 84),Z1593,Z1593⟩,⟨Z2435,(R Z6534 u94 94),Z2435,Z2435⟩,⟨Z3359,Z7592,Z3359,Z3359⟩⟩,⟨⟨(R Z1091 u86 86),(R (R Z4853 u8 8) u72 72),(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨Z1807,Z5653,Z1807,Z1807⟩,⟨Z2646,Z6800,Z2646,Z2646⟩,⟨Z3686,(R Z7737 u94 94),Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z139,(R (R Z3994 u8 8) u72 72),Z139,Z139⟩,⟨(R u90 Z1287 90),(R Z4999 u124 124),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2051,(R (R Z5859 u120 120) u127 127),Z2051,Z2051⟩,⟨(R u49 Z2902 49),(R Z7218 u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u43 Z522 43),Z4516,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u90 Z1451 90),Z5261,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u43 Z2244 43),Z6352,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R (R Z3209 u94 94) u110 110),Z7483,(R (R Z3209 u94 94) u110 110),(R (R Z3209 u94 94) u110 110)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4776 u8 8) u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1624 u127 127),(R (R Z5407 u84 84) u127 127),(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨(R u113 Z2509 113),(R Z6584 u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3493,Z7611,Z3493,Z3493⟩⟩,⟨⟨Z1149,(R (R Z4869 u8 8) u72 72),Z1149,Z1149⟩,⟨Z1856,(R Z5707 u127 127),Z1856,Z1856⟩,⟨(R u49 Z2694 49),Z6823,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3756,(R Z7770 u94 94),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3825,Z7797,(R u65 Z21 65)⟩,⟨Z1181,(R (R Z4889 u8 8) u72 72),Z1181,Z1181⟩,⟨Z1890,(R Z5742 u127 127),Z1890,Z1890⟩,⟨(R (R Z2783 u86 86) u120 120),Z6866,(R (R Z2783 u86 86) u120 120),(R (R Z2783 u86 86) u120 120)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4024 u8 8) u72 72),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1362,Z5040,Z1362,Z1362⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5994 u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2993 u124 124),(R Z7414 u94 94),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z594,Z4626,Z594,Z594⟩,⟨(R Z1516 u94 94),(R Z5291 u127 127),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2307 45),Z6420,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3276,(R Z7534 u94 94),Z3276,Z3276⟩⟩,⟨⟨Z988,(R (R (R (R Z4798 u8 8) u72 72) u84 84) u127 127),Z988,Z988⟩,⟨(R (R Z1674 u80 80) u94 94),Z5544,(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨(R u49 Z2530 49),Z6700,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3599,(R Z7655 u94 94),Z3599,Z3599⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3861,Z7843,(R u1 Z43 1)⟩,⟨Z1198,Z4929,Z1198,Z1198⟩,⟨(R Z1968 u6 6),(R Z5782 u127 127),(R Z1968 u6 6),(R Z1968 u6 6)⟩,⟨(R (R Z2837 u120 120) u127 127),(R Z7073 u94 94),(R (R Z2837 u120 120) u127 127),(R (R Z2837 u120 120) u127 127)⟩⟩,⟨⟨(R Z348 u72 72),(R (R (R Z4046 u8 8) u72 72) u127 127),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1394,(R Z5197 u84 84),Z1394,Z1394⟩,⟨Z2205,(R Z6136 u94 94),Z2205,Z2205⟩,⟨Z3077,Z7433,Z3077,Z3077⟩⟩,⟨⟨(R u109 Z657 109),(R Z4708 u127 127),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1581,(R (R Z5339 u84 84) u127 127),Z1581,Z1581⟩,⟨(R u45 Z2331 45),Z6470,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3320,Z7573,Z3320,Z3320⟩⟩,⟨⟨Z1005,(R (R Z4841 u8 8) u72 72),Z1005,Z1005⟩,⟨Z1771,(R Z5569 u124 124),Z1771,Z1771⟩,⟨(R u113 Z2602 113),Z6785,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3652,(R Z7688 u94 94),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3883,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R (R Z1251 u72 72) u86 86) u120 120),(R (R Z4948 u84 84) u120 120),(R (R (R Z1251 u72 72) u86 86) u120 120),(R (R (R Z1251 u72 72) u86 86) u120 120)⟩,⟨Z2020,Z5821,Z2020,Z2020⟩,⟨Z2855,(R Z7139 u94 94),Z2855,Z2855⟩⟩,⟨⟨(R u78 Z486 78),Z4398,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1423,(R Z5232 u124 124),Z1423,Z1423⟩,⟨(R u107 Z2232 107),Z6320,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3173,Z7462,Z3173,Z3173⟩⟩,⟨⟨Z776,(R (R Z4745 u8 8) u72 72),Z776,Z776⟩,⟨Z1601,(R Z5384 u84 84),Z1601,Z1601⟩,⟨(R Z2482 u110 110),Z6550,(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3418,(R Z7597 u94 94),Z3418,Z3418⟩⟩,⟨⟨(R u22 Z1097 22),(R (R Z4857 u8 8) u72 72),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨(R u107 Z1827 107),(R Z5668 u120 120),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2651,Z6806,Z2651,Z2651⟩,⟨Z3712,Z7743,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4003 u8 8) u72 72),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u90 Z1336 90),Z5004,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2057,(R (R Z5863 u120 120) u124 124),Z2057,Z2057⟩,⟨(R u113 Z2928 113),(R Z7261 u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4540 u120 120),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1468,(R Z5265 u124 124),Z1468,Z1468⟩,⟨(R u43 Z2248 43),(R Z6368 u94 94),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3234,Z7490,Z3234,Z3234⟩⟩,⟨⟨(R Z907 u26 26),(R (R (R Z4780 u8 8) u72 72) u120 120),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1630,(R (R Z5411 u84 84) u127 127),Z1630,Z1630⟩,⟨(R u113 Z2513 113),(R Z6594 u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3500,Z7625,Z3500,Z3500⟩⟩,⟨⟨Z1155,(R (R (R Z4873 u8 8) u72 72) u124 124),Z1155,Z1155⟩,⟨Z1863,(R Z5713 u120 120),Z1863,Z1863⟩,⟨(R u113 Z2714 113),Z6833,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3762,(R Z7775 u94 94),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3829,Z7810,(R u65 Z25 65)⟩,⟨Z1185,(R (R (R Z4893 u8 8) u72 72) u127 127),Z1185,Z1185⟩,⟨(R u109 Z1918 109),(R Z5746 u127 127),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2787,Z6872,Z2787,Z2787⟩⟩,⟨⟨(R (R (R u70 Z296 70) u72 72) u86 86),(R (R Z4030 u8 8) u72 72),(R (R (R u70 Z296 70) u72 72) u86 86),(R (R (R u70 Z296 70) u72 72) u86 86)⟩,⟨Z1371,(R Z5046 u127 127),Z1371,Z1371⟩,⟨Z2155,Z6006,Z2155,Z2155⟩,⟨(R u107 Z3041 107),Z7419,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z611,Z4644,Z611,Z611⟩,⟨Z1523,(R Z5300 u124 124),Z1523,Z1523⟩,⟨(R u45 Z2311 45),Z6430,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3280,Z7541,Z3280,Z3280⟩⟩,⟨⟨Z993,(R (R Z4817 u8 8) u72 72),Z993,Z993⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5550 u127 127),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2550 113),Z6734,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3614,(R Z7659 u94 94),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3866,Z7849,(R u65 Z63 65)⟩,⟨(R u22 Z1202 22),(R Z4933 u120 120),(R u22 Z1202 22),(R u22 Z1202 22)⟩,⟨(R u70 Z1979 70),(R (R Z5787 u124 124) u127 127),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2842,Z7079,Z2842,Z2842⟩⟩,⟨⟨(R u1 Z414 1),Z4080,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1399,(R Z5202 u84 84),Z1399,Z1399⟩,⟨(R u43 Z2213 43),Z6294,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u45 Z3111 45),Z7447,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4724 u124 124),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1585,(R Z5356 u84 84),Z1585,Z1585⟩,⟨(R u45 Z2337 45),Z6480,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3326,Z7577,Z3326,Z3326⟩⟩,⟨⟨Z1009,(R (R (R Z4845 u8 8) u72 72) u120 120),Z1009,Z1009⟩,⟨Z1779,(R Z5576 u127 127),Z1779,Z1779⟩,⟨(R u113 Z2613 113),Z6790,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3658,(R Z7701 u94 94),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z3895 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1275 u26 26),Z4970,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2032,(R Z5831 u127 127),Z2032,Z2032⟩,⟨Z2859,Z7165,Z2859,Z2859⟩⟩,⟨⟨(R u78 Z498 78),(R Z4408 u120 120),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1433,Z5251,Z1433,Z1433⟩,⟨(R u107 Z2236 107),Z6332,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3181,Z7467,Z3181,Z3181⟩⟩,⟨⟨(R u16 Z796 16),(R (R Z4749 u8 8) u72 72),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1609,(R (R Z5389 u84 84) u127 127),Z1609,Z1609⟩,⟨(R Z2486 u80 80),Z6560,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3437,(R Z7601 u94 94),Z3437,Z3437⟩⟩,⟨⟨(R u22 Z1104 22),(R (R Z4861 u8 8) u72 72),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1838,(R Z5684 u124 124),Z1838,Z1838⟩,⟨(R (R Z2677 u84 84) u120 120),Z6810,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩,⟨Z3718,Z7754,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),(R (R Z4008 u8 8) u72 72),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨(R u90 Z1343 90),(R Z5009 u124 124),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2066,(R (R Z5867 u124 124) u127 127),Z2066,Z2066⟩,⟨Z2947,Z7398,Z2947,Z2947⟩⟩,⟨⟨(R u107 Z556 107),(R Z4574 u120 120),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1489,Z5270,Z1489,Z1489⟩,⟨(R u43 Z2252 43),Z6386,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3264,Z7497,Z3264,Z3264⟩⟩,⟨⟨Z958,(R (R (R Z4785 u8 8) u72 72) u84 84),Z958,Z958⟩,⟨Z1638,(R (R Z5415 u84 84) u124 124),Z1638,Z1638⟩,⟨(R u113 Z2517 113),(R Z6600 u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3519,Z7629,Z3519,Z3519⟩⟩,⟨⟨Z1163,(R (R Z4877 u8 8) u72 72),Z1163,Z1163⟩,⟨Z1876,Z5718,Z1876,Z1876⟩,⟨(R u113 Z2725 113),Z6843,(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3773,(R Z7783 u94 94),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3842,Z7826,(R u65 Z29 65)⟩,⟨Z1189,(R (R (R Z4897 u8 8) u72 72) u127 127),Z1189,Z1189⟩,⟨(R u109 Z1931 109),(R Z5752 u127 127),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2797,Z6877,Z2797,Z2797⟩⟩,⟨⟨Z340,(R (R (R Z4035 u8 8) u72 72) u120 120),Z340,Z340⟩,⟨Z1382,(R Z5050 u127 127),Z1382,Z1382⟩,⟨Z2176,Z6028,Z2176,Z2176⟩,⟨Z3063,Z7423,Z3063,Z3063⟩⟩,⟨⟨(R Z616 u80 80),(R Z4680 u120 120),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1572,(R (R Z5307 u120 120) u124 124),Z1572,Z1572⟩,⟨(R u109 Z2322 109),Z6440,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3284,Z7553,Z3284,Z3284⟩⟩,⟨⟨Z997,(R (R Z4821 u8 8) u72 72),Z997,Z997⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5556 u124 124),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2554 113),(R Z6755 u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3620,Z7675,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3875,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1210,(R Z4940 u84 84),Z1210,Z1210⟩,⟨(R Z1990 u110 110),(R Z5799 u124 124),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨Z2846,(R Z7098 u94 94),Z2846,Z2846⟩⟩,⟨⟨(R u65 Z446 65),Z4116,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1410,(R Z5206 u84 84),Z1410,Z1410⟩,⟨(R u43 Z2223 43),Z6302,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u109 Z3139 109),Z7452,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u16 Z732 16),(R (R (R Z4735 u8 8) u72 72) u84 84),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1589,(R Z5367 u84 84),Z1589,Z1589⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6500 u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3337,Z7585,Z3337,Z3337⟩⟩,⟨⟨Z1082,(R (R Z4849 u8 8) u72 72),Z1082,Z1082⟩,⟨Z1784,(R (R Z5581 u120 120) u124 124),Z1784,Z1784⟩,⟨Z2628,Z6795,Z2628,Z2628⟩,⟨Z3677,Z7722,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z3983 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u90 Z1281 90),Z4992,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2047,(R Z5837 u127 127),Z2047,Z2047⟩,⟨Z2864,Z7190,Z2864,Z2864⟩⟩,⟨⟨(R u78 Z503 78),Z4496,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R Z1439 u26 26),(R Z5257 u127 127),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨(R u107 Z2240 107),Z6340,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3189,Z7478,Z3189,Z3189⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4772 u8 8) u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1620 u127 127),(R (R Z5400 u84 84) u124 124),(R Z1620 u127 127),(R Z1620 u127 127)⟩,⟨(R u49 Z2505 49),(R Z6572 u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3465,Z7606,Z3465,Z3465⟩⟩,⟨⟨(R u22 Z1113 22),(R (R (R Z4865 u8 8) u72 72) u124 124),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z1849,(R Z5699 u124 124),Z1849,Z1849⟩,⟨Z2681,Z6814,Z2681,Z2681⟩,⟨Z3724,Z7762,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u84 84),(R (R Z4012 u8 8) u72 72),(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨(R u90 Z1353 90),(R Z5026 u124 124),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2086,(R (R Z5871 u120 120) u127 127),Z2086,Z2086⟩,⟨Z2960,Z7403,Z2960,Z2960⟩⟩,⟨⟨Z565,(R Z4588 u127 127),Z565,Z565⟩,⟨Z1505,Z5279,Z1505,Z1505⟩,⟨(R u107 Z2273 107),Z6402,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3268,Z7508,Z3268,Z3268⟩⟩,⟨⟨Z979,(R (R (R Z4790 u8 8) u72 72) u84 84),Z979,Z979⟩,⟨(R u16 Z1645 16),Z5523,(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨Z2522,Z6626,Z2522,Z2522⟩,⟨Z3553,(R Z7643 u94 94),Z3553,Z3553⟩⟩,⟨⟨Z1173,(R (R Z4881 u8 8) u72 72),Z1173,Z1173⟩,⟨Z1882,(R Z5724 u127 127),Z1882,Z1882⟩,⟨(R u22 Z2749 22),(R Z6851 u94 94),(R u22 Z2749 22),(R u22 Z2749 22)⟩,⟨Z3797,(R Z7788 u94 94),Z3797,Z3797⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3820,(R Z7793 u94 94),(R u1 Z18 1)⟩,⟨Z1178,(R (R (R Z4886 u8 8) u72 72) u124 124),Z1178,Z1178⟩,⟨Z1887,(R Z5734 u120 120),Z1887,Z1887⟩,⟨Z2777,Z6857,Z2777,Z2777⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R (R Z4020 u8 8) u72 72),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R (R u90 Z1359 90) u94 94),Z5034,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2102,Z5978,Z2102,Z2102⟩,⟨(R u90 Z2979 90),Z7411,(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R u16 Z584 16),(R Z4612 u124 124),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R Z1513 u94 94),(R Z5284 u127 127),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2300 45),(R Z6414 u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3273,Z7526,Z3273,Z3273⟩⟩,⟨⟨(R Z984 u84 84),(R (R (R (R Z4795 u8 8) u72 72) u84 84) u120 120),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1669,Z5532,Z1669,Z1669⟩,⟨(R u49 Z2527 49),Z6688,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3585,(R Z7652 u94 94),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3858,Z7837,(R u1 Z37 1)⟩,⟨Z1195,(R (R (R (R Z4902 u8 8) u72 72) u124 124) u127 127),Z1195,Z1195⟩,⟨(R Z1965 u6 6),(R Z5779 u120 120),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R (R Z2834 u120 120) u127 127),Z7069,(R (R Z2834 u120 120) u127 127),(R (R Z2834 u120 120) u127 127)⟩⟩,⟨⟨Z345,(R (R Z4042 u8 8) u72 72),Z345,Z345⟩,⟨Z1391,(R Z5056 u127 127),Z1391,Z1391⟩,⟨(R Z2202 u110 110),Z6120,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z3074,Z7430,Z3074,Z3074⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4696 u120 120),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1578,(R Z5330 u84 84),Z1578,Z1578⟩,⟨(R u109 Z2327 109),(R Z6458 u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),(R Z7569 u94 94),(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z1002,(R (R Z4838 u8 8) u72 72),Z1002,Z1002⟩,⟨Z1755,Z5564,Z1755,Z1755⟩,⟨(R u49 Z2576 49),Z6781,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3639,Z7683,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z88,Z3880,Z88,Z88⟩,⟨(R Z1226 u8 8),(R Z4945 u84 84),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2015,(R Z5812 u120 120),Z2015,Z2015⟩,⟨Z2851,Z7114,Z2851,Z2851⟩⟩,⟨⟨(R Z483 u26 26),(R Z4296 u84 84),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1420,Z5228,Z1420,Z1420⟩,⟨(R u107 Z2228 107),(R Z6314 u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3158,(R Z7458 u94 94),Z3158,Z3158⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4742 u8 8) u72 72),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1597,(R (R Z5378 u84 84) u120 120),Z1597,Z1597⟩,⟨(R u16 Z2455 16),(R Z6536 u94 94),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3388,Z7593,Z3388,Z3388⟩⟩,⟨⟨(R Z1093 u86 86),(R (R Z4854 u8 8) u72 72),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨(R u107 Z1815 107),Z5657,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2647,Z6801,Z2647,Z2647⟩,⟨Z3707,(R Z7738 u94 94),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z141,(R (R Z3995 u8 8) u72 72),Z141,Z141⟩,⟨Z1293,(R Z5001 u127 127),Z1293,Z1293⟩,⟨Z2052,(R Z5860 u124 124),Z2052,Z2052⟩,⟨Z2916,(R Z7229 u94 94),Z2916,Z2916⟩⟩,⟨⟨(R u43 Z531 43),Z4520,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R Z1464 u84 84) u124 124),Z5262,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u43 Z2245 43),Z6356,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R (R Z3210 u94 94) u110 110),Z7484,(R (R Z3210 u94 94) u110 110),(R (R Z3210 u94 94) u110 110)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4777 u8 8) u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1625,(R (R Z5408 u84 84) u120 120),Z1625,Z1625⟩,⟨(R u113 Z2510 113),(R Z6586 u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3495,Z7619,Z3495,Z3495⟩⟩,⟨⟨Z1151,(R (R Z4870 u8 8) u72 72),Z1151,Z1151⟩,⟨Z1858,Z5708,Z1858,Z1858⟩,⟨(R u113 Z2708 113),Z6824,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3758,(R Z7771 u94 94),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3826,Z7798,(R u65 Z22 65)⟩,⟨Z1182,(R (R (R Z4890 u8 8) u72 72) u120 120),Z1182,Z1182⟩,⟨(R u45 Z1892 45),(R Z5743 u120 120),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R (R Z2784 u86 86) u120 120),Z6869,(R (R Z2784 u86 86) u120 120),(R (R Z2784 u86 86) u120 120)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4026 u8 8) u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1365,Z5042,Z1365,Z1365⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5996 u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u43 Z3005 43),Z7415,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z599,Z4628,Z599,Z599⟩,⟨(R Z1517 u94 94),Z5293,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2308 45),Z6422,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3277,(R Z7535 u94 94),Z3277,Z3277⟩⟩,⟨⟨Z990,(R (R Z4814 u8 8) u72 72),Z990,Z990⟩,⟨(R (R Z1675 u80 80) u94 94),Z5546,(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R u49 Z2531 49),Z6705,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3606,(R Z7656 u94 94),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3862,Z7844,(R u1 Z44 1)⟩,⟨Z1199,Z4930,Z1199,Z1199⟩,⟨(R Z1969 u6 6),(R (R Z5783 u120 120) u124 124),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R (R Z2838 u120 120) u127 127),Z7076,(R (R Z2838 u120 120) u127 127),(R (R Z2838 u120 120) u127 127)⟩⟩,⟨⟨(R Z349 u72 72),(R (R (R Z4047 u8 8) u72 72) u127 127),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1395,(R Z5199 u84 84),Z1395,Z1395⟩,⟨(R Z2206 u110 110),Z6156,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z3078,Z7436,Z3078,Z3078⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4712 u120 120) u124 124),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1582,(R Z5352 u84 84),Z1582,Z1582⟩,⟨(R u45 Z2332 45),Z6472,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3322,Z7574,Z3322,Z3322⟩⟩,⟨⟨Z1006,(R (R Z4842 u8 8) u72 72),Z1006,Z1006⟩,⟨Z1772,Z5572,Z1772,Z1772⟩,⟨(R u113 Z2603 113),Z6787,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3653,Z7692,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3884,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R Z4949 u84 84) u124 124),(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,⟨Z2021,(R Z5828 u120 120),Z2021,Z2021⟩,⟨Z2856,(R Z7141 u94 94),Z2856,Z2856⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z4400,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1430,(R Z5234 u127 127),Z1430,Z1430⟩,⟨(R u107 Z2233 107),Z6326,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3176,Z7463,Z3176,Z3176⟩⟩,⟨⟨(R u16 Z783 16),(R (R Z4746 u8 8) u72 72),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1603,(R Z5385 u84 84),Z1603,Z1603⟩,⟨(R (R Z2483 u80 80) u110 110),Z6552,(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,⟨Z3432,(R Z7598 u94 94),Z3432,Z3432⟩⟩,⟨⟨(R u22 Z1099 22),(R (R (R Z4858 u8 8) u72 72) u127 127),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨(R u107 Z1828 107),(R Z5671 u127 127),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2652,Z6807,Z2652,Z2652⟩,⟨Z3713,Z7744,Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z165,(R (R Z4004 u8 8) u72 72),Z165,Z165⟩,⟨(R u90 Z1337 90),Z5006,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2060,(R Z5864 u120 120),Z2060,Z2060⟩,⟨(R u113 Z2937 113),(R Z7264 u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4552 u127 127),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1471,(R Z5267 u127 127),Z1471,Z1471⟩,⟨(R u43 Z2249 43),Z6372,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3235,(R Z7492 u94 94),Z3235,Z3235⟩⟩,⟨⟨(R (R Z932 u84 84) u86 86),(R (R (R Z4781 u8 8) u72 72) u124 124),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨(R u16 Z1631 16),(R (R (R Z5412 u84 84) u120 120) u124 124),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u113 Z2514 113),(R Z6597 u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3501,Z7626,Z3501,Z3501⟩⟩,⟨⟨Z1159,(R (R Z4874 u8 8) u72 72),Z1159,Z1159⟩,⟨Z1870,(R Z5714 u124 124),Z1870,Z1870⟩,⟨(R u113 Z2718 113),Z6834,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3763,(R Z7778 u94 94),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3830,Z7814,(R u65 Z26 65)⟩,⟨Z1186,(R (R (R Z4894 u8 8) u72 72) u120 120),Z1186,Z1186⟩,⟨(R u109 Z1924 109),(R (R Z5747 u120 120) u124 124),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2789,Z6873,Z2789,Z2789⟩⟩,⟨⟨Z300,(R (R Z4031 u8 8) u72 72),Z300,Z300⟩,⟨Z1377,(R Z5047 u120 120),Z1377,Z1377⟩,⟨Z2172,Z6007,Z2172,Z2172⟩,⟨(R u107 Z3045 107),Z7420,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4648 u127 127),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u22 Z1528 22),(R Z5302 u127 127),(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨(R u45 Z2312 45),Z6434,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3281,Z7542,Z3281,Z3281⟩⟩,⟨⟨Z994,(R (R Z4818 u8 8) u72 72),Z994,Z994⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5551,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2551 113),Z6742,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3616,Z7663,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3868,Z7850,(R u65 Z64 65)⟩,⟨(R u22 Z1203 22),Z4935,(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨(R u70 Z1982 70),(R Z5788 u127 127),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2843,(R Z7086 u94 94),Z2843,Z2843⟩⟩,⟨⟨(R u65 Z434 65),Z4100,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1407,(R Z5203 u84 84),Z1407,Z1407⟩,⟨(R u43 Z2214 43),Z6296,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u45 Z3115 45),Z7448,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (R Z4728 u124 124) u127 127),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1586,(R (R Z5359 u84 84) u120 120),Z1586,Z1586⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6482,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3327,Z7578,Z3327,Z3327⟩⟩,⟨⟨Z1042,(R (R (R Z4846 u8 8) u72 72) u124 124),Z1042,Z1042⟩,⟨Z1780,(R Z5577 u120 120),Z1780,Z1780⟩,⟨(R u113 Z2614 113),Z6792,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3671,(R Z7704 u94 94),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z3974 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1276 u26 26),Z4973,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2043,(R (R Z5832 u120 120) u124 124),Z2043,Z2043⟩,⟨Z2861,Z7168,Z2861,Z2861⟩⟩,⟨⟨(R u90 Z499 90),Z4472,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R Z1434 u26 26),Z5253,(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u107 Z2237 107),Z6334,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3182,Z7474,Z3182,Z3182⟩⟩,⟨⟨(R u16 (R Z800 u14 14) 16),(R (R (R Z4750 u8 8) u72 72) u127 127),(R u16 (R Z800 u14 14) 16),(R u16 (R Z800 u14 14) 16)⟩,⟨Z1610,(R Z5390 u84 84),Z1610,Z1610⟩,⟨(R u49 Z2490 49),Z6566,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3439,(R Z7602 u94 94),Z3439,Z3439⟩⟩,⟨⟨(R u22 Z1106 22),(R (R Z4862 u8 8) u72 72),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z1840,(R Z5694 u120 120),Z1840,Z1840⟩,⟨(R (R Z2678 u84 84) u124 124),Z6811,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,⟨Z3719,Z7755,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4009 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u90 Z1347 90),Z5016,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2076,(R Z5868 u127 127),Z2076,Z2076⟩,⟨Z2949,Z7399,Z2949,Z2949⟩⟩,⟨⟨(R u107 Z557 107),(R Z4580 u124 124),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1490,Z5271,Z1490,Z1490⟩,⟨(R u107 Z2269 107),Z6390,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3265,Z7502,Z3265,Z3265⟩⟩,⟨⟨Z959,(R (R (R Z4787 u8 8) u72 72) u84 84),Z959,Z959⟩,⟨(R u16 Z1639 16),(R (R (R Z5416 u84 84) u124 124) u127 127),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u113 Z2518 113),Z6612,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3528,Z7632,Z3528,Z3528⟩⟩,⟨⟨Z1164,(R (R Z4878 u8 8) u72 72),Z1164,Z1164⟩,⟨Z1879,Z5720,Z1879,Z1879⟩,⟨(R u113 Z2726 113),Z6844,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3793,(R Z7784 u94 94),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3843,Z7829,(R u65 Z30 65)⟩,⟨Z1190,(R (R (R (R Z4898 u8 8) u72 72) u120 120) u124 124),Z1190,Z1190⟩,⟨Z1943,(R Z5757 u120 120),Z1943,Z1943⟩,⟨Z2807,Z6879,Z2807,Z2807⟩⟩,⟨⟨Z341,(R (R (R Z4036 u8 8) u72 72) u120 120),Z341,Z341⟩,⟨Z1383,(R (R Z5051 u120 120) u124 124),Z1383,Z1383⟩,⟨Z2177,Z6110,Z2177,Z2177⟩,⟨Z3065,(R Z7425 u94 94),Z3065,Z3065⟩⟩,⟨⟨(R Z617 u80 80),(R Z4684 u124 124),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1573,(R (R Z5309 u120 120) u127 127),Z1573,Z1573⟩,⟨(R u109 Z2323 109),Z6442,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3306,Z7557,Z3306,Z3306⟩⟩,⟨⟨Z998,(R (R (R Z4822 u8 8) u72 72) u120 120),Z998,Z998⟩,⟨Z1731,Z5557,Z1731,Z1731⟩,⟨(R u113 Z2555 113),Z6758,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3632,Z7678,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3876,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u22 Z1212 22),(R Z4941 u84 84),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z1996,Z5802,Z1996,Z1996⟩,⟨Z2847,Z7102,Z2847,Z2847⟩⟩,⟨⟨Z455,(R Z4120 u127 127),Z455,Z455⟩,⟨Z1411,(R (R Z5207 u84 84) u127 127),Z1411,Z1411⟩,⟨(R u43 Z2224 43),Z6304,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u109 Z3141 109),(R Z7453 u94 94),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨Z750,(R (R Z4737 u8 8) u72 72),Z750,Z750⟩,⟨Z1590,(R (R Z5370 u84 84) u124 124),Z1590,Z1590⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6518,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3339,Z7587,Z3339,Z3339⟩⟩,⟨⟨Z1083,(R (R Z4850 u8 8) u72 72),Z1083,Z1083⟩,⟨(R u43 Z1789 43),(R (R Z5583 u120 120) u127 127),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2633,Z6796,Z2633,Z2633⟩,⟨Z3680,(R Z7733 u94 94),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z3984 u8 8) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u90 Z1283 90),Z4993,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2048,(R Z5853 u120 120),Z2048,Z2048⟩,⟨Z2865,(R Z7193 u94 94),Z2865,Z2865⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z4508,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u90 Z1440 90),Z5258,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u107 Z2241 107),Z6346,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3195,Z7479,Z3195,Z3195⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4773 u8 8) u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1621 u127 127),(R (R Z5402 u84 84) u127 127),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u113 Z2506 113),(R Z6578 u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3469,Z7607,Z3469,Z3469⟩⟩,⟨⟨(R u22 (R Z1118 u6 6) 22),(R (R Z4866 u8 8) u72 72),(R u22 (R Z1118 u6 6) 22),(R u22 (R Z1118 u6 6) 22)⟩,⟨Z1850,(R Z5701 u127 127),Z1850,Z1850⟩,⟨(R u49 Z2682 49),Z6817,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3733,Z7763,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4015 u8 8) u72 72),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R u90 Z1354 90) u94 94),(R Z5028 u127 127),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R (R Z2098 u72 72) u120 120),(R (R Z5872 u124 124) u127 127),(R (R Z2098 u72 72) u120 120),(R (R Z2098 u72 72) u120 120)⟩,⟨(R Z2968 u26 26),Z7405,(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u16 Z571 16),Z4592,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1506,Z5280,Z1506,Z1506⟩,⟨(R u107 Z2275 107),Z6404,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3269,Z7517,Z3269,Z3269⟩⟩,⟨⟨Z980,(R (R (R Z4791 u8 8) u72 72) u84 84),Z980,Z980⟩,⟨Z1647,Z5526,Z1647,Z1647⟩,⟨(R u49 Z2523 49),Z6654,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3572,Z7645,Z3572,Z3572⟩⟩,⟨⟨Z1174,(R (R (R Z4882 u8 8) u72 72) u127 127),Z1174,Z1174⟩,⟨Z1883,Z5727,Z1883,Z1883⟩,⟨(R u22 Z2750 22),(R Z6852 u94 94),(R u22 Z2750 22),(R u22 Z2750 22)⟩,⟨Z3799,(R Z7789 u94 94),Z3799,Z3799⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28665 ok28665)
