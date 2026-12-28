import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s32997 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 206095) (lf 9019454977500208) (lf 3589)) (node (lf 23129574020) (lf 12526303603728) (lf 23129574020) (lf 23129574020)) (node (lf 16257413673) (lf 6767929756511278) (lf 16257413673) (lf 16257413673)) (node (lf 114393) (lf 8174062599686152) (lf 114393) (lf 114393))) (node (node (lf 20573393543) (lf 202053) (lf 16242520913976) (lf 20573393543)) (node (lf 31317117577) (lf 12802238998552) (lf 31317117577) (lf 31317117577)) (node (lf 25684700831) (lf 47749174) (lf 25684700831) (lf 25684700831)) (node (lf 34418834640) (lf 5780426573490190) (lf 34418834640) (lf 34418834640))) (node (node (lf 7259959083474570) (lf 209281) (lf 8319482677219408) (lf 7259959083474570)) (node (lf 25682075307) (lf 23395327006) (lf 25682075307) (lf 25682075307)) (node (lf 9816541705) (lf 14523467587592) (lf 9816541705) (lf 9816541705)) (node (lf 16042568028328) (lf 11429460593700) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 7656974857) (lf 55617603) (lf 7656974857) (lf 7656974857)) (node (lf 15718443571) (lf 44066856) (lf 15718443571) (lf 15718443571)) (node (lf 27836386959) (lf 28366108720) (lf 27836386959) (lf 27836386959)) (node (lf 8813030826419378) (lf 8174478943081510) (lf 8813030826419378) (lf 8813030826419378)))) (node (node (node (lf 75403) (lf 204069) (lf 16791205083184) (lf 75403)) (node (lf 24606232199) (lf 7895062595801104) (lf 24606232199) (lf 24606232199)) (node (lf 8471737907) (lf 13218583964724) (lf 8471737907) (lf 8471737907)) (node (lf 23374409) (lf 7330049980126216) (lf 23374409) (lf 23374409))) (node (node (lf 7048439728771718) (lf 212309) (lf 8390123078604856) (lf 7048439728771718)) (node (lf 10492233332311050) (lf 7049676660438040) (lf 10492233332311050) (lf 10492233332311050)) (node (lf 8740172337) (lf 14181197191226) (lf 8740172337) (lf 8740172337)) (node (lf 124651) (lf 8175437794537486) (lf 124651) (lf 124651))) (node (node (lf 46473871) (lf 13764315334168) (lf 46473871) (lf 46473871)) (node (lf 32128196263) (lf 7893827524258846) (lf 32128196263) (lf 32128196263)) (node (lf 29180138181) (lf 15349981936654) (lf 29180138181) (lf 29180138181)) (node (lf 65918635) (lf 9018903611069476) (lf 65918635) (lf 65918635))) (node (node (lf 15482395) (lf 20438855696) (lf 15482395) (lf 15482395)) (node (lf 15717386773) (lf 15415736571944) (lf 15717386773) (lf 15717386773)) (node (lf 25469519) (lf 14525357653042) (lf 25469519) (lf 25469519)) (node (lf 17345866345) (lf 14315952306214) (lf 17345866345) (lf 17345866345)))) (node (node (node (lf 84613) (lf 208171) (lf 12668290232370) (lf 84613)) (node (lf 7663276583) (lf 11840996260888) (lf 7663276583) (lf 7663276583)) (node (lf 17205419664554) (lf 25801293876) (lf 17205419664554) (lf 17205419664554)) (node (lf 48733) (lf 12662653087752) (lf 48733) (lf 48733))) (node (node (lf 88721) (lf 197987) (lf 15970863194172) (lf 88721)) (node (lf 31856089771) (lf 15413589088280) (lf 31856089771) (lf 31856089771)) (node (lf 34410429616) (lf 27699223616) (lf 34410429616) (lf 34410429616)) (node (lf 61196997) (lf 8174064210298900) (lf 61196997) (lf 61196997))) (node (node (lf 47003283) (lf 30115977312) (lf 47003283) (lf 47003283)) (node (lf 17064465) (lf 25811255326) (lf 17064465) (lf 17064465)) (node (lf 104011) (lf 14525353983012) (lf 104011) (lf 104011)) (node (lf 32139484334) (lf 9019453366887460) (lf 32139484334) (lf 32139484334))) (node (node (lf 25677346447) (lf 6766963657297936) (lf 25677346447) (lf 25677346447)) (node (lf 33201943223) (lf 45150260) (lf 33201943223) (lf 33201943223)) (node (lf 30253879953) (lf 15972899016766) (lf 30253879953) (lf 30253879953)) (node (lf 67499757) (lf 9019316733239338) (lf 67499757) (lf 67499757)))) (node (node (node (lf 52240007) (lf 198973) (lf 8175854943239218) (lf 52240007)) (node (lf 5335924988247821320) (lf 7892864646271000) (lf 5335924988247821320) (lf 5335924988247821320)) (node (lf 8740695583) (lf 58769460) (lf 8740695583) (lf 8740695583)) (node (lf 25475661) (lf 17610473240584) (lf 25475661) (lf 25475661))) (node (node (lf 27821153931) (lf 219505) (lf 8176268870715454) (lf 27821153931)) (node (lf 14911036967) (lf 22590017566) (lf 14911036967) (lf 14911036967)) (node (lf 15696547384002) (lf 15421642156108) (lf 15696547384002) (lf 15696547384002)) (node (lf 61197991) (lf 8597651068055572) (lf 61197991) (lf 61197991))) (node (node (lf 8139287) (lf 14594751899712) (lf 8139287) (lf 8139287)) (node (lf 7933291059) (lf 13217269055528) (lf 7933291059) (lf 7933291059)) (node (lf 11688645606021706) (lf 14523476500522) (lf 11688645606021706) (lf 11688645606021706)) (node (lf 33872433) (lf 17614231336996) (lf 33872433) (lf 33872433))) (node (node (lf 25461265) (lf 7259957187075088) (lf 25461265) (lf 25461265)) (node (lf 8739122741) (lf 30109909068) (lf 8739122741) (lf 8739122741)) (node (lf 6128983214411523092) (lf 17624188387438) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 201607) (lf 8175853869497386) (lf 201607) (lf 201607))))) (node (node (node (node (lf 9735) (lf 210195) (lf 7331017421516848) (lf 9735)) (node (lf 30646815364) (lf 12801169978384) (lf 30646815364) (lf 30646815364)) (node (lf 5624718865320142888) (lf 7261198164197422) (lf 5624718865320142888) (lf 5624718865320142888)) (node (lf 108231) (lf 5992768952880136) (lf 108231) (lf 108231))) (node (node (lf 27017941639) (lf 211273) (lf 6909218343910456) (lf 27017941639)) (node (lf 31321313929) (lf 14588952209432) (lf 31321313929) (lf 31321313929)) (node (lf 13219823971502) (lf 28501911606) (lf 13219823971502) (lf 13219823971502)) (node (lf 54887) (lf 11426507803662) (lf 54887) (lf 54887))) (node (node (lf 4464137) (lf 13423689620496) (lf 8601369972890704) (lf 4464137)) (node (lf 23802498703) (lf 13765120649246) (lf 23802498703) (lf 23802498703)) (node (lf 14112033289) (lf 12662662262792) (lf 14112033289) (lf 14112033289)) (node (lf 120427) (lf 8314941286140964) (lf 120427) (lf 120427))) (node (node (lf 24870465173) (lf 99960) (lf 24870465173) (lf 24870465173)) (node (lf 7126927893) (lf 25008567336) (lf 7126927893) (lf 7126927893)) (node (lf 7825252091006094) (lf 14526162438192) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 16271059509) (lf 8174891259944998) (lf 16271059509) (lf 16271059509)))) (node (node (node (lf 68101) (lf 200999) (lf 8386960908909616) (lf 68101)) (node (lf 31052357287) (lf 15412515346448) (lf 31052357287) (lf 31052357287)) (node (lf 16524801587) (lf 15417615608884) (lf 16524801587) (lf 16524801587)) (node (lf 31769177) (lf 12112897269768) (lf 31769177) (lf 31769177))) (node (node (lf 73355) (lf 217431) (lf 9023991536740408) (lf 73355)) (node (lf 23533541003) (lf 12802255254552) (lf 23533541003) (lf 23533541003)) (node (lf 17331157553) (lf 48797754) (lf 17331157553) (lf 17331157553)) (node (lf 117349) (lf 15962004813838) (lf 117349) (lf 117349))) (node (node (lf 28097979023) (lf 15419375140888) (lf 28097979023) (lf 28097979023)) (node (lf 8386960926004390) (lf 7049677465744414) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 29178038921) (lf 14522665423892) (lf 29178038921) (lf 29178038921)) (node (lf 62248621) (lf 6697147352768548) (lf 62248621) (lf 62248621))) (node (node (lf 95899) (lf 6414432739015696) (lf 95899) (lf 95899)) (node (lf 7664854567) (lf 15415742873640) (lf 7664854567) (lf 7664854567)) (node (lf 21273161) (lf 15972897443896) (lf 21273161) (lf 21273161)) (node (lf 6777925770117435480) (lf 16789862905894) (lf 6777925770117435480) (lf 6777925770117435480)))) (node (node (node (lf 51726981) (lf 203057) (lf 8175442626375730) (lf 51726981)) (node (lf 14107824679) (lf 6766277536267288) (lf 14107824679) (lf 14107824679)) (node (lf 8809174868251802) (lf 52465716) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 6237280849675981850) (lf 8175436989231112) (lf 6237280849675981850) (lf 6237280849675981850))) (node (node (lf 10607664651) (lf 199017) (lf 17620136927292) (lf 10607664651)) (node (lf 46488229) (lf 7895888303269912) (lf 46488229) (lf 46488229)) (node (lf 101059) (lf 30115151936) (lf 101059) (lf 101059)) (node (lf 62245541) (lf 6907839122527252) (lf 62245541) (lf 62245541))) (node (node (lf 11422413333) (lf 13426113413166) (lf 11422413333) (lf 11422413333)) (node (lf 25950510761) (lf 26885001246) (lf 25950510761) (lf 25950510761)) (node (lf 61710027) (lf 17622159654948) (lf 61710027) (lf 61710027)) (node (lf 29153873) (lf 8175440747327524) (lf 29153873) (lf 29153873))) (node (node (lf 15281266963598) (lf 11564230922256) (lf 15281266963598) (lf 15281266963598)) (node (lf 25683650199) (lf 24472776758) (lf 25683650199) (lf 25683650199)) (node (lf 15421268398224) (lf 17622168043588) (lf 15421268398224) (lf 15421268398224)) (node (lf 67237100) (lf 8315766725174314) (lf 67237100) (lf 67237100)))) (node (node (node (lf 70153) (lf 207165) (lf 9020279879662642) (lf 70153)) (node (lf 31317118629) (lf 12804947997720) (lf 31317118629) (lf 31317118629)) (node (lf 8471207455) (lf 7471893155181622) (lf 8471207455) (lf 8471207455)) (node (lf 48671) (lf 8386955540200456) (lf 48671) (lf 48671))) (node (node (lf 27824824975) (lf 203659) (lf 9021518440865854) (lf 27824824975)) (node (lf 8468059687) (lf 13217266434078) (lf 8468059687) (lf 8468059687)) (node (lf 15696546595972) (lf 61516) (lf 15696546595972) (lf 15696546595972)) (node (lf 60657319) (lf 14313536387092) (lf 60657319) (lf 60657319))) (node (node (lf 41759383) (lf 26894702664) (lf 41759383) (lf 41759383)) (node (lf 5516420680164066322) (lf 6767379195386920) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 14919441935) (lf 14525355555882) (lf 14919441935) (lf 14919441935)) (node (lf 27566641) (lf 8316590553594916) (lf 27566641) (lf 27566641))) (node (node (lf 18979) (lf 12801165256720) (lf 18979) (lf 18979)) (node (lf 8739122713) (lf 54089806) (lf 8739122713) (lf 8739122713)) (node (lf 32940337813) (lf 8383657005292552) (lf 32940337813) (lf 32940337813)) (node (lf 209815) (lf 8600952555753514) (lf 209815) (lf 209815))))) (node (node (node (node (lf 4650039322884967428) (lf 218393) (lf 8597654826151984) (lf 4650039322884967428)) (node (lf 5298136284355380230) (lf 25002275856) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 24878338713) (lf 26889195566) (lf 24878338713) (lf 24878338713)) (node (lf 126687) (lf 6696456399899656) (lf 126687) (lf 126687))) (node (node (lf 22722978441) (lf 211277) (lf 8177092699136056) (lf 22722978441)) (node (lf 8175441434724488) (lf 6767926803721240) (lf 8175441434724488) (lf 8175441434724488)) (node (lf 13150432353438) (lf 13219123986490) (lf 13150432353438) (lf 13150432353438)) (node (lf 6381115388755739682) (lf 8385994272825358) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 21242383) (lf 26210244624) (lf 21242383) (lf 21242383)) (node (lf 32124526223) (lf 15414394382366) (lf 32124526223) (lf 32124526223)) (node (lf 5912387943877872648) (lf 15352396292104) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 28087851) (lf 6274522567693348) (lf 28087851) (lf 28087851))) (node (node (lf 29173822089) (lf 10464701460496) (lf 29173822089) (lf 29173822089)) (node (lf 8202250773) (lf 7472303592996904) (lf 8202250773) (lf 8202250773)) (node (lf 107089) (lf 16246162642992) (lf 107089) (lf 107089)) (node (lf 64349909) (lf 7330603762476070) (lf 64349909) (lf 64349909)))) (node (node (node (lf 9710085) (lf 208167) (lf 9020691928090672) (lf 9710085)) (node (lf 15828877659782) (lf 27686640656) (lf 15828877659782) (lf 15828877659782)) (node (lf 25684698795) (lf 13768878748724) (lf 25684698795) (lf 25684698795)) (node (lf 31765017) (lf 8385993467518984) (lf 31765017) (lf 31765017))) (node (node (lf 44899979) (lf 217435) (lf 16380765699132) (lf 44899979)) (node (lf 25144678027) (lf 7894513913724952) (lf 25144678027) (lf 25144678027)) (node (lf 5769115597764849712) (lf 15418158792762) (lf 5769115597764849712) (lf 5769115597764849712)) (node (lf 27576869) (lf 8386956345506830) (lf 27576869) (lf 27576869))) (node (node (lf 28097979017) (lf 13426109218846) (lf 28097979017) (lf 28097979017)) (node (lf 8386960790473870) (lf 12803060560926) (lf 8386960790473870) (lf 8386960790473870)) (node (lf 31327621769) (lf 15346766466084) (lf 31327621769) (lf 31327621769)) (node (lf 29152847) (lf 6486178557617188) (lf 29152847) (lf 29152847))) (node (node (lf 49100435) (lf 10877024615440) (lf 49100435) (lf 49100435)) (node (lf 5588619561984091174) (lf 12805221676078) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 21273105) (lf 31730751548) (lf 21273105) (lf 21273105)) (node (lf 6777925770114281528) (lf 8177090283216934) (lf 6777925770114281528) (lf 6777925770114281528)))) (node (node (node (lf 10231303) (lf 212277) (lf 13080607619122) (lf 10231303)) (node (lf 14105727525) (lf 7469964983286808) (lf 14105727525) (lf 14105727525)) (node (lf 42429610554) (lf 38964) (lf 42429610554) (lf 42429610554)) (node (lf 108235) (lf 9019861925654536) (lf 108235) (lf 108235))) (node (node (lf 10615529999) (lf 199021) (lf 17623358165052) (lf 10615529999)) (node (lf 16241464267940) (lf 30104666136) (lf 16241464267940) (lf 16241464267940)) (node (lf 11428729413) (lf 26875041864) (lf 11428729413) (lf 11428729413)) (node (lf 118375) (lf 8174888844025876) (lf 118375) (lf 118375))) (node (node (lf 40184467) (lf 26894700596) (lf 40184467) (lf 40184467)) (node (lf 23801975441) (lf 7895889108576286) (lf 23801975441) (lf 23801975441)) (node (lf 10891859525) (lf 15349182918694) (lf 10891859525) (lf 10891859525)) (node (lf 29151793) (lf 9019865683750948) (lf 29151793) (lf 29151793))) (node (node (lf 17055257) (lf 14179335445520) (lf 17055257) (lf 17055257)) (node (lf 33201942183) (lf 48846906) (lf 33201942183) (lf 33201942183)) (node (lf 109267) (lf 17622171189328) (lf 109267) (lf 109267)) (node (lf 33878625) (lf 13079533877290) (lf 33878625) (lf 33878625)))) (node (node (node (lf 9808650761) (lf 205119) (lf 8600953629495346) (lf 9808650761)) (node (lf 24874667657) (lf 14591654406168) (lf 24874667657) (lf 24874667657)) (node (lf 11193036840655902) (lf 13218598649910) (lf 11193036840655902) (lf 11193036840655902)) (node (lf 115297) (lf 9020686559381512) (lf 115297) (lf 115297))) (node (node (lf 27829018251) (lf 215971) (lf 9023167708319806) (lf 27829018251)) (node (lf 14914706987) (lf 14591655979038) (lf 14914706987) (lf 14914706987)) (node (lf 54366919) (lf 15421648453716) (lf 54366919) (lf 54366919)) (node (lf 31773225) (lf 17612083853332) (lf 31773225) (lf 31773225))) (node (node (lf 48049811) (lf 27700010060) (lf 48049811) (lf 48049811)) (node (lf 25012299410) (lf 12529507526696) (lf 25012299410) (lf 25012299410)) (node (lf 6020685853485730830) (lf 16246161070122) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 12956659544530992) (lf 8599302482993188) (lf 12956659544530992) (lf 12956659544530992))) (node (node (lf 84517) (lf 14587878467600) (lf 84517) (lf 84517)) (node (lf 16255315481) (lf 58808416) (lf 16255315481) (lf 16255315481)) (node (lf 16796599297172) (lf 5851894024521736) (lf 16796599297172) (lf 16796599297172)) (node (lf 198921) (lf 9023989657692202) (lf 198921) (lf 198921))))) (node (node (node (node (lf 99973) (lf 206113) (lf 14317294483504) (lf 99973)) (node (lf 5299825684776764422) (lf 13213498376208) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 24878076056) (lf 28499814446) (lf 24878076056) (lf 24878076056)) (node (lf 126615) (lf 9018624975064072) (lf 126615) (lf 126615))) (node (node (lf 5921439234722948) (lf 215375) (lf 8319479455993912) (lf 5921439234722948)) (node (lf 14376787499) (lf 7893826718952472) (lf 14376787499) (lf 14376787499)) (node (lf 17071677) (lf 25818595386) (lf 17071677) (lf 17071677)) (node (lf 117443) (lf 7330600541250574) (lf 117443) (lf 117443))) (node (node (lf 10884489737) (lf 26210267152) (lf 10884489737) (lf 10884489737)) (node (lf 25681548943) (lf 6767927609027614) (lf 25681548943) (lf 25681548943)) (node (lf 27030030985) (lf 15346760698894) (lf 27030030985) (lf 27030030985)) (node (lf 62248619) (lf 7330053738222628) (lf 62248619) (lf 62248619))) (node (node (lf 7612489329617032) (lf 10464707751952) (lf 7612489329617032) (lf 7612489329617032)) (node (lf 15718443541) (lf 13766463885352) (lf 15718443541) (lf 15718443541)) (node (lf 10892384785) (lf 17622162800688) (lf 10892384785) (lf 10892384785)) (node (lf 31780407) (lf 7331016079339558) (lf 31780407) (lf 31780407)))) (node (node (node (lf 39129733) (lf 199979) (lf 8600953361059888) (lf 39129733)) (node (lf 6587436581) (lf 15412521648144) (lf 6587436581) (lf 6587436581)) (node (lf 33738815147) (lf 25789759540) (lf 33738815147) (lf 33738815147)) (node (lf 59093705) (lf 6697281033626632) (lf 59093705) (lf 59093705))) (node (node (lf 45425291) (lf 215393) (lf 15969252575292) (lf 45425291)) (node (lf 16103756617354) (lf 7472851201331224) (lf 16103756617354) (lf 16103756617354)) (node (lf 34544644785) (lf 26893914176) (lf 34544644785) (lf 34544644785)) (node (lf 30722597) (lf 6485214337452052) (lf 30722597) (lf 30722597))) (node (node (lf 4938833749578622995) (lf 51199006) (lf 4938833749578622995) (lf 4938833749578622995)) (node (lf 17064495) (lf 7261196016713758) (lf 17064495) (lf 17064495)) (node (lf 8177095005538440) (lf 14523743364132) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 32138698415) (lf 7330603494040612) (lf 32138698415) (lf 32138698415))) (node (node (lf 81439) (lf 21244165136) (lf 81439) (lf 81439)) (node (lf 24878343831) (lf 25009615924) (lf 24878343831) (lf 24878343831)) (node (lf 25469457) (lf 34415116348) (lf 25469457) (lf 25469457)) (node (lf 128699) (lf 8601226896791590) (lf 128699) (lf 128699)))) (node (node (node (lf 43848327) (lf 220471) (lf 16241715607602) (lf 43848327)) (node (lf 7663276553) (lf 11565286838296) (lf 7663276553) (lf 7663276553)) (node (lf 8740697655) (lf 15421642156084) (lf 8740697655) (lf 8740697655)) (node (lf 104091) (lf 15961199507464) (lf 104091) (lf 104091))) (node (node (lf 4865508142411944966) (lf 213361) (lf 16799526607932) (lf 4865508142411944966)) (node (lf 6589011471) (lf 7048440515153950) (lf 6589011471) (lf 6589011471)) (node (lf 5840189336398889988) (lf 30117249096) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 29150759) (lf 7330601346556948) (lf 29150759) (lf 29150759))) (node (node (lf 28628560517) (lf 14594749278262) (lf 28628560517) (lf 28628560517)) (node (lf 12186746441872) (lf 30106239006) (lf 12186746441872) (lf 12186746441872)) (node (lf 14654151237) (lf 15352404156454) (lf 14654151237) (lf 14654151237)) (node (lf 33872489) (lf 15964957603876) (lf 33872489) (lf 33872489))) (node (node (lf 25461279) (lf 11976529959952) (lf 25461279) (lf 25461279)) (node (lf 8668024526163094) (lf 26888695880) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 109141) (lf 17623358165075) (lf 109141) (lf 109141)) (node (lf 26405624660032) (lf 16240641865770) (lf 26405624660032) (lf 26405624660032)))) (node (node (node (lf 4758337232222555140) (lf 220481) (lf 9023990731434034) (lf 4758337232222555140)) (node (lf 23800924809) (lf 7259958260816920) (lf 23800924809) (lf 23800924809)) (node (lf 25954184879) (lf 13768354467894) (lf 25954184879) (lf 25954184879)) (node (lf 6345578553394901072) (lf 8599298724896776) (lf 6345578553394901072) (lf 6345578553394901072))) (node (node (lf 27829026447) (lf 199555) (lf 9023580025183294) (lf 27829026447)) (node (lf 14910508559) (lf 6415534129699870) (lf 14910508559) (lf 14910508559)) (node (lf 54365831) (lf 14521856968712) (lf 54365831) (lf 54365831)) (node (lf 31333388969) (lf 9023162071175188) (lf 31333388969) (lf 31333388969))) (node (node (lf 6414433838244998) (lf 99916) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 16655125669522) (lf 22568527912) (lf 16655125669522) (lf 16655125669522)) (node (lf 32132931271) (lf 17622161227818) (lf 32132931271) (lf 32132931271)) (node (lf 65923827) (lf 8601226628356132) (lf 65923827) (lf 65923827))) (node (node (lf 5263726380768838660) (lf 7049400708787216) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 7664325145) (lf 13217510221870) (lf 7664325145) (lf 7664325145)) (node (lf 60999) (lf 6485212726839304) (lf 60999) (lf 60999)) (node (lf 208137) (lf 6908392636441648) (lf 208137) (lf 208137)))))) (node (node (node (node (node (lf 5637) (lf 213265) (lf 12668021796912) (lf 5637)) (node (lf 30646816933) (lf 24465402896) (lf 30646816933) (lf 30646816933)) (node (lf 16257413657) (lf 24473267246) (lf 16257413657) (lf 16257413657)) (node (lf 111303) (lf 8385168833792008) (lf 111303) (lf 111303))) (node (node (lf 22720877191) (lf 206149) (lf 16379960391736) (lf 22720877191)) (node (lf 24876765833) (lf 13214557431832) (lf 24876765833) (lf 24876765833)) (node (lf 25684696735) (lf 27696602166) (lf 25684696735) (lf 25684696735)) (node (lf 17622443339984) (lf 6274107298039822) (lf 17622443339984) (lf 17622443339984))) (node (node (lf 7259959083474566) (lf 13420736819216) (lf 8389851421921360) (lf 7259959083474566)) (node (lf 23802500751) (lf 12528165349406) (lf 23802500751) (lf 23802500751)) (node (lf 14112034313) (lf 15348101308424) (lf 14112034313) (lf 14112034313)) (node (lf 16042568028328) (lf 6696460157996068) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 14955017) (lf 55674452) (lf 14955017) (lf 14955017)) (node (lf 8201201189) (lf 24471694376) (lf 8201201189) (lf 8201201189)) (node (lf 32132404879) (lf 29976721456) (lf 32132404879) (lf 32132404879)) (node (lf 125557) (lf 6274935152992294) (lf 125557) (lf 125557)))) (node (node (node (lf 99979) (lf 207141) (lf 17615841949744) (lf 99979)) (node (lf 31052354215) (lf 13763254194192) (lf 31052354215) (lf 31052354215)) (node (lf 8471737899) (lf 13768341875764) (lf 8471737899) (lf 8471737899)) (node (lf 31765077) (lf 8174474916549640) (lf 31765077) (lf 31765077))) (node (node (lf 7048439728771716) (lf 217429) (lf 8601229312710712) (lf 7048439728771716)) (node (lf 10492234942923786) (lf 12802243720216) (lf 10492234942923786) (lf 10492234942923786)) (node (lf 17070649) (lf 14593515624506) (lf 17070649) (lf 17070649)) (node (lf 120515) (lf 8597650262749198) (lf 120515) (lf 120515))) (node (node (lf 54862479) (lf 13764315350552) (lf 54862479) (lf 54862479)) (node (lf 32123997839) (lf 12528182651934) (lf 32123997839) (lf 32123997839)) (node (lf 31327621829) (lf 16385203297294) (lf 31327621829) (lf 31327621829)) (node (lf 61707947) (lf 6274934884556836) (lf 61707947) (lf 61707947))) (node (node (lf 81563) (lf 5921851526102032) (lf 81563) (lf 81563)) (node (lf 5552519983500118036) (lf 44079144) (lf 5552519983500118036) (lf 5552519983500118036)) (node (lf 13040393745) (lf 17616110396978) (lf 13040393745) (lf 13040393745)) (node (lf 17345866297) (lf 15965226039334) (lf 17345866297) (lf 17345866297)))) (node (node (node (lf 100997) (lf 220463) (lf 6697698987634738) (lf 100997)) (node (lf 6587436553) (lf 6132958833949720) (lf 6587436553) (lf 6587436553)) (node (lf 17205419664538) (lf 50364468) (lf 17205419664538) (lf 17205419664538)) (node (lf 47691) (lf 6697693350490120) (lf 47691) (lf 47691))) (node (node (lf 88709) (lf 202083) (lf 16245742149692) (lf 88709)) (node (lf 45438629) (lf 20432590872) (lf 45438629) (lf 45438629)) (node (lf 34410426544) (lf 14594330372160) (lf 34410426544) (lf 34410426544)) (node (lf 61196965) (lf 8596276678510612) (lf 61196965) (lf 61196965))) (node (node (lf 7400970914441363) (lf 51206264) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 10700453750263824) (lf 13765121708062) (lf 10700453750263824) (lf 10700453750263824)) (node (lf 20748875) (lf 15349987703844) (lf 20748875) (lf 20748875)) (node (lf 32138435758) (lf 12666411184164) (lf 32138435758) (lf 32138435758))) (node (node (lf 25677344399) (lf 7048438636105744) (lf 25677344399) (lf 25677344399)) (node (lf 24878337687) (lf 88116) (lf 24878337687) (lf 24878337687)) (node (lf 30119664840) (lf 16246166313022) (lf 30119664840) (lf 30119664840)) (node (lf 65923821) (lf 6486179362923562) (lf 65923821) (lf 65923821)))) (node (node (node (lf 43855495) (lf 199997) (lf 8316592432643122) (lf 43855495)) (node (lf 23800925861) (lf 11565304664088) (lf 23800925861) (lf 23800925861)) (node (lf 8740691487) (lf 61492) (lf 8740691487) (lf 8740691487)) (node (lf 24422989) (lf 7331424369671176) (lf 24422989) (lf 24422989))) (node (node (lf 21378702983) (lf 200053) (lf 8317006360119358) (lf 21378702983)) (node (lf 8468585999) (lf 11980315843614) (lf 8468585999) (lf 8468585999)) (node (lf 14595424355460) (lf 55617612) (lf 14595424355460) (lf 14595424355460)) (node (lf 64872167) (lf 9019863536267284) (lf 64872167) (lf 64872167))) (node (node (lf 14430743) (lf 15419385626688) (lf 14430743) (lf 14430743)) (node (lf 15449483827) (lf 23129550888) (lf 15449483827) (lf 15449483827)) (node (lf 11688645605233732) (lf 14523744937002) (lf 11688645605233732) (lf 11688645605233732)) (node (lf 28615217) (lf 6909215659555876) (lf 28615217) (lf 28615217))) (node (node (lf 19804110994456) (lf 7893275889392656) (lf 19804110994456) (lf 19804110994456)) (node (lf 7664855593) (lf 45150284) (lf 7664855593) (lf 7664855593)) (node (lf 6128982939130169364) (lf 6483700898339848) (lf 6128982939130169364) (lf 6128982939130169364)) (node (lf 203659) (lf 8316591358901290) (lf 203659) (lf 203659))))) (node (node (node (node (lf 34311) (lf 205077) (lf 8175442357940272) (lf 34311)) (node (lf 85543) (lf 7471888054907920) (lf 85543) (lf 85543)) (node (lf 5624718865319612440) (lf 7894516866514990) (lf 5624718865319612440) (lf 5624718865319612440)) (node (lf 126675) (lf 6203875186985992) (lf 126675) (lf 126675))) (node (node (lf 27022135943) (lf 213321) (lf 7331430812122168) (lf 27022135943)) (node (lf 6486041818646664) (lf 15413589075992) (lf 6486041818646664) (lf 6486041818646664)) (node (lf 13219823971486) (lf 15417621921846) (lf 13219823971486) (lf 13219823971486)) (node (lf 58983) (lf 11701385712654) (lf 58983) (lf 58983))) (node (node (lf 6581132809) (lf 26210232336) (lf 9023582441102416) (lf 6581132809)) (node (lf 32124526247) (lf 21226350622) (lf 32124526247) (lf 32124526247)) (node (lf 14114132489) (lf 15349175054344) (lf 14114132489) (lf 14114132489)) (node (lf 29153899) (lf 8385310030842916) (lf 29153899) (lf 29153899))) (node (node (lf 24870465161) (lf 5569595485728784) (lf 24870465161) (lf 24870465161)) (node (lf 15717393957) (lf 7050091124785192) (lf 15717393957) (lf 15717393957)) (node (lf 8389164252632206) (lf 15350796159024) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 13096848487663668) (lf 6486178826052646) (lf 13096848487663668) (lf 13096848487663668)))) (node (node (node (lf 5509637) (lf 202023) (lf 8598067143015472) (lf 5509637)) (node (lf 31052353159) (lf 19358849040) (lf 31052353159) (lf 31052353159)) (node (lf 8202769947) (lf 24459111476) (lf 8202769947) (lf 8202769947)) (node (lf 25473561) (lf 6697143594672136) (lf 25473561) (lf 25473561))) (node (node (lf 79499) (lf 218455) (lf 14319173532732) (lf 79499)) (node (lf 31587130027) (lf 25004373016) (lf 31587130027) (lf 31587130027)) (node (lf 33849917) (lf 7895892866672698) (lf 33849917) (lf 33849917)) (node (lf 28627557) (lf 16236883769358) (lf 28627557) (lf 28627557))) (node (node (lf 46473865) (lf 26212364312) (lf 46473865) (lf 46473865)) (node (lf 8385998717799566) (lf 12803049026590) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 31325522569) (lf 14523739169812) (lf 31325522569) (lf 31325522569)) (node (lf 62245549) (lf 8174890991509540) (lf 62245549) (lf 62245549))) (node (node (lf 41760403) (lf 6555170228419600) (lf 41760403) (lf 41760403)) (node (lf 8470687271) (lf 30108860456) (lf 8470687271) (lf 8470687271)) (node (lf 10891858449) (lf 29980392508) (lf 10891858449) (lf 10891858449)) (node (lf 6777925770117435448) (lf 17614499772454) (lf 6777925770117435448) (lf 6777925770117435448)))) (node (node (node (lf 69127) (lf 197939) (lf 8316180115779634) (lf 69127)) (node (lf 14103629321) (lf 7047752515075096) (lf 14103629321) (lf 14103629321)) (node (lf 8740173365) (lf 27669338164) (lf 8740173365) (lf 8740173365)) (node (lf 114379) (lf 8316174478635016) (lf 114379) (lf 114379))) (node (node (lf 4165213703) (lf 201065) (lf 16248963387452) (lf 4165213703)) (node (lf 31856089765) (lf 14588961663000) (lf 31856089765) (lf 31856089765)) (node (lf 102083) (lf 50393152) (lf 102083) (lf 102083)) (node (lf 64342725) (lf 6274932737073172) (lf 64342725) (lf 64342725))) (node (node (lf 9714463336047620) (lf 51207214) (lf 9714463336047620) (lf 9714463336047620)) (node (lf 23802499729) (lf 21237897246) (lf 23802499729) (lf 23802499729)) (node (lf 54367883) (lf 14522670142502) (lf 54367883) (lf 54367883)) (node (lf 29153841) (lf 8316178236731428) (lf 29153841) (lf 29153841))) (node (node (lf 15281266961550) (lf 22586347536) (lf 15281266961550) (lf 15281266961550)) (node (lf 33201942195) (lf 47798326) (lf 33201942195) (lf 33201942195)) (node (lf 30119661712) (lf 16383609986128) (lf 30119661712) (lf 30119661712)) (node (lf 65661164) (lf 6697697913892906) (lf 65661164) (lf 65661164)))) (node (node (node (lf 9808646661) (lf 197951) (lf 8387373494208562) (lf 9808646661)) (node (lf 24876765863) (lf 13217264861208) (lf 24876765863) (lf 24876765863)) (node (lf 8470158879) (lf 12806281786422) (lf 8470158879) (lf 8470158879)) (node (lf 115423) (lf 8598061774306312) (lf 115423) (lf 115423))) (node (node (lf 27829019279) (lf 211321) (lf 8319480261300286) (lf 27829019279)) (node (lf 6319525391) (lf 13767022252062) (lf 6319525391) (lf 6319525391)) (node (lf 101959) (lf 28508203086) (lf 101959) (lf 101959)) (node (lf 8671741968485542) (lf 15962810120212) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 40185479) (lf 14183106911304) (lf 40185479) (lf 40185479)) (node (lf 5516420955041973266) (lf 7893279110618152) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 6020685853485732934) (lf 14526160865322) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 33858097) (lf 8386959298296868) (lf 33858097) (lf 33858097))) (node (node (lf 20003) (lf 13213483690000) (lf 20003) (lf 20003)) (node (lf 16257413687) (lf 15421662085204) (lf 16257413687) (lf 16257413687)) (node (lf 32939281045) (lf 9016975707610120) (lf 32939281045) (lf 32939281045)) (node (lf 218023) (lf 9023165023965226) (lf 218023) (lf 218023))))) (node (node (node (node (lf 69253) (lf 220441) (lf 9019867294363696) (lf 69253)) (node (lf 5299825684777029154) (lf 13213486841872) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 25952604825) (lf 15416541878318) (lf 25952604825) (lf 25952604825)) (node (lf 114327) (lf 7329775102217224) (lf 114327) (lf 114327))) (node (node (lf 27017945737) (lf 212301) (lf 8317830188539960) (lf 27017945737)) (node (lf 8175442375036040) (lf 7049401782529048) (lf 8175442375036040) (lf 8175442375036040)) (node (lf 98881) (lf 7472306008916026) (lf 98881) (lf 98881)) (node (lf 118501) (lf 9019312975142926) (lf 118501) (lf 118501))) (node (node (lf 10884489743) (lf 14182422453264) (lf 10884489743) (lf 10884489743)) (node (lf 25681548967) (lf 21237884958) (lf 25681548967) (lf 25681548967)) (node (lf 5912387943877871624) (lf 15971274248200) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 62773995) (lf 11704338502692) (lf 62773995) (lf 62773995))) (node (node (lf 12664958429320) (lf 6554757911556112) (lf 12664958429320) (lf 12664958429320)) (node (lf 15719494197) (lf 7894516061208616) (lf 15719494197) (lf 15719494197)) (node (lf 10892384841) (lf 16383601597488) (lf 10892384841) (lf 10892384841)) (node (lf 64342741) (lf 8597241167111206) (lf 64342741) (lf 64342741)))) (node (node (node (lf 18098693) (lf 216361) (lf 8177091625394224) (lf 18098693)) (node (lf 15829951401606) (lf 7895887229528080) (lf 15829951401606) (lf 15829951401606)) (node (lf 25684698779) (lf 15418152481844) (lf 25684698779) (lf 25684698779)) (node (lf 59093717) (lf 9019312169836552) (lf 59093717) (lf 59093717))) (node (node (lf 53288587) (lf 207763) (lf 16793084132412) (lf 53288587)) (node (lf 31590276779) (lf 13214572118040) (lf 31590276779) (lf 31590276779)) (node (lf 25954185905) (lf 30113579066) (lf 25954185905) (lf 25954185905)) (node (lf 28625477) (lf 8389842563551246) (lf 28625477) (lf 28625477))) (node (node (lf 14317311564936) (lf 15414394373662) (lf 14317311564936) (lf 14317311564936)) (node (lf 90673) (lf 25005945886) (lf 90673) (lf 90673)) (node (lf 31329718921) (lf 14522669618212) (lf 31329718921) (lf 31329718921)) (node (lf 29150799) (lf 12254094320676) (lf 29150799) (lf 29150799))) (node (node (lf 49100427) (lf 7469963909544976) (lf 49100427) (lf 49100427)) (node (lf 5588619561984091158) (lf 15416561811502) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 25469513) (lf 31733897276) (lf 25469513) (lf 25469513)) (node (lf 6777925769845846072) (lf 9021515219640358) (lf 6777925769845846072) (lf 6777925769845846072)))) (node (node (node (lf 18632199) (lf 210231) (lf 13492926052402) (lf 18632199)) (node (lf 7661177353) (lf 7892177451498520) (lf 7661177353) (lf 7661177353)) (node (lf 42428822580) (lf 15420836846644) (lf 42428822580) (lf 42428822580)) (node (lf 128723) (lf 13074970474504) (lf 128723) (lf 128723))) (node (node (lf 10611334667) (lf 203117) (lf 16386939738172) (lf 10611334667)) (node (lf 89647) (lf 39907352) (lf 89647) (lf 89647)) (node (lf 13578312261) (lf 52467784) (lf 13578312261) (lf 13578312261)) (node (lf 29151847) (lf 6486176410133524) (lf 29151847) (lf 29151847))) (node (node (lf 55913107) (lf 30115938356) (lf 55913107) (lf 55913107)) (node (lf 25950509713) (lf 14589766969374) (lf 25950509713) (lf 25950509713)) (node (lf 14649955909) (lf 29974100006) (lf 14649955909) (lf 14649955909)) (node (lf 33873489) (lf 13078728570916) (lf 33873489) (lf 33873489))) (node (node (lf 25443865) (lf 15416286035984) (lf 25443865) (lf 25443865)) (node (lf 6697699689188502) (lf 50419776) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 108227) (lf 16248990390376) (lf 108227) (lf 108227)) (node (lf 33878593) (lf 13491852310570) (lf 33878593) (lf 33878593)))) (node (node (node (lf 9808654857) (lf 209815) (lf 9023166097707058) (lf 9808654857)) (node (lf 31321313959) (lf 23125356568) (lf 31321313959) (lf 31321313959)) (node (lf 25954186935) (lf 25817546806) (lf 25954186935) (lf 25954186935)) (node (lf 33866333) (lf 8177086256685064) (lf 33866333) (lf 33866333))) (node (node (lf 23529856647) (lf 217465) (lf 8390123883911230) (lf 23529856647)) (node (lf 14910510607) (lf 23126929438) (lf 14910510607) (lf 14910510607)) (node (lf 60658375) (lf 30120394836) (lf 60658375) (lf 60658375)) (node (lf 27562537) (lf 8175850916707348) (lf 27562537) (lf 27562537))) (node (node (lf 41758343) (lf 28505319500) (lf 41758343) (lf 41758343)) (node (lf 32529542323) (lf 12804386482216) (lf 32529542323) (lf 32529542323)) (node (lf 28105873095) (lf 16383600024618) (lf 28105873095) (lf 28105873095)) (node (lf 124531) (lf 8389845516341284) (lf 124531) (lf 124531))) (node (node (lf 10277415441155076) (lf 15412515334160) (lf 10277415441155076) (lf 10277415441155076)) (node (lf 8739121705) (lf 88184) (lf 8739121705) (lf 8739121705)) (node (lf 16796195850388) (lf 5992631513925640) (lf 16796195850388) (lf 16796195850388)) (node (lf 200969) (lf 6486180168229936) (lf 200969) (lf 200969))))) (node (node (node (node (lf 71303) (lf 198949) (lf 15966568216624) (lf 71303)) (node (lf 24607806119) (lf 25807585296) (lf 24607806119) (lf 24607806119)) (node (lf 13219017609368) (lf 15416548180014) (lf 13219017609368) (lf 13219017609368)) (node (lf 8670640303869078) (lf 6485625043702792) (lf 8670640303869078) (lf 8670640303869078))) (node (node (lf 7047339141565572) (lf 218447) (lf 8389848200695864) (lf 7047339141565572)) (node (lf 14376785419) (lf 12527377345560) (lf 14376785419) (lf 14376785419)) (node (lf 8740696625) (lf 7472855764734010) (lf 8740696625) (lf 8740696625)) (node (lf 120551) (lf 8597237945885710) (lf 120551) (lf 120551))) (node (node (lf 21258769) (lf 51191824) (lf 21258769) (lf 21258769)) (node (lf 32128196267) (lf 7049402587835422) (lf 32128196267) (lf 32128196267)) (node (lf 31327621831) (lf 14522663851022) (lf 31327621831) (lf 31327621831)) (node (lf 65920747) (lf 8174478674646052) (lf 65920747) (lf 65920747))) (node (node (lf 14868143221896) (lf 7469551592681488) (lf 14868143221896) (lf 14868143221896)) (node (lf 8201194005) (lf 7472853348814888) (lf 8201194005) (lf 8201194005)) (node (lf 13040393801) (lf 14524552343602) (lf 13040393801) (lf 13040393801)) (node (lf 64874167) (lf 8175441015762982) (lf 64874167) (lf 64874167)))) (node (node (node (lf 43324037) (lf 203051) (lf 9023165829271600) (lf 43324037)) (node (lf 7661178405) (lf 30102568976) (lf 7661178405) (lf 7661178405)) (node (lf 25145726619) (lf 14182002491444) (lf 25145726619) (lf 25145726619)) (node (lf 59093657) (lf 7330599735944200) (lf 59093657) (lf 59093657))) (node (node (lf 88715) (lf 217441) (lf 16244131530812) (lf 88715)) (node (lf 16105367230090) (lf 7895063669542936) (lf 16105367230090) (lf 16105367230090)) (node (lf 25953923248) (lf 15418957797440) (lf 25953923248) (lf 25953923248)) (node (lf 26511909) (lf 11289874155540) (lf 26511909) (lf 26511909))) (node (node (lf 39660179) (lf 15419379335208) (lf 39660179) (lf 39660179)) (node (lf 12869137) (lf 7472302250819614) (lf 12869137) (lf 12869137)) (node (lf 8177644761352328) (lf 15349182394404) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 32139496654) (lf 8175028430464036) (lf 32139496654) (lf 32139496654))) (node (node (lf 8138255) (lf 6133644954980368) (lf 8138255) (lf 8138255)) (node (lf 33200369331) (lf 25814925364) (lf 33200369331) (lf 33200369331)) (node (lf 30253883081) (lf 34393341500) (lf 30253883081) (lf 30253883081)) (node (lf 65922747) (lf 6486041923969066) (lf 65922747) (lf 65922747)))) (node (node (node (lf 52236935) (lf 198969) (lf 16379155085362) (lf 52236935)) (node (lf 14107828777) (lf 6415121007530008) (lf 14107828777) (lf 14107828777)) (node (lf 8740697647) (lf 28485658676) (lf 8740697647) (lf 8740697647)) (node (lf 128667) (lf 16236078462984) (lf 128667) (lf 128667))) (node (node (lf 4866635141830415366) (lf 215409) (lf 17624163474492) (lf 4866635141830415366)) (node (lf 14911036971) (lf 7470652983365662) (lf 14911036971) (lf 14911036971)) (node (lf 30791799493) (lf 52490312) (lf 30791799493) (lf 30791799493)) (node (lf 62771943) (lf 8597238751192084) (lf 62771943) (lf 62771943))) (node (node (lf 55913093) (lf 15419383005238) (lf 55913093) (lf 55913093)) (node (lf 13217941772432) (lf 41480222) (lf 13217941772432) (lf 13217941772432)) (node (lf 5984586550283113540) (lf 15972892725286) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 28627537) (lf 16239836559396) (lf 28627537) (lf 28627537))) (node (node (lf 17052177) (lf 6767375974161424) (lf 17052177) (lf 17052177)) (node (lf 8668436978551958) (lf 52516936) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 15725791765) (lf 17623379935336) (lf 15725791765) (lf 15725791765)) (node (lf 67486401) (lf 16378081343530) (lf 67486401) (lf 67486401)))) (node (node (node (lf 4758337233296296964) (lf 222127) (lf 13081412925496) (lf 4758337233296296964)) (node (lf 31319216805) (lf 7893276963134488) (lf 31319216805) (lf 31319216805)) (node (lf 25954184863) (lf 26891292726) (lf 25954184863) (lf 25954184863)) (node (lf 34553049809) (lf 9021511193108488) (lf 34553049809) (lf 34553049809))) (node (node (lf 6132957785691270) (lf 201607) (lf 9021519246172228) (lf 6132957785691270)) (node (lf 14914706959) (lf 6556271619103774) (lf 14914706959) (lf 14914706959)) (node (lf 60657287) (lf 15346490689544) (lf 60657287) (lf 60657287)) (node (lf 31332864681) (lf 5992772710976548) (lf 31332864681) (lf 31332864681))) (node (node (lf 78361) (lf 15420862808142) (lf 78361) (lf 78361)) (node (lf 8202250803) (lf 14591099693096) (lf 8202250803) (lf 8202250803)) (node (lf 28105870991) (lf 12255710962736) (lf 28105870991) (lf 28105870991)) (node (lf 64349875) (lf 8601364067310628) (lf 64349875) (lf 64349875))) (node (node (lf 10280715586651140) (lf 12526292069392) (lf 10280715586651140) (lf 10280715586651140)) (node (lf 16255314473) (lf 14591904999470) (lf 16255314473) (lf 16255314473)) (node (lf 36375) (lf 11288263542792) (lf 36375) (lf 36375)) (node (lf 197903) (lf 7330605104653360) (lf 197903) (lf 197903)))))) (node (node (node (node (node (lf 9733) (lf 216337) (lf 6697698719199280) (lf 9733)) (node (lf 15691170269828) (lf 6768200607888400) (lf 15691170269828) (lf 15691170269828)) (node (lf 16255308313) (lf 6768204634420270) (lf 16255308313) (lf 16255308313)) (node (lf 126681) (lf 8596275067897864) (lf 126681) (lf 126681))) (node (node (lf 27015844487) (lf 209221) (lf 16792278825016) (lf 27015844487)) (node (lf 31321318057) (lf 13764315342872) (lf 31321318057) (lf 31321318057)) (node (lf 25683648159) (lf 7895892329801782) (lf 25683648159) (lf 25683648159)) (node (lf 52837) (lf 11289068849166) (lf 52837) (lf 52837))) (node (node (lf 7259959083209862) (lf 13421542128656) (lf 8600957656027216) (lf 7259959083209862)) (node (lf 32124526251) (lf 12803044304926) (lf 32124526251) (lf 32124526251)) (node (lf 14114132549) (lf 12662659117064) (lf 14114132549) (lf 14114132549)) (node (lf 31333126312) (lf 7329778860313636) (lf 31333126312) (lf 31333126312))) (node (node (lf 5047131659050690568) (lf 30115950688) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 8201201173) (lf 7049678807921704) (lf 8201201173) (lf 8201201173)) (node (lf 32132402831) (lf 14525357128752) (lf 32132402831) (lf 32132402831)) (node (lf 16271074869) (lf 6486041387098150) (lf 16271074869) (lf 16271074869)))) (node (node (node (lf 99987) (lf 208165) (lf 8175854674803760) (lf 99987)) (node (lf 31048683143) (lf 26881331216) (lf 31048683143) (lf 31048683143)) (node (lf 8202774059) (lf 24447577140) (lf 8202774059) (lf 8202774059)) (node (lf 23374361) (lf 6274931126460424) (lf 23374361) (lf 23374361))) (node (node (lf 71179) (lf 221525) (lf 9023441780922424) (lf 71179)) (node (lf 5372024291182003210) (lf 7471889128649752) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 17331157561) (lf 15418152491066) (lf 17331157561) (lf 17331157561)) (node (lf 124611) (lf 13075775780878) (lf 124611) (lf 124611))) (node (node (lf 23794622089) (lf 13770107686936) (lf 23794622089) (lf 23794622089)) (node (lf 32128196239) (lf 24469072926) (lf 32128196239) (lf 32128196239)) (node (lf 28104297097) (lf 17622153887758) (lf 28104297097) (lf 28104297097)) (node (lf 121453) (lf 6486041118662692) (lf 121453) (lf 121453))) (node (node (lf 79507) (lf 11840994163728) (lf 79507) (lf 79507)) (node (lf 93751) (lf 27692932136) (lf 93751) (lf 93751)) (node (lf 21274129) (lf 29978818616) (lf 21274129) (lf 21274129)) (node (lf 16271069753) (lf 16240104994854) (lf 16271069753) (lf 16271069753)))) (node (node (node (lf 43330181) (lf 198961) (lf 6908805221740594) (lf 43330181)) (node (lf 14105727527) (lf 10878092065816) (lf 14105727527) (lf 14105727527)) (node (lf 17205419660442) (lf 15420031537204) (lf 17205419660442) (lf 17205419660442)) (node (lf 48715) (lf 6908799584595976) (lf 48715) (lf 48715))) (node (node (lf 23123268740) (lf 207203) (lf 16383181627452) (lf 23123268740)) (node (lf 31855040165) (lf 39884824) (lf 31855040165) (lf 31855040165)) (node (lf 35395) (lf 28504533056) (lf 35395) (lf 35395)) (node (lf 64346853) (lf 6203876797598740) (lf 64346853) (lf 64346853))) (node (node (lf 76309) (lf 100012) (lf 76309) (lf 76309)) (node (lf 23802501801) (lf 7472852006637598) (lf 23802501801) (lf 23802501801)) (node (lf 28088907) (lf 15971281588260) (lf 28088907) (lf 28088907)) (node (lf 29153897) (lf 6697697108586532) (lf 29153897) (lf 29153897))) (node (node (lf 15277104901262) (lf 11564219387920) (lf 15277104901262) (lf 15277104901262)) (node (lf 33200369319) (lf 12806295417910) (lf 33200369319) (lf 33200369319)) (node (lf 28105609360) (lf 16383605267518) (lf 28105609360) (lf 28105609360)) (node (lf 67496685) (lf 12254899627050) (lf 67496685) (lf 67496685)))) (node (node (node (lf 52252295) (lf 203069) (lf 8386961177345074) (lf 52252295)) (node (lf 24874667685) (lf 22588444696) (lf 24874667685) (lf 24874667685)) (node (lf 8471211567) (lf 6768205708162102) (lf 8471211567) (lf 8471211567)) (node (lf 49759) (lf 8175849306094600) (lf 49759) (lf 49759))) (node (node (lf 23526186631) (lf 205173) (lf 8387375104821310) (lf 23526186631)) (node (lf 14914708015) (lf 23126894622) (lf 14914708015) (lf 14914708015)) (node (lf 15694935983236) (lf 30096277580) (lf 15694935983236) (lf 15694935983236)) (node (lf 62770855) (lf 13076581087252) (lf 62770855) (lf 62770855))) (node (node (lf 14433815) (lf 26222850112) (lf 14433815) (lf 14433815)) (node (lf 7932765715) (lf 45174824) (lf 7932765715) (lf 7932765715)) (node (lf 11688645606021700) (lf 14524550246442) (lf 11688645606021700) (lf 11688645606021700)) (node (lf 33870417) (lf 7331428127767588) (lf 33870417) (lf 33870417))) (node (node (lf 19804110994448) (lf 23391656976) (lf 19804110994448) (lf 19804110994448)) (node (lf 7664855577) (lf 88140) (lf 7664855577) (lf 7664855577)) (node (lf 32940337861) (lf 9776435043336) (lf 32940337861) (lf 32940337861)) (node (lf 206083) (lf 8598478654572586) (lf 206083) (lf 206083))))) (node (node (node (node (lf 9739) (lf 206101) (lf 8316179847344176) (lf 9739)) (node (lf 7394316839) (lf 7894100523119632) (lf 7394316839) (lf 7394316839)) (node (lf 25952612009) (lf 13217524908078) (lf 25952612009) (lf 25952612009)) (node (lf 108183) (lf 6485350165793800) (lf 108183) (lf 108183))) (node (node (lf 20573393541) (lf 214345) (lf 8175855748545592) (lf 20573393541)) (node (lf 8175442375036068) (lf 20432578584) (lf 8175442375036068) (lf 8175442375036068)) (node (lf 13219823967390) (lf 30112530486) (lf 13219823967390) (lf 13219823967390)) (node (lf 52803) (lf 6274931931766798) (lf 52803) (lf 52803))) (node (node (lf 10876100105) (lf 13426105548816) (lf 9023994757965904) (lf 10876100105)) (node (lf 25682075279) (lf 14177439082526) (lf 25682075279) (lf 25682075279)) (node (lf 5912387943877872708) (lf 28355622920) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 28628523) (lf 9018628733160484) (lf 28628523) (lf 28628523))) (node (node (lf 24870464137) (lf 5921439209238544) (lf 24870464137) (lf 24870464137)) (node (lf 15717393941) (lf 13216708067368) (lf 15717393941) (lf 15717393941)) (node (lf 8389164252630158) (lf 15971284734000) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 13096641922902068) (lf 12254362756134) (lf 13096641922902068) (lf 13096641922902068)))) (node (node (node (lf 9703941) (lf 204071) (lf 9020279611227184) (lf 9703941)) (node (lf 12530342776454) (lf 37787664) (lf 12530342776454) (lf 12530342776454)) (node (lf 16524801579) (lf 47737908) (lf 16524801579) (lf 16524801579)) (node (lf 31765065) (lf 7330462296989704) (lf 31765065) (lf 31765065))) (node (node (lf 87691) (lf 221527) (lf 15968447265852) (lf 87691)) (node (lf 25144153739) (lf 7050088977301528) (lf 25144153739) (lf 25144153739)) (node (lf 17068593) (lf 14593525065786) (lf 17068593) (lf 17068593)) (node (lf 30724709) (lf 16374323247118) (lf 30724709) (lf 30724709))) (node (node (lf 54862473) (lf 51195928) (lf 54862473) (lf 54862473)) (node (lf 8386960926004366) (lf 7471889933956126) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 31329723081) (lf 12251956012052) (lf 31329723081) (lf 31329723081)) (node (lf 31871060140) (lf 8597103459721252) (lf 31871060140) (lf 31871060140))) (node (node (lf 41760395) (lf 6766276462525456) (lf 41760395) (lf 41760395)) (node (lf 8470160935) (lf 44101672) (lf 8470160935) (lf 8470160935)) (node (lf 25469517) (lf 31193878588) (lf 25469517) (lf 25469517)) (node (lf 6777925770117427256) (lf 8175853332626470) (lf 6777925770117427256) (lf 6777925770117427256)))) (node (node (node (lf 3936775) (lf 199987) (lf 8386548860481586) (lf 3936775)) (node (lf 7663276581) (lf 10878098357272) (lf 7663276581) (lf 7663276581)) (node (lf 21723960603700) (lf 30089975860) (lf 21723960603700) (lf 21723960603700)) (node (lf 128735) (lf 8386543223336968) (lf 128735) (lf 128735))) (node (node (lf 6316368399) (lf 207209) (lf 16386402865212) (lf 6316368399)) (node (lf 62218925) (lf 28494047256) (lf 62218925) (lf 62218925)) (node (lf 104131) (lf 14183076239432) (lf 104131) (lf 104131)) (node (lf 64342693) (lf 12114507882516) (lf 64342693) (lf 64342693))) (node (node (lf 9716666117399556) (lf 26220194868) (lf 9716666117399556) (lf 9716666117399556)) (node (lf 25950510737) (lf 41457694) (lf 25950510737) (lf 25950510737)) (node (lf 61707915) (lf 14523475451942) (lf 61707915) (lf 61707915)) (node (lf 33873513) (lf 8386546981433380) (lf 33873513) (lf 33873513))) (node (node (lf 7824008685366414) (lf 13767018582032) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 24608853655) (lf 13219149152314) (lf 24608853655) (lf 24608853655)) (node (lf 43603) (lf 16797537462352) (lf 43603) (lf 43603)) (node (lf 67234028) (lf 8316179042037802) (lf 67234028) (lf 67234028)))) (node (node (node (lf 5509489161) (lf 201023) (lf 8599304362041394) (lf 5509489161)) (node (lf 23800925833) (lf 23125334040) (lf 23800925833) (lf 23800925833)) (node (lf 5730834862954798110) (lf 25012237366) (lf 5730834862954798110) (lf 5730834862954798110)) (node (lf 114383) (lf 7331836686534664) (lf 114383) (lf 114383))) (node (node (lf 23529856651) (lf 213369) (lf 8389849006002238) (lf 23529856651)) (node (lf 14910510631) (lf 23126906910) (lf 14910510631) (lf 14910510631)) (node (lf 20746823) (lf 30118821966) (lf 20746823) (lf 20746823)) (node (lf 119401) (lf 16237689075732) (lf 119401) (lf 119401))) (node (node (lf 48050839) (lf 15420057501768) (lf 48050839) (lf 48050839)) (node (lf 32664022707) (lf 11979769011240) (lf 32664022707) (lf 32664022707)) (node (lf 6020121941324106766) (lf 14527771484202) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 12956659814015024) (lf 8598065532402724) (lf 12956659814015024) (lf 12956659814015024))) (node (node (lf 22051) (lf 13763241601040) (lf 22051) (lf 22051)) (node (lf 7664849433) (lf 55662676) (lf 7664849433) (lf 7664849433)) (node (lf 16796599297220) (lf 6484113215203336) (lf 16796599297220) (lf 16796599297220)) (node (lf 220075) (lf 8601227433662506) (lf 220075) (lf 220075))))) (node (node (node (node (lf 71301) (lf 218399) (lf 13080339183664) (lf 71301)) (node (lf 5299825134215644166) (lf 7261194137665552) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 25818393768) (lf 23385380910) (lf 25818393768) (lf 25818393768)) (node (lf 126663) (lf 8174200038640648) (lf 126663) (lf 126663))) (node (node (lf 27022140041) (lf 216397) (lf 8599305167347768) (lf 27022140041)) (node (lf 8175442375035016) (lf 12527365811224) (lf 8175442375035016) (lf 8175442375035016)) (node (lf 8740698681) (lf 7894518477127738) (lf 8740698681) (lf 8740698681)) (node (lf 120549) (lf 6486175604827150) (lf 120549) (lf 120549))) (node (node (lf 12853769) (lf 14594739316752) (lf 12853769) (lf 12853769)) (node (lf 23533014671) (lf 41445406) (lf 23533014671) (lf 23533014671)) (node (lf 28104298181) (lf 15972884860936) (lf 28104298181) (lf 28104298181)) (node (lf 65919723) (lf 6696735035905060) (lf 65919723) (lf 65919723))) (node (node (lf 14863981684872) (lf 6765864145661968) (lf 14863981684872) (lf 14863981684872)) (node (lf 7664323093) (lf 13216719601704) (lf 7664323093) (lf 7664323093)) (node (lf 13040393805) (lf 16385212210224) (lf 13040393805) (lf 13040393805)) (node (lf 32946899156) (lf 12666679619622) (lf 32946899156) (lf 32946899156)))) (node (node (node (lf 18106885) (lf 220457) (lf 8599304093605936) (lf 18106885)) (node (lf 15829952974470) (lf 14587887921168) (lf 15829952974470) (lf 15829952974470)) (node (lf 33738815155) (lf 48788532) (lf 33738815155) (lf 33738815155)) (node (lf 56994505) (lf 6486174799520776) (lf 56994505) (lf 56994505))) (node (node (lf 53302923) (lf 211297) (lf 17617720998972) (lf 53302923)) (node (lf 12805221734026) (lf 25809682456) (lf 12805221734026) (lf 12805221734026)) (node (lf 34544647865) (lf 48820282) (lf 34544647865) (lf 34544647865)) (node (lf 28625445) (lf 8600948797657102) (lf 28625445) (lf 28625445))) (node (node (lf 75283) (lf 15414394390046) (lf 75283) (lf 75283)) (node (lf 8737021481) (lf 7050089782607902) (lf 8737021481) (lf 8737021481)) (node (lf 8177645701663940) (lf 14523474927652) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 29138479) (lf 6697284791723044) (lf 29138479) (lf 29138479))) (node (node (lf 79509) (lf 7892176377756688) (lf 79509) (lf 79509)) (node (lf 25684176563) (lf 45701166) (lf 25684176563) (lf 25684176563)) (node (lf 13040390673) (lf 31999188028) (lf 13040390673) (lf 13040390673)) (node (lf 128755) (lf 8389845784776742) (lf 128755) (lf 128755)))) (node (node (node (lf 37556871) (lf 213303) (lf 14317562918962) (lf 37556871)) (node (lf 14107824677) (lf 10878109891608) (lf 14107824677) (lf 14107824677)) (node (lf 42429610548) (lf 27680349236) (lf 42429610548) (lf 42429610548)) (node (lf 108187) (lf 13487288907784) (lf 108187) (lf 108187))) (node (node (lf 10611334663) (lf 209261) (lf 16799258171452) (lf 10611334663)) (node (lf 6589011495) (lf 11566092144670) (lf 6589011495) (lf 6589011495)) (node (lf 11428727301) (lf 7895894745720904) (lf 11428727301) (lf 11428727301)) (node (lf 27577927) (lf 12251946837012) (lf 27577927) (lf 27577927))) (node (node (lf 40184453) (lf 51179572) (lf 40184453) (lf 40184453)) (node (lf 25950507665) (lf 28495620126) (lf 25950507665) (lf 25950507665)) (node (lf 12503521861) (lf 14525354507302) (lf 12503521861) (lf 12503521861)) (node (lf 33873457) (lf 13491047004196) (lf 33873457) (lf 33873457))) (node (node (lf 17055249) (lf 23123259408) (lf 17055249) (lf 17055249)) (node (lf 8668436978558118) (lf 14183100881992) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 124627) (lf 16386429344872) (lf 124627) (lf 124627)) (node (lf 17345856065) (lf 14316489177130) (lf 17345856065) (lf 17345856065)))) (node (node (node (lf 4757210232804084740) (lf 211265) (lf 8601228507404338) (lf 4757210232804084740)) (node (lf 31317118601) (lf 45166616) (lf 31317118601) (lf 31317118601)) (node (lf 25954186927) (lf 13768342933558) (lf 25954186927) (lf 25954186927)) (node (lf 33866329) (lf 8317823746088968) (lf 33866329) (lf 33866329))) (node (node (lf 27824823943) (lf 219513) (lf 8601230118017086) (lf 27824823943)) (node (lf 8468057615) (lf 45169694) (lf 8468057615) (lf 8468057615)) (node (lf 52792967) (lf 55636052) (lf 52792967) (lf 52792967)) (node (lf 16267907625) (lf 8176263233570836) (lf 16267907625) (lf 16267907625))) (node (node (lf 48053911) (lf 30115938380) (lf 48053911) (lf 48053911)) (node (lf 32528492178) (lf 13216704915496) (lf 32528492178) (lf 32528492178)) (node (lf 32132931275) (lf 16795916888106) (lf 32132931275) (lf 32132931275)) (node (lf 30729779) (lf 8600951750447140) (lf 30729779) (lf 30729779))) (node (node (lf 10280715587439138) (lf 19358836752) (lf 10280715587439138) (lf 10280715587439138)) (node (lf 8739121689) (lf 12530312833070) (lf 8739121689) (lf 8739121689)) (node (lf 48729) (lf 6203737748031496) (lf 48729) (lf 48729)) (node (lf 201993) (lf 12255704933424) (lf 201993) (lf 201993))))) (node (node (node (node (lf 75399) (lf 199973) (lf 16241447172144) (lf 75399)) (node (lf 23532490375) (lf 13763242659856) (lf 23532490375) (lf 23532490375)) (node (lf 25818386584) (lf 30110433326) (lf 25818386584) (lf 25818386584)) (node (lf 111193) (lf 11700580406280) (lf 111193) (lf 111193))) (node (node (lf 7048438653193348) (lf 221519) (lf 8600954434801720) (lf 7048438653193348)) (node (lf 10488934797427722) (lf 24467500056) (lf 10488934797427722) (lf 10488934797427722)) (node (lf 17071673) (lf 13768891338810) (lf 17071673) (lf 17071673)) (node (lf 124647) (lf 6697694155796494) (lf 124647) (lf 124647))) (node (node (lf 9575653213215752) (lf 13421544225816) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 32123999887) (lf 12528171117598) (lf 32123999887) (lf 32123999887)) (node (lf 28104298121) (lf 15348102881294) (lf 28104298121) (lf 28104298121)) (node (lf 62772939) (lf 8385584908751908) (lf 62772939) (lf 62772939))) (node (node (lf 14868143220872) (lf 7891764060893200) (lf 14868143220872) (lf 14868143220872)) (node (lf 15719492133) (lf 7895065817026600) (lf 15719492133) (lf 15719492133)) (node (lf 21274185) (lf 15349186064434) (lf 21274185) (lf 21274185)) (node (lf 64868023) (lf 8316178505166886) (lf 64868023) (lf 64868023)))) (node (node (node (lf 51712645) (lf 204075) (lf 9023578146135088) (lf 51712645)) (node (lf 5513169417) (lf 37810192) (lf 5513169417) (lf 5513169417)) (node (lf 33737762475) (lf 14594320924724) (lf 33737762475) (lf 33737762475)) (node (lf 56988313) (lf 8175024672367624) (lf 56988313) (lf 56988313))) (node (node (lf 74373) (lf 218465) (lf 16793889441852) (lf 74373)) (node (lf 16105367754378) (lf 13764327936024) (lf 16105367754378) (lf 16105367754378)) (node (lf 17618139967664) (lf 25801300032) (lf 17618139967664) (lf 17618139967664)) (node (lf 62247653) (lf 6696320571557908) (lf 62247653) (lf 62247653))) (node (node (lf 47000211) (lf 51204136) (lf 47000211) (lf 47000211)) (node (lf 17064489) (lf 7894514719031326) (lf 17064489) (lf 17064489)) (node (lf 8177645701663880) (lf 28362962980) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 32139496622) (lf 8386134664569892) (lf 32139496622) (lf 32139496622))) (node (node (lf 16530959) (lf 11564213096464) (lf 16530959) (lf 16530959)) (node (lf 25684176551) (lf 28499290164) (lf 25684176551) (lf 25684176551)) (node (lf 28105872017) (lf 34418262076) (lf 28105872017) (lf 28105872017)) (node (lf 65918651) (lf 12117460672554) (lf 65918651) (lf 65918651)))) (node (node (node (lf 39657095) (lf 201017) (lf 16791473518642) (lf 39657095)) (node (lf 14105727497) (lf 6766964731039768) (lf 14105727497) (lf 14105727497)) (node (lf 8740697631) (lf 55617588) (lf 8740697631) (lf 8740697631)) (node (lf 17209720673434) (lf 16373517940744) (lf 17209720673434) (lf 17209720673434))) (node (node (lf 4866635143709463558) (lf 216433) (lf 17624968783932) (lf 4866635143709463558)) (node (lf 8468586023) (lf 7892865451577374) (lf 8468586023) (lf 8468586023)) (node (lf 28641168005) (lf 15420836846668) (lf 28641168005) (lf 28641168005)) (node (lf 64869095) (lf 12664263700500) (lf 64869095) (lf 64869095))) (node (node (lf 14588969297028) (lf 13770118172736) (lf 14588969297028) (lf 14588969297028)) (node (lf 13217941770384) (lf 23129516072) (lf 13217941770384) (lf 13217941770384)) (node (lf 11687544482993220) (lf 16385209588774) (lf 11687544482993220) (lf 11687544482993220)) (node (lf 28627505) (lf 16377276037156) (lf 28627505) (lf 28627505))) (node (node (lf 25440785) (lf 7048850952969232) (lf 25440785) (lf 25440785)) (node (lf 8668436843023510) (lf 27693980748) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 6128983214411523140) (lf 17623383081064) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 67485888) (lf 16790399776810) (lf 67485888) (lf 67485888)))) (node (node (node (lf 4758337233298133510) (lf 198981) (lf 14318368225336) (lf 4758337233298133510)) (node (lf 24874666633) (lf 23393754136) (lf 24874666633) (lf 24874666633)) (node (lf 25954180767) (lf 15417615620150) (lf 25954180767) (lf 25954180767)) (node (lf 30257295568) (lf 8389841758244872) (lf 30257295568) (lf 30257295568))) (node (node (lf 7258857692533894) (lf 213919) (lf 8600956045414468) (lf 7258857692533894)) (node (lf 5444222897855679502) (lf 6767377853209630) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 102985) (lf 15346759126024) (lf 102985) (lf 102985)) (node (lf 31333140680) (lf 6203878945082404) (lf 31333140680) (lf 31333140680))) (node (node (lf 6564361) (lf 15421668114516) (lf 6564361) (lf 6564361)) (node (lf 7664330277) (lf 15415736559656) (lf 7664330277) (lf 7664330277)) (node (lf 32132931215) (lf 14523746509872) (lf 32132931215) (lf 32132931215)) (node (lf 64874163) (lf 9023988852385828) (lf 64874163) (lf 64874163))) (node (node (lf 23264053893) (lf 7471613176998928) (lf 23264053893) (lf 23264053893)) (node (lf 16255314457) (lf 45639726) (lf 16255314457) (lf 16255314457)) (node (lf 6165082517612825622) (lf 6696318960945160) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 200975) (lf 8175030041076784) (lf 200975) (lf 200975)))))) (node (node (node (node (node (lf 5639) (lf 218385) (lf 6908804953305136) (lf 5639)) (node (lf 30645766788) (lf 7049675586696208) (lf 30645766788) (lf 30645766788)) (node (lf 5622748059043647512) (lf 25010140206) (lf 5622748059043647512) (lf 5622748059043647512)) (node (lf 111255) (lf 9018487536109576) (lf 111255) (lf 111255))) (node (node (lf 22722974343) (lf 197959) (lf 17616915691576) (lf 22722974343)) (node (lf 31319216777) (lf 20421044248) (lf 31319216777) (lf 31319216777)) (node (lf 6768549873409182) (lf 14592988194870) (lf 6768549873409182) (lf 6768549873409182)) (node (lf 54885) (lf 8385169639098382) (lf 54885) (lf 54885))) (node (node (lf 74257) (lf 13422884311056) (lf 8601232533936208) (lf 74257)) (node (lf 25682075303) (lf 13215362738206) (lf 25682075303) (lf 25682075303)) (node (lf 10890807817) (lf 14524541333512) (lf 10890807817) (lf 10890807817)) (node (lf 31332602024) (lf 8174203796737060) (lf 31332602024) (lf 31332602024))) (node (node (lf 20574972553) (lf 58820192) (lf 20574972553) (lf 20574972553)) (node (lf 15719492147) (lf 7894103744345128) (lf 15719492147) (lf 15719492147)) (node (lf 8389164252632262) (lf 15349990849584) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 16271067701) (lf 12116923801638) (lf 16271067701) (lf 16271067701)))) (node (node (node (lf 13351210519684) (lf 197927) (lf 8316592164207664) (lf 13351210519684)) (node (lf 24607805063) (lf 14175560046608) (lf 24607805063) (lf 24607805063)) (node (lf 8202774043) (lf 14592978742324) (lf 8202774043) (lf 8202774043)) (node (lf 25473609) (lf 6486037360566280) (lf 25473609) (lf 25473609))) (node (node (lf 11279883) (lf 210263) (lf 9023579219876920) (lf 11279883)) (node (lf 25144679083) (lf 7894101596861464) (lf 25144679083) (lf 25144679083)) (node (lf 17070641) (lf 24995993658) (lf 17070641) (lf 17070641)) (node (lf 16661580728514) (lf 14312731080718) (lf 16661580728514) (lf 16661580728514))) (node (node (lf 28089589385) (lf 26212341784) (lf 28089589385) (lf 28089589385)) (node (lf 6697148857535630) (lf 6768202486936606) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 31329718981) (lf 14521860114452) (lf 31329718981) (lf 31329718981)) (node (lf 25028547102796) (lf 12116655366180) (lf 25028547102796) (lf 25028547102796))) (node (node (lf 79499) (lf 10877018323984) (lf 79499) (lf 79499)) (node (lf 8470687283) (lf 28498241576) (lf 8470687283) (lf 8470687283)) (node (lf 13040392777) (lf 14525359225912) (lf 13040392777) (lf 13040392777)) (node (lf 17345860153) (lf 16377544472614) (lf 17345860153) (lf 17345860153)))) (node (node (node (lf 51718789) (lf 201009) (lf 7331017689952306) (lf 51718789)) (node (lf 7661178377) (lf 6555171302161432) (lf 7661178377) (lf 7661178377)) (node (lf 17205014647962) (lf 26875039796) (lf 17205014647962) (lf 17205014647962)) (node (lf 42571) (lf 7331012052807688) (lf 42571) (lf 42571))) (node (node (lf 73231) (lf 209251) (lf 16795500060732) (lf 73231)) (node (lf 62216875) (lf 27688737816) (lf 62216875) (lf 62216875)) (node (lf 36419) (lf 15418964099136) (lf 36419) (lf 36419)) (node (lf 62245573) (lf 6696458010512404) (lf 62245573) (lf 62245573))) (node (node (lf 11422411283) (lf 26218096686) (lf 11422411283) (lf 11422411283)) (node (lf 25950510765) (lf 13765133242398) (lf 25950510765) (lf 25950510765)) (node (lf 20223499) (lf 15972892200996) (lf 20223499) (lf 20223499)) (node (lf 33873517) (lf 7331015810904100) (lf 33873517) (lf 33873517))) (node (node (lf 15281266963606) (lf 7892863572529168) (lf 15281266963606) (lf 15281266963606)) (node (lf 25683650215) (lf 24472754230) (lf 25683650215) (lf 25683650215)) (node (lf 30119664784) (lf 16385215880254) (lf 30119664784) (lf 30119664784)) (node (lf 67237108) (lf 7330604299346986) (lf 67237108) (lf 67237108)))) (node (node (node (lf 6977933276680327) (lf 205117) (lf 8598067411450930) (lf 6977933276680327)) (node (lf 22726658697) (lf 11980314270744) (lf 22726658697) (lf 22726658697)) (node (lf 8471211551) (lf 12806270252086) (lf 8471211551) (lf 8471211551)) (node (lf 48719) (lf 8316586795498504) (lf 48719) (lf 48719))) (node (node (lf 23529857679) (lf 207221) (lf 8177093504442430) (lf 23529857679)) (node (lf 14911036943) (lf 12530071661598) (lf 14911036943) (lf 14911036943)) (node (lf 8036632260609156) (lf 58769484) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 64868007) (lf 13488899520532) (lf 64868007) (lf 64868007))) (node (node (lf 40185491) (lf 51216448) (lf 40185491) (lf 40185491)) (node (lf 5514450355327091730) (lf 11979751185448) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 106063) (lf 28364535850) (lf 106063) (lf 106063)) (node (lf 33870385) (lf 8175853064191012) (lf 33870385) (lf 33870385))) (node (node (lf 19804110991376) (lf 12526286301200) (lf 19804110991376) (lf 19804110991376)) (node (lf 16255315509) (lf 15420856778830) (lf 16255315509) (lf 16255315509)) (node (lf 29181184661) (lf 7328125834763272) (lf 29181184661) (lf 29181184661)) (node (lf 207763) (lf 9021515756511274) (lf 207763) (lf 207763))))) (node (node (node (node (lf 34315) (lf 211225) (lf 8386548592046128) (lf 34315)) (node (lf 7394315783) (lf 12801181512720) (lf 7394315783) (lf 7394315783)) (node (lf 25952611993) (lf 25815449646) (lf 25952611993) (lf 25952611993)) (node (lf 114375) (lf 11425702497288) (lf 114375) (lf 114375))) (node (node (lf 27017941637) (lf 216393) (lf 9020693001832504) (lf 27017941637)) (node (lf 8174891678910600) (lf 39872536) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 13219822918814) (lf 47771702) (lf 13219822918814) (lf 13219822918814)) (node (lf 58987) (lf 12113702576142) (lf 58987) (lf 58987))) (node (node (lf 12853775) (lf 13770105589776) (lf 12853775) (lf 12853775)) (node (lf 32128197295) (lf 14589757515806) (lf 32128197295) (lf 32128197295)) (node (lf 5911824443228325896) (lf 14527762571272) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 29152811) (lf 6204153822991396) (lf 29152811) (lf 29152811))) (node (node (lf 29173822101) (lf 11840188854288) (lf 29173822101) (lf 29173822101)) (node (lf 8202250789) (lf 7261197358891048) (lf 8202250789) (lf 8202250789)) (node (lf 8389164117101710) (lf 15972895346736) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 13096848483985460) (lf 6697285060158502) (lf 13096848483985460) (lf 13096848483985460)))) (node (node (node (lf 18092549) (lf 207143) (lf 7331842055243824) (lf 18092549)) (node (lf 15829952975015) (lf 7895474912664592) (lf 15829952975015) (lf 15829952975015)) (node (lf 8471209515) (lf 13219120837684) (lf 8471209515) (lf 8471209515)) (node (lf 23368217) (lf 8174887233413128) (lf 23368217) (lf 23368217))) (node (node (lf 104075) (lf 210267) (lf 16243326221372) (lf 104075)) (node (lf 31590275755) (lf 13214560583704) (lf 31590275755) (lf 31590275755)) (node (lf 33849913) (lf 28502960186) (lf 33849913) (lf 33849913)) (node (lf 27576901) (lf 17611278546958) (lf 27576901) (lf 27576901))) (node (node (lf 54878865) (lf 26213902366) (lf 54878865) (lf 54878865)) (node (lf 8386960926002318) (lf 7894102402167838) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 29180138121) (lf 28358768660) (lf 29180138121) (lf 29180138121)) (node (lf 122479) (lf 9019315927932964) (lf 122479) (lf 122479))) (node (node (lf 49102491) (lf 7047751441333264) (lf 49102491) (lf 49102491)) (node (lf 5586648824694721558) (lf 23399000110) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 13040392721) (lf 31197024316) (lf 13040392721) (lf 13040392721)) (node (lf 6777679273082794040) (lf 8598065800838182) (lf 6777679273082794040) (lf 6777679273082794040)))) (node (node (node (lf 10228231) (lf 202035) (lf 8597655094587442) (lf 10228231)) (node (lf 6587435529) (lf 7258858749180952) (lf 6587435529) (lf 6587435529)) (node (lf 21723960603700) (lf 31496244) (lf 21723960603700) (lf 21723960603700)) (node (lf 114331) (lf 8597649457442824) (lf 114331) (lf 114331))) (node (node (lf 10611335695) (lf 209257) (lf 16798721298492) (lf 10611335695)) (node (lf 62216869) (lf 15413595389976) (lf 62216869) (lf 62216869)) (node (lf 100933) (lf 15420031539272) (lf 100933) (lf 100933)) (node (lf 60132005) (lf 6697145205284884) (lf 60132005) (lf 60132005))) (node (node (lf 9716666118187524) (lf 26222821428) (lf 9716666118187524) (lf 9716666118187524)) (node (lf 25950509737) (lf 7895476791712798) (lf 25950509737) (lf 25950509737)) (node (lf 16108059722890) (lf 15348109172774) (lf 16108059722890) (lf 16108059722890)) (node (lf 29151825) (lf 8597653215539236) (lf 29151825) (lf 29151825))) (node (node (lf 8139281) (lf 23123236880) (lf 8139281) (lf 8139281)) (node (lf 33199842983) (lf 25009647674) (lf 33199842983) (lf 33199842983)) (node (lf 42515) (lf 17620560576592) (lf 42515) (lf 42515)) (node (lf 131713) (lf 8386547786739754) (lf 131713) (lf 131713)))) (node (node (node (lf 9804456457) (lf 203071) (lf 9021516830253106) (lf 9804456457)) (node (lf 31319216807) (lf 14179337542680) (lf 31319216807) (lf 31319216807)) (node (lf 11193036841708590) (lf 7894517940256822) (lf 11193036841708590) (lf 11193036841708590)) (node (lf 114335) (lf 8176261622958088) (lf 114335) (lf 114335))) (node (node (lf 27824823947) (lf 214393) (lf 8600955240108094) (lf 27824823947)) (node (lf 8468059663) (lf 14179339115550) (lf 8468059663) (lf 8468059663)) (node (lf 5876288089845695494) (lf 54063182) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 31773257) (lf 16787446986772) (lf 31773257) (lf 31773257))) (node (node (lf 41758355) (lf 52528712) (lf 41758355) (lf 41758355)) (node (lf 32662972051) (lf 23397948456) (lf 32662972051) (lf 32662972051)) (node (lf 6020685853485732878) (lf 15971283161130) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 12956659812966448) (lf 8177090014781476) (lf 12956659812966448) (lf 12956659812966448))) (node (node (lf 26147) (lf 19347302416) (lf 26147) (lf 26147)) (node (lf 16255315497) (lf 30109921376) (lf 16255315497) (lf 16255315497)) (node (lf 14872050501780) (lf 7328538151626760) (lf 14872050501780) (lf 14872050501780)) (node (lf 222127) (lf 9023577340828714) (lf 222127) (lf 222127))))) (node (node (node (node (lf 75397) (lf 205089) (lf 13492657616944) (lf 75397)) (node (lf 5299825683971458054) (lf 7894512839983120) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 25818393752) (lf 45652014) (lf 25818393752) (lf 25818393752)) (node (lf 102039) (lf 8385306272746504) (lf 102039) (lf 102039))) (node (node (lf 27022144137) (lf 210255) (lf 9021517635559480) (lf 27022144137)) (node (lf 87595) (lf 7471614250740760) (lf 87595) (lf 87595)) (node (lf 8740698673) (lf 13219135520826) (lf 8740698673) (lf 8740698673)) (node (lf 124645) (lf 6697281838933006) (lf 124645) (lf 124645))) (node (node (lf 21242377) (lf 15419373043728) (lf 21242377) (lf 21242377)) (node (lf 32123999911) (lf 6556821374921758) (lf 32123999911) (lf 32123999911)) (node (lf 31325523653) (lf 17622152314888) (lf 31325523653) (lf 31325523653)) (node (lf 62248651) (lf 6907841270010916) (lf 62248651) (lf 62248651))) (node (node (lf 14868143221908) (lf 7047339124469776) (lf 14868143221908) (lf 14868143221908)) (node (lf 15718443557) (lf 25813876776) (lf 15718443557) (lf 15718443557)) (node (lf 21274189) (lf 16795918460976) (lf 21274189) (lf 21274189)) (node (lf 126583) (lf 6697697377021990) (lf 126583) (lf 126583)))) (node (node (node (lf 70277) (lf 197931) (lf 9021516561817648) (lf 70277)) (node (lf 86569) (lf 28491950096) (lf 86569) (lf 86569)) (node (lf 25684694683) (lf 13769684058164) (lf 25684694683) (lf 25684694683)) (node (lf 56994457) (lf 12250336224264) (lf 56994457) (lf 56994457))) (node (node (lf 74379) (lf 213345) (lf 14319978842172) (lf 74379)) (node (lf 16105367754923) (lf 13764316401688) (lf 16105367754923) (lf 16105367754923)) (node (lf 34544647857) (lf 13769696645184) (lf 34544647857) (lf 34544647857)) (node (lf 30722629) (lf 6274108103346196) (lf 30722629) (lf 30722629))) (node (node (lf 13380115) (lf 15419376713758) (lf 13380115) (lf 13380115)) (node (lf 12869161) (lf 13215365890078) (lf 12869161) (lf 12869161)) (node (lf 7614145052117128) (lf 15348108648484) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 32139746991) (lf 6908391025828900) (lf 32139746991) (lf 32139746991))) (node (node (lf 78996) (lf 10877036149776) (lf 78996) (lf 78996)) (node (lf 24878343847) (lf 24472742964) (lf 24878343847) (lf 24878343847)) (node (lf 21271057) (lf 34393335356) (lf 21271057) (lf 21271057)) (node (lf 128747) (lf 9023164487094310) (lf 128747) (lf 128747)))) (node (node (node (lf 39654023) (lf 219447) (lf 15966836652082) (lf 39654023)) (node (lf 14103628297) (lf 21246262296) (lf 14103628297) (lf 14103628297)) (node (lf 97855) (lf 54041652) (lf 97855) (lf 97855)) (node (lf 128715) (lf 14311925774344) (lf 128715) (lf 128715))) (node (node (lf 10615537167) (lf 205711) (lf 17623895038012) (lf 10615537167)) (node (lf 8468586027) (lf 6766965536346142) (lf 8468586027) (lf 8468586027)) (node (lf 5840188786643076100) (lf 28506630216) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 27577895) (lf 6908388878345236) (lf 27577895) (lf 27577895))) (node (node (lf 55915157) (lf 99892) (lf 55915157) (lf 55915157)) (node (lf 13217941772456) (lf 15414400696350) (lf 13217941772456) (lf 13217941772456)) (node (lf 14651005509) (lf 15349988228134) (lf 14651005509) (lf 14651005509)) (node (lf 29139505) (lf 14315683870756) (lf 29139505) (lf 29139505))) (node (node (lf 25443857) (lf 45162512) (lf 25443857) (lf 25443857)) (node (lf 8668436978558102) (lf 15420051472456) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 108179) (lf 16798721298515) (lf 108179) (lf 108179)) (node (lf 33866305) (lf 15965762910250) (lf 33866305) (lf 33866305)))) (node (node (node (lf 4758336132710927364) (lf 215361) (lf 8601365946358834) (lf 4758336132710927364)) (node (lf 24876765861) (lf 6767377047903256) (lf 24876765861) (lf 24876765861)) (node (lf 25954186911) (lf 7895067696074806) (lf 25954186911) (lf 25954186911)) (node (lf 33866321) (lf 8388192490790920) (lf 33866321) (lf 33866321))) (node (node (lf 27829018247) (lf 221561) (lf 8601367556971582) (lf 27829018247)) (node (lf 14914706983) (lf 11978409008158) (lf 14914706983) (lf 14914706983)) (node (lf 60661447) (lf 58781792) (lf 60661447) (lf 60661447)) (node (lf 6489412817325690920) (lf 8600949602963476) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 48049799) (lf 51179596) (lf 48049799) (lf 48049799)) (node (lf 32529540754) (lf 13766462826536) (lf 32529540754) (lf 32529540754)) (node (lf 28105873039) (lf 17620550615082) (lf 28105873039) (lf 28105873039)) (node (lf 64875251) (lf 9023164218658852) (lf 64875251) (lf 64875251))) (node (node (lf 10280713976038404) (lf 37775376) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 16257413685) (lf 12805191788590) (lf 16257413685) (lf 16257413685)) (node (lf 61017) (lf 6274106492733448) (lf 61017) (lf 61017)) (node (lf 206089) (lf 6697286402335792) (lf 206089) (lf 206089))))) (node (node (node (node (lf 99975) (lf 202021) (lf 16378886649904) (lf 99975)) (node (lf 31050257063) (lf 7261743893483536) (lf 31050257063) (lf 31050257063)) (node (lf 95803) (lf 45674542) (lf 95803) (lf 95803)) (node (lf 25473621) (lf 6696731277808648) (lf 25473621) (lf 25473621))) (node (node (lf 7048439726935172) (lf 211285) (lf 9023166903013432) (lf 7048439726935172)) (node (lf 10492234943714850) (lf 6768201681630232) (lf 10492234943714850) (lf 10492234943714850)) (node (lf 17071665) (lf 26892341306) (lf 17071665) (lf 17071665)) (node (lf 118467) (lf 7331012858114062) (lf 118467) (lf 118467))) (node (node (lf 38084233) (lf 13426107645976) (lf 38084233) (lf 38084233)) (node (lf 25681546895) (lf 7471615056047134) (lf 25681546895) (lf 25681546895)) (node (lf 31325523593) (lf 28357195790) (lf 31325523593) (lf 31325523593)) (node (lf 62772907) (lf 8596691142857764) (lf 62772907) (lf 62772907))) (node (node (lf 79387) (lf 10464719286288) (lf 79387) (lf 79387)) (node (lf 15719492117) (lf 26887622696) (lf 15719492117) (lf 15719492117)) (node (lf 10892382737) (lf 28366633010) (lf 10892382737) (lf 10892382737)) (node (lf 33215335606) (lf 13078997006374) (lf 33215335606) (lf 33215335606)))) (node (node (node (lf 76421) (lf 207147) (lf 9023990462998576) (lf 76421)) (node (lf 14103629349) (lf 5921852599843864) (lf 14103629349) (lf 14103629349)) (node (lf 13081846043802) (lf 15418957791284) (lf 13081846043802) (lf 13081846043802)) (node (lf 15422343712920) (lf 8597237140579336) (lf 15422343712920) (lf 15422343712920))) (node (node (lf 45425285) (lf 220075) (lf 17618526308412) (lf 45425285)) (node (lf 46488235) (lf 26883428376) (lf 46488235) (lf 46488235)) (node (lf 34410429624) (lf 50370624) (lf 34410429624) (lf 34410429624)) (node (lf 64344805) (lf 7329639273875476) (lf 64344805) (lf 64344805))) (node (node (lf 47001235) (lf 26894751816) (lf 47001235) (lf 47001235)) (node (lf 12866065) (lf 13215377424414) (lf 12866065) (lf 12866065)) (node (lf 8177645701662856) (lf 29973575716) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 16455422287022) (lf 8597240898675748) (lf 16455422287022) (lf 16455422287022))) (node (node (lf 5155429569463331854) (lf 6555857423192080) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 25684176535) (lf 30109909044) (lf 25684176535) (lf 25684176535)) (node (lf 30253883025) (lf 15971288404030) (lf 30253883025) (lf 30253883025)) (node (lf 67499765) (lf 6697148158074922) (lf 67499765) (lf 67499765)))) (node (node (node (lf 43851399) (lf 205113) (lf 17616110385202) (lf 43851399)) (node (lf 14107824649) (lf 7048439709847576) (lf 14107824649) (lf 14107824649)) (node (lf 8740695599) (lf 30096277556) (lf 8740695599) (lf 8740695599)) (node (lf 25475669) (lf 16785836374024) (lf 25475669) (lf 25475669))) (node (node (lf 21378702987) (lf 218023) (lf 7331843934292030) (lf 21378702987)) (node (lf 6589009423) (lf 11566109970462) (lf 6589009423) (lf 6589009423)) (node (lf 30788651653) (lf 54041676) (lf 30788651653) (lf 30788651653)) (node (lf 61198023) (lf 6697694961102868) (lf 61198023) (lf 61198023))) (node (node (lf 77335) (lf 26222827584) (lf 77335) (lf 77335)) (node (lf 13217941246096) (lf 12804952192040) (lf 13217941246096) (lf 13217941246096)) (node (lf 11688643994620996) (lf 17622160179238) (lf 11688643994620996) (lf 11688643994620996)) (node (lf 33872465) (lf 16789594470436) (lf 33872465) (lf 33872465))) (node (node (lf 25461273) (lf 11976536251408) (lf 25461273) (lf 25461273)) (node (lf 94777) (lf 28499290188) (lf 94777) (lf 94777)) (node (lf 6128138514200037396) (lf 16386966215788) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 199555) (lf 17615036643370) (lf 199555) (lf 199555)))) (node (node (node (lf 4758337233298133508) (lf 200005) (lf 15967641958456) (lf 4758337233298133508)) (node (lf 31321313957) (lf 12527360043032) (lf 31321313957) (lf 31321313957)) (node (lf 25684700847) (lf 24459122742) (lf 25684700847) (lf 25684700847)) (node (lf 34418834648) (lf 9023160460562440) (lf 34418834648) (lf 34418834648))) (node (node (lf 7259957204161670) (lf 211867) (lf 9023168513626180) (lf 7259957204161670)) (node (lf 23802500775) (lf 7893277768440862) (lf 23802500775) (lf 23802500775)) (node (lf 14112034373) (lf 14522662278152) (lf 14112034373) (lf 14112034373)) (node (lf 31333140648) (lf 6485353923890212) (lf 31333140648) (lf 31333140648))) (node (node (lf 14955029) (lf 55617571) (lf 14955029) (lf 14955029)) (node (lf 7664330261) (lf 22580062248) (lf 7664330261) (lf 7664330261)) (node (lf 32132404935) (lf 15349185540144) (lf 32132404935) (lf 32132404935)) (node (lf 65922739) (lf 11704606938150) (lf 65922739) (lf 65922739))) (node (node (lf 30781297317) (lf 7893825645210640) (lf 30781297317) (lf 30781297317)) (node (lf 8739115545) (lf 6556823522405422) (lf 8739115545) (lf 8739115545)) (node (lf 111315) (lf 7329637663262728) (lf 111315) (lf 111315)) (node (lf 203023) (lf 8597242509288496) (lf 203023) (lf 203023)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c09bde8bc9cf18efc52e71d8f1e8efa2c6132a3c38e89c8d8efc5a63c79c5a8e89c8e1329c2617085be73b9bce38f81628ecc58615c502f46b902d8e8c6f672b62f30228953366841114bcf1e716852e6f7808a25484123618d928bc9ce5461c76a731495314b9bde09e808a11b8f1e8e89c428ec895272384ca13fa386709a2c6739874a8e08dae888907241d8d3a3508d4a3b98ef63dd8fc23f19cf24149186356842a8b980160259bce348804e387836673b888a1928e79254c52e6f789528888ef68cde33673c49538e89c423c7a3ae8e0906e3ef90c28ef9cae1c9895273c4e2b38a8e2e32e49533c7895271663bf8e89c423c7a3ae8e090723f0905241b8fbe43e874a14b9bde72b9cea0ff846e3c79c5a1c99cf23aea22a7398db61349c26897a2e2108842627e8bb22f580020058d0a8eec9b273663b73898e798ebdc428eb9c598ece3a214b9bde09ea31e1b89cf21d2a3868cd9c8d8ebe2c616b878e7316387710846e3c7a3858e8c52e6f7827a162a3a28c786ee8eacefe3e563a31629cea72b83fe3c79c5a218887a21d854e156855e8e88ef673c872672384fe8e9ceba73963a33c79c5a72b9cc624b8f968e7e222731827a0229a1e688a39e8e8899a32e63a3353804e1158d4e0138f3a0bb87b58e7e22209e808a3c79c5a6879a22132881a1dc87762089c260ae85ba2f4929230d8d4e27d804d14bc52e71085868e6e29e3669cf21cf9cad8d8dcea020a33d14bc52e1d2a3628e49cf21cc9c8e8e5c4fe7398f1e716a2f68a763933668ef6104802e1ba63633c79c5a8d89c8e13fa38f739859e8bc638b41b8fbe8c5d0c2254cf8a228895273d452f14b846e3c7a3168d89c8e8e1c4ca13f9c268b19ce636b84264148fc241ca38314fa37f386859e73a63631c89cad8c5e3168d89c8d8c5c52e11b8f1e13284fe709a2c67398dae10990523f0907202084123649cea5e0ce1a14f4f1f164a31672397826f78f1e8d8c7328d8637b414a37347d90713c7cf1e131a3718ddc5fe15b6373164a36f02084018dac26e1b362fb174a2fa71063670d488858bec5a617b85ea8be636373c8d9a8a7635f226853a8d6e346430635788b82953c7cf1e73c8d9a164a29f02084113c7dc261648f1e739977b13da349535c9465354f1f164a3167238f4a35697826f7849236b8f1e37b89fa8a78f06687a3522f997798d4c9920248d9e272629f2ec8bb673691c7264809236789cd3c7c5928c59c8e3d28d5a5e09bde4658fc24718f1e2eda29d8d3ce3215d629f736901b024a29d3f3cfce406634b36184058d1d1f241b634373aa33f36484118ced05247d90995e0c08a164a31672384123618d9a7399cf25e0a3371c99cad5e0dcf23d297818ccce8a73b632f00486d18cacc7a29e632731a8be18c8d1d2440631f3bd86ed8c5c0828c5631b18085698c5c4ee10063130248d9e102486f21b8cb98c3d1d240f630b391816a15d63073668ef61bb802e104630309e86ed8bfc5be170a2fb6f39cee0588e3e15c62f7364a2f33ae9ce98bbc6e21b9802e34b84118bacc6633e62e70f680a21758429081cdb68974203080803608162e33bd8f29513dbfe72b87366f7543f50f8b6e2d4944d50fe2e25138b2e50f62e32d88b4a66662df72b9cf62529c8d8b6c34a0d486ed8b5d3ea54680de623544f5138b3a50e5dd77759d821cf9eb1775c73a1d09dd58b4c09e36b84295b1d6c637997b18b3c5261458d8637e511f05a8cb93f6ce3215e4fd747791e243b4e0f38395b2378968d2fdd1e647a8fd63f6911e4088a222fd83098b2d1be44762c77099c5a16a9c418b0ccd631c8b8233e62bf58495bf3779625071c1c66c54e0f3798dde56f4e0b3838d2638262bb3358ba23198c3589cc48a11c9c016c5c3460e24a4f336a27128bca4e28b8c356c4db166c48c358ade2b63b48ec684c62b78058eb680662b38a68e758abc88e3decf7a3dd8d4d8aae2660e6a2a70d6804d29fcdae10b4a7329f8c0629c62a32648bd636589d18a7cd9e1046297169819a8a5629b38e8e3632e629752181a252762930d2834e013628f31e83358a2d16e8a1d1fa45062832a18ab989fca962c751373f6913589ecf7289dc54e22262732788b1989bc9e23358b762c4626b3dc8f953a1dc1671384927174e8338f8579220ce8634d8e810cec56a15c83523908e4632e43270ce8c0e0c9487f2208cb621f62670b783560e662631918469897cd7e37e625b34d8d26895c18239662533948e56353624f0d7838d892c6c21d962470b182920c262432628b662d689ad88fcc621f88f5988ece9e3a4a19588ce23288e96ae0ea947188ec3b20f0936d88cd67e66383ae50c4c83320967e66383a65594c8388c96ae0e8959d2facb9a2fa8c822f062370d1838d638e23a88d98e21f2988188ed56654d87c254662371fa87d261562330ef83b252a622f6f782fe723622b73b9cea3a59c59055c1560578cb9889c08a10445e30f685e2211853d888c27a1ba621f0f483ed) (ReplayFast.packedGroup 6 0x8bd8f1e1498db63459c8e0ffa2fe8b19c26710846e0059c5a41b90723ef8fc242290528b99bce72b89421a1820e3464d178bd8f1e1499c8e8bfa2c67099c5a3448db273b9186345874a1d4875671d9cc6426906e3ef908a3f1894272b509b8bf9c420f6a382150883e05386e66f38d42192a4013f1dc8e7098d161d59cc61d49c761d2a2f636c9cee36883fe8bf8f1e8b1846e0059c5a1a1820e8f88d1b19297f2906803a07d88ee39e8d421b94d178bd91867098db273b8d163c78526723a2fe8b19c420f6846e0058d1a003801a05384226f3904e4148fbe3f09cae4229072426a3821b4883e2119c76731864a5faa40200e8d421bb4d1b8bd91860fe9c2636c9cee3688d1a3448d0a72383fe8bf8f1e8b19c420f6846e0059c5a3f1854271d906e41c8fbe3f0908a42d90fa414842200080960289bce5fa9cc624da3422039bde0bd827a0aea2ce0138bb227e89928ee57eb0ffa2fe3c7a2c68bd846e0059c5a19297ea25686865fc820e23d81f58d0c28a8bf8f1e8b19c420f6a2f611b8d12150906e3ef90b6723801671689369085187020a4290ffe4328d083fe71d9186010802a8bf8f1e8b19c2671083da8bd846e13f9ce61048dae34b842690dc74a1ba6433461802a90acf1e8bd85263618411909dcee1929bcd8d0d186052802a8bf8f1e8b19c420f6a3410ffd186052802a8bf8f1e8b19c420f683fe8d0d0523f090721508e1a8d043ff0528fc60ffa2fe3c7a2c67099c420f6a2f611b9c5a109a2e61d4875a6f39c8e73184fe192a32f8ec9ce53f1e2fe3c7a2c67099c420f6a2f611b80163448d1636b8542739907241d84fe3f08fc6723905242787528cb8421904d1fe4755187052a2fe3c7a2c67099c420f6a2f611b91861679cea38681521509bce8f9d0768f2a2e5461e2f611ba2fe3c7a2c671083da0528d12150906e3ef908a7169cae7098dae73984fe72389428f986850ffdcae90983fe723a412010a2fe3c7a2c671083da90aa38220f884646186e190adc268bd83fe72384fe7398dae8bf9c4211b90723f090528b981526f364278bf8f1e8b19c420059c7672b884a5fb83663decf7222343ff8bf8f1e8b19c26710801671683fe71d87525fa9cae21289425fb97f2239887d0ffe2f690483fe05280428bf8f1e8b19c2671083da11b9c5a9099cae250a42a1b886ee1d28d3a10990523f090723de854290bce1e73b642b72b814a8bf8f1e8b19c420f6801620fa35d909e2f690483fe8bf8f1e8b19c263688db273b8f7a72b642388b880d3dec0428bf80163c79c5a25097f23dea41f90586ed3dec04601083663de888a239a41b1baa4173508e79904e2fe3c7a2c6005975d8bfc5868bf8d868a7640b005883e2279cad8bfe40a8bfa2f63c79c5a7398526903c62e8ec640b1618f1e056857238c8e3e88a640336d8e798fdc5a68fc80a2731a3f610a62ff161a2fd8f0d04e47c908a1a162ff9008e3e8f0a2fd900e4028bd64073bd9cf18bfe2f68bfa40313f9ce63c79c5a8eccea273b62ff8bd84fe73984ca7098dae0f5846e0058f1e716a3b26f380a216f842a4138fbe430a2fe18d9cc672b892e22763b338f816218ea3b18bfc5868bf63ff47490c98bfc0163c79c5a8bf975d8fec08a366858610443870e181f58fdcdb218d9ced8fcc5a60f58756109842236c80a273b863a6f363ef3908cb98fad1d246963e7054a3e30879bcd8bdc0828bd509747c9095409c8462264fdf3f79025473cf1a0a68fce47363c78f18f198f7cd8610362f71038d868bd63db1909cc58f5cd9210363d341b8fbe43088998f3cdc237f63c72ec8bb62749cd98efc0c230d63af26489d18e5cdb6380638b46b91c98c1c0be118487b0588e811bfcdc273946c73668405005c6fe1b186fe21e8016366a36e73c9c4272b884a1c99c768ef9c8d1bfc87a005883e8e2a39672386fe71da30673c87328eb63c320f815a15d63af6f7808a09e841234b86ed8e5e3968e2c87a0058586710a38a71da3ae7239cae8efc83e2119cc61da86e61b88ef609e9cf21cf9bdd8ebe38a71d887a005883e8e9dcae1c887266f7a39f73ca39b09ea31d8e2c87a161801671091ab2129cad3f4cfd246a633747c904d21ecf1e71683d60f683de7099c4271da38a1329c8e8cd83fe72b87221c989426f79cf209ea31e3bd855a157854e218887a21da39d8cdc3d6709a38a1329c8e8e69bde0228412366a3358e2c3da710a36f161a36d005c0163c79c5a8e98d92101840e162802e0229cae7109bde1cf870a73c9c763bd86ea8eba38a8e063a700586c673a8f1e7168d868e963870248d9e103631736686c7020840d14bcdb637f401714b9c768f0a3ce161a3ce13f9ce61329c2636ba3be14b9c7611b9c428e1a3821b190723f0905210a80168c59cea355a3c58c5e3be8f39c428e0906e3ef852e71d8f1e7169cae1c3a31673c63cf020852e71d84123669cf21c39cad8f2cfc641563c75e08e1a420918f3488fd246362f77398f1e8bd9c591bfc6fe)) (q (ReplayFast.packedGroup 6 0x59bfe0f48d7201883f640f91d243289d23608d8e7399cea22988aa3a288462499cee731861e24449d32ed9cda2ec804a00b89d18bbce1a3936263259861a1ae56e715f8575472c9ea01350fb3b980166ff83d235c80620fd904246b91ca3c548772628bb626c427f71680166ff827e11c9c2611b876e1289ce6370846603180ca00e9a1e68888761ba509b0f4814e14e9076474903e0fd487734b8efa30d883231e8e0509fdc5a09f876e43e883e21d85a68bb9c425b9909a0059bfe34e8dca3709cee7398d6289856e720f80be5b99bcd8bbdc5a09f90fa21d862e73ba22a3a89ce65d7cd7a139a3cd21dc76e21d975e116846a1398dca8cb62630059bfe0f485b6387853e41d91d240f83ee018a2226f7575f1db95ef00e86e921dc83e1db9a2234e846a03180be6f396e6710886221d86d6731839a171837a57b56e70059bfe0f485b2053853a41d91d240f975d43ec27e1db96e68988d3a43e84698a8ce7e0dc8ace06e62631db86e55fdcd36350846a00e86f15b9c27e1db97f643e96e55fdc27e1db8d3a1b956e7716827e1db928e11984e65fd9c42426dcae1db96e640d91f241b909a0539bce898863e8a7dcee73185e338785e15fddce6716a40e09f509b0059bfe0f485424268e1e211a3da73b528f169928e5fac036010846a34e86f14a3c5a65fa846a00e80be1bc9bce35085b24a357eb1698d36372857a73b85b6710427f7169c2609f85a616fa2c617085ba6f39cee731816238f886215e427f09f91f240d975f72b96e70059bfe0f4892e73c8ef65b99cea35a83ea0fb944e01a9cda3658bd63ca56e73bd90b60059bfe0f49a1e6888d8a46183e60fb944e35d8d628889cda7398776264808e2f58a2e273518736280166ff805201a80627369bde2648bd6274492f0f48d721ce83e909fdc26716827e41b904e0059bfe0f4874a46184223688d1236c800e0289cee6f385427108e3e18e8e7909fdc26716827e1b886ea3bd9cf20059bfe35c883e0f496e671088627319cae24b873a56a83e95b9d06e413853e14e8d12003842909fd06e71680166ff83d200b804a09e9bde018827e5b986e634b8ee63bd9cf235c87420fc904246b91ca0059bfe1d08d728f156e720f80166ff9bde01883d214f9c422189cc672b944e24b95aa0f9427f0059bfe09e9bde018906e4139c2671683d23438d12109842a00380a26f3827e20f909a71088627319cae513892e0fc95ab40f91d246ad0ca226509b0f4853909fcd0e0059bfe09e9bde018827e0a0804271683d268886e634b8d3a3be8ef673c87420fc903e47490ca426851e5b396e646a9c423879cee1929cc6233838e56a528f15e9c41426c0166ff87423849a1e688909a15e9c423879cee39f8b0a30d8dfa28b8c6a7368bb65fd509b0059bfe01883d234383f240f91d243291aa7108e1e73b853a192909a73151ab18c9cc672b892e22a51870059bfe0f4874a1db9c2611c842543ec03a1b850b71dc827e1ba4fc3360882a20e87721dd831e3efca2e30d8dbe3814f1f31a8c35347cdc20059bfe0f483f60f98d5211b8dfd346c0ca1194d17023a2a11b5c0166ff9cae51387061ce9c7673c876e0ffcef688840173c79c5a8bd83fe00584d28e345378f48545005e2fe7108d160059cad0d8c3660d8804d005cf1e716a2f60ff84ca72389428bf9c4200597761b59c76212977221f88e623a85365d746d73c79c5a8bd83fe1329c8e250a2fe71083da00586d673185ae211a3d214f46d70ffa2fe71080163c79c5a346878e14dc5b616c9cee6f38dca02fa2610ffcf1e7169cae253a2f63c7853613f9ce67168eba73a859e8bd853613f9ce63c7846e8bf9c42709a2c636b86d64228fbe43083fe0059776206a40a8bb46d78bf9c423869cea364a29e8bfa37e71043ff7099c768bd846e8bf9c420f68f1e8b1853613f9ce636b86d641c8fc241484261d69cc68b99bce71690b6347a2f60fea2fe3c7a2c671083da709846e14d84fe7398dae71d86d641c8fc2414842a02583fe005928e72b804e21297ee0d88f7942de2fe3c7a2c6005975e709a2f611ba2fe71083da3c7a2c614d84fe7398dae1b590723f09052109875a731a2e66f39c5a347c64a8ec46d7709a2f614d84fe7398dae8bf8f1e8b19c4211b801646a86d5345ce1a8d846d70f6853e14e8d1e003801a10aa33a1b545378bf8f1e8b19c2671083da8bd846e72385263618d1614d9c761d484264148fc241ca29e8bf9c420f691aa8e045373459c8e8bf8f1e8b19c2671083da8bd846e14d9cc61d584264148fc241c91868e0909b2119cad346cd1a5dd453714d9185422c3da413906e10a8fc70038541346d75e23c88ea8bb453714d8f1e167a22914de2f63458f1e1499c8e8bfa2c67099c420f6846e36d85361d2842641390523ef8fc242290728e0883e3469bce0538fc5346c74a19297ea00ea41d14de2f63c785268bfa2c671083da346a38242d853642650b78bf8f1e8b19c420f68d1a3f1e37e1504d1b) (ReplayFast.packedGroup 6 0x1c783ea40e91f642e8946203a30288b4a7f15f9c4214d9c260149c8e0059bfe11d83d21669cea35a9cae1c783ea40d91f2413906e29f9cc640f91d243290c21a7868a513883e244544f0149c8e25180166ff871e226508b1769089430c0166ff83d20149c8e72b8d6a1c784760fa904246b90163848d42430883e1bc90fb09a827a437508b36c9089437c0166ff9bde0189c8e1c7a355430c0166ff83d27239cae35a871e11d83ea40d91f2413906e29f9cc640f91d243285468cb814e6f3824241ea2de227507b25b86b929fc7568bd45370149c8e0059bfe72b871e1669cea35a8e1234d857e71083d229f83f60fa800611b9056731892a2118535415c60e1e3845d29fdcae38480166ff83d240d91f241b9056151883e29f505740f91d2432805272380166ff9cae1c78d360539bce02f8612347c46a1e39cc624a902529fce120059bfe0f4854615088461699cc61e397f5274c05272380166ff83d20fd83e635884767398d1e70948df03284610a0c3d211d85ee109427f0059bfe17f86027099cc611da3f1014c27e0a088de274876a014892672b876e709874a20f8a7e3f0c57e7104a7f73180166ff83d28df91f243088a1237da22274876a014877209f82828938972207892672b876e7099cc61d2883e8be8a7e7108fc2437907247d90da2374fc353395c60e98d025d94a7f274876e709876a731a2fa68880521dc827e89395ea0de9bce18197691b5cd8a3e3428327480521b687761dc827e3f080165139cae20f8a7e0059bfe6f7806251383d26879a220fd86d635c9ce60a09cf13f0c27e41e859a6889a1e09f805241e9056736a3c671089d21db9c261da9cc68be9cae1d2883e0059bfe0f4a37e47c903643e86d6739850a3f050fb0059bfe0f4800614e907247d90da43e63c7363a2ff38c8e59415d07a72b89d21db9c261da9cc601486da1d280166ff83d22678d7601a9056710a2fe40d91f28dfd04e41ba2f58bfdcae0059bfe0f483f60fb86d61ce846e7399cf235ea37d437c0166ff83d2178853a73b814e1889bcd415c9d21db9c261da9cc68be907a72b80521d2883e09f80166ff83d238c807e05690fa0628572437824218291d26f39cee415a2fd41ed07a73a637f3ca8dfe3828bd236f8a6d41ec9d21db9c26014876a1dc827e72b874a41ea33b15f95d30d48f72222507b731a2fa01f80166ff9cc620f83d268890fa43891ae41e9782710815a06282428939bce24c837a57450fb01fa33a062815243e633b09090fb6f3893228bc37a236428335f8281274c0166ffa33a8ec9cf235c805220f83d272ba37e28b90fa73a827e274857e7108e1a8cea3b273c9cae8df80166ff8d72014883e0f48006151907641b91d247c903e43083ea227846e2498829274d0fa8cea3b20059bfe27480626f7a3aa88849d38ce89d28df9cad274c0166ffa33a8ec9cf235c805220f83d20fd903e47490ca2749c422189cae731893222749d340d91f241b90fa73a80166ff805220f827e0f48e1a5e0854616989d20539cc66f389668eec2421ad638f8d1903543ec0528e3835243e63b33bd86e9274c5de17489d26f380be709638f8cea3833bf86e9441d16644150fb09f859a43e637f0059bfe1cea4061ba63438cd90358cbc0166ff83d2169861e90b853d8c2cd2e473cd4239646d70059bfe35883d21b550fb6879a2232e836e38ba22234b8e5928bca7e0fd46d70fd83ee1b58a2d3efc9e629e4a7f40f91d243288a528bc47e70949d316985d270984d611642831428fbd014c27e0059bfe014892672b8a7e739850a0a087721dd8a2e73c873a2744a2f3bda31e8b6a32d274c0166ff83d26879a2235c88aa43291d240f83f601a8e0a28b9cd90a0dcae0059bfe1b986e23b98ef609a828209e9cf26f7944e35c806227491cd29fc27e014897273d801629f86e61b88ef609e9cf26f7944e3d090f929fc0166ff8d6209f805272b896673183d21d2876e7098dae11f8a7e40d91f2413906e8c2842e8bd80a271081626f34a7f0059bfe0f483ea29f83ed8c2c0166ff83d2413906e109a2f616985ee7108e8273b40530059bfe0f4a30a1d2876a1db9cc6709805229fa3427398d6236b847e0fb903647c904e10b842602885a617485ee6f39c4221e9ced8d0e30a1dd877209f9a1e688850a8d09cf23bda31e35f827a3efcf2a20e8c6e3ef8bdd8d0c0520059bfe1ce9cad29fc0166ff80626f7827a8c79cae1ce9cf1014e30a1db9c261da9cc61dd87721d2827e0059bfe0f49a1e688a33a1bba31e34b8d4a73c8d7229f83f60fa805201a847e7369ce628b89c929fcd420059bfe0f4903647c904e8d09ce636b847e29f842602885a61749bce710a36305885798d0cd3a34b850a37f633b0a0a32f09e836d8c2c0166ff83d21b986e23bd826a09e9cf26f78d7201887420fd904246b90160a582f620b62ff36c80a210c62f7174884614f853a344800e10c49d30109a1e688a2f62749c418bdc57e5b9a30a8fb49d32ed9cda))) (q (q (ReplayFast.packedGroup 6 0x149c8e24a801628b852206e8f4673a8d0a4099c413d1c94a11b895e40f91d24328f4671088465134f47014801628b852273981ba8dd8e3e8cc4d0b38ca37528bc46e1379c2672b81ba8be8052723875625280166ff83d2257903647c904e8df84267108db28fc9cee15ace3e15b427f09f9cc606e805272380166ff83d2342847612a856a7099ce671086fe6f385de0539cae24a8846534853a1f6907247d90da28b4d0b252970109fc94a7319cae09f8d0a7108f4615ac1ba0149c8e0059bfe11d84aa7099ce63708569342c052723892a06e80166ff83d221196be11d84aa7099ce61bf9bce177814e14e907247d90da342874a28b4d0b5af978a1f7979d09fcd0a72b80527239cc624a82f625281ba11b8692257903640e91f247d904e41b90ba203827e1d287567109c2621185e25d89cee1778dca6f38fc302f8469342dcae0149c8e731892a25281ba5e688467108d0a11b8f47257903640e91f247d904e42e827d342c052723892a06e979a2119c420059bfe5b08d0a11d856e7098d3615a4d0b24a80166ff96c25e684762119c2617f9c41274cd7a37084de37f456b17f856a00d846109fc2f62529cc606e80527239a2209f856a15b803600a804201181623508e3e1bc9bce73b874a0b685f6203a2aa5d888ba571494b014a3a672348671e38dc2137860e11741bb06e8fc114dc7963cf41bb14d80520059c267239bfe11d9cae1c7895e40d91f21529cee06ea2de40f91d2432805272380166ff871e22a454b387908906ec54a1a79cae0149c8e0059bfe1c785367098476257903a47d90ba2748a7e6f3861a06e82f66879a222198946203874a5d9a299152dcae0149c8e0059bfe1c785367098476257903a47d90ba2748a7e6f3861a06e82f615285da73b894a73d824241e494b0059bfe1c7894a2058f463d39cf2739886b35f852d152dcae72380166ff871e11d89d229f9bce18696dd14dc05272380166ff9cae1c783d221a853612a9ce637086fe4159bce731814e1778d0914dc05272380166ff871e06e82f6257903640e91f247d906e42e8536152860e185a29d152c0166ff83d2461845e00e80be34e8dca1bc9bce73b883e0538e1e179854921ac05272380166ff9cae1c783d211b868a257903647c906e21a8dca4378ff773b9bce347ce1e179814e150486b06e82f672b846e0149c8e0059bfe1c7895e40e91f642e853640d91f23fd906e1a2869e0f4846a00e809602f9bce053886a7318d1e1799cee1b8883e1518e1239e4d1f05380166ff83d214e854220f8e12387890e8a89ced21ac14e22b85de43045370149c8e0059bfe1c7874a1e3880e24a9cc506ec86a70981ba02f861214d857e710805272380166ff9cae1c7895e40f91d24328d1e437c0be46185360149c8e0059bfe1c7895e41091ae405903647c906e34e8d3e1118dca73b8e1e43e80520059bfe0f486f220f8546052801a013807e437518714d805272380166ff871e257903647c906e118845a372878e8a746ff1848dc2137a30514dc05272380166ff846e12a86fe11841bb21a9c2614d857e7109bce06e85a61798e7f73b8d0f3728e7906ec57e710814e21a9c2614d805272380166ff83d272b871e34390c2183878e257903647c906e3fd854214e8e1e20f9cee3728e7e415846a2b3869e02581ba0dc890d257c0166ff83d225750c30059bfe0f49cc6211853a41d91d240f83ea35a859a73a4d0f0149c8e0059bfe72b871e21a9c2615f9c420f4846e12a9ce637090567318d0b24a88468d7486b15f9c420149c8e0059bfe11d89d221a9bce5fc8a7f02885d60f48a7e10a8d0a34483ea8e394cd29fc3d2413905247c91f640d90720fa8d0e53349d30059bfe11d83d2731875672b871e8df91f240d895f0fa892e0f98d6a73c918673a486b0149c8e0059bfe11d841614d857e7109a1e68890c225789d273b886673d805272380166ff83d272ba2de1c7859a73a8d6a0fa903a40f91f647490ba432889e20f8a7d219c61a53b88822468b0621a886632e49d30149c8e0059bfe11d83d238785da36c908a10991f2414903647d9072150800627497f31c79cad53bc61a5fc495f18690c2105853601480161d2895e8d594ee73b97f3900852222081d241e54ef0149c8e15f9c4217697f253b894672b57f30149c8e1f287d25fc6357430891d736c1f602e8c35257dcf6430874a0149c8e0059bfe11d853615f9c422579cda1f2a22e8bd883e72ba3568e7c3fe73c635756a892d433d1ae43362f709e86e1736dc8e257861a0059bfe11d841653b94ba17685229009ced5d9c8660e0890d430c05272380166ff847625b869e1a99cae1c794b20149c8e0059bfe72b871e11d9a22340937a0149c8e0059bfe11d83ba5be4a7f0149c8e204880e3d1a39e88b45370149c8e0059bfe1669cea72b8536709847629f874a0059bfe0f48d6a0149c8e1c783ea40f91d243290c220f944d430cd4243054cf05385d615050c30059bfe0f48d6a0149c8e) (ReplayFast.packedGroup 6 0x1b81318ddcd3a37f4bdb2e88f262f6635f3378346071a3570db82b60a9a33305b804d8cbcc320cb632733689e230d511b1cc87427a150d733790d5440ca3e30d504f8fa91013f2cfca4464a1f276a282287904e449631b1069f558bfd0562864fd73f589618becf6e3da8d4d8baccb63e562df4789119427d1d242762c71f7a2a33cc8f612efcb9a2ef5c2f3379c2d8a7ccd633f624f268a1fd892c9da2884fcb47891b5008c0224598fc988bc4be703622b0c99f5f0ca82da20a5cf730b832973adcea4795cf33359c2f31d8cfd701dcfa701847e70b512f47f912d73bcdb639d5ceb3b791bb46f91b9716df1e7d787167814bdb26d8bd9710ccde8934e877c484be3a1508743d9085709da223d647ab3c18f8d1e9c7a630c87a96ffc2ae0b68c6e0cb503f337903d6f7cafa0805bcf049a28d688e2864765a1f046810201357f73c48f5906fccde0d1838a07181be093908a0ca57f32e8a3255facc7a0cb50a747f90a5437c34633782d231da2366c58cfe25a90de0db579f054804d5e6ce26396578b3d6a412429514f47f914e2fe50f343d90f15ddc15206257673cc87ce89257633ed8cfd5b0cc5a3778f615afc8e625d56bb0d190d9313cc4e2d98cf1380cdc238055cb055804d571c10256ac16e42254ef076804d535ccde23ba24d534ccb63e3544f1ce9e814a3cf723e351ab179a03d2f8cba22f851872e88bd945ed17e45e414738985e1050c1420098145450cd7a38051173aea0fd43ec7ca1d950df0cd815202a9089436ccde23d82ea0e341c70b981c5435c35a06f838942cd0f642c50cb38c8571430c2ae0db50bb232a0d1422c2aa0a8804d41ec9e229e506f2899057450904f47e911540fc9020baa24d40ac2d20cb502345f90293fdd17a45f91e93f1ccd68ba43ef01a83ed3f0cc6a2f74f4741391f23f84e7f3748dce30d4e1338f8e79346cdd23464d0b20a878a237cc3637488dd28bc0b2118494b45f902106ec05271d801606e9bfd238d09640d489b370886735e8dfd178cd7a39645af160a2fd152cd7e37f400b0f486ce00283f506ec70672b40530059bfe0f4805272381ba716849a219894a226903647c904e16b9c2617888e2731854a71086328fd9bcd152c8e273185e216b9c26219894a226903647c805272380166ff81ba716849a1528a7e90948e317885a616b9c26219894a226903647c906e413805272380166ff81ba716849a0f487568fc84261089c423448fc5178c05272380166ff81ba716849a16b851628ba2c6219894a5b345af219894a226903647c906e06e80520059bfe0f485ae731878e23897f65fa85e215e9bce7108d1e73b8dca117a40214a48e316b9cc6219894a226903647c906e0059bfe0f48626190863e3fd9c41178c0be257852a11645af0149c8e0059bfe06e9c5a126886616b874a4a38936252889a40e91f6423868617896ce14a895e8f845e306e9c5a21985ae1d2928e0149c8e24d894a0059bfe126889a40d903a47c91f641b908e1a188e27108d0a6f386461784d0b06e821e71648e321981ba34245af06e886616b88e27108d0b18ba22a15dce32056858e15d48e316b85a60149c8e06e9c5a24d886625280166ff849a226903640e91f247d906e423868617886468f845af219894a28b9c42226903647c906e16b85e373b85e272b45af342805272380166ff81ba716849a28b9c4216b8936219894a226903a47d908e1a1820e40d91f2435906e0f48d0e73a8e1a150814e6f380be07d83722384d0f372a3b5342c1ba7168a2e71085ae0059bfe219894a226903647c906e0f4814a1508e123878e7d28bc15a21981ba3a0857a38ca2290a0c75636c8281257cdc23f0489b0149c8e0059bfe06e9c5a1268f45219c83e0149c8e0059bfe72b871e06e9c5a250849a56a895d15bce3215b41bb06e9cad09fc15a8c641bb014886606e894a257903e47490ca723894622a41bb219827e06e805272380166ff83d220f88627109cae1c7895e40d91f241ba32e2269cea3868a2e151489b09f886271080166ff9cae20f8052723871e219895e40d91f241ba32e06e83d2226853a28bc14a0538a2e6f3486709f805272380166ff847612a9c262199ce5226c27e2189c4206e8052169889a00d81526f385e61759cee7098dca1e38469226c5a672b8a2e6f385e62268e2673b4a2f7238242062802601f81f623ba22e0c994d5226c5a617985d673b8d0e709479b056857109fc05272380166ff97f209f8d0a28b892620f9cc606e805272380166ff9a220d49cae22690ca474903e3d1847612a9c26739879a1bf9bce0e6837a5724d0b28b827e415846e34250738ff903d342c92620f8d0a3d1903e47491aa72b4d0b0149c8e0058d0a6ff505706e90560149c8e0059bfe34296b9415c05272380166ff847612a9c267398dc2119803a1ba902734b8dfd3d1c95e72b4d0b1ca872e8e79bdd28bc0166ff9cc606e8052723893a5fc977509fdcc609f9cae252846e257903e47490ca)) (q (ReplayFast.packedGroup 6 0x51c86c219da00195accbe2f0a28645b8cca51e83ba2d79585959d90a94983ba51b995a94acf32501652794c959a656ccbe709590b94b8f5a47590a66429c2633199cd642d59264299570b1976564dc39e5a858d30ee83ae5288b7247f533763499560e9933664d9331655d3664d899372d691fd634d3fe51494663cca559598e52a949565b3358d0232e8a9e552caee6c58921505cf92392834a2eb8042505995a5548c4a552996233597623408cba31c8b222a0994e64e8cc62ad554b0e983ba598a56e50754173e38f060d28bae010a56a95998d25528c6288f91ea252a43e64d99560e983ba596941695bccde0e28cba0748a9d64dc34a2eb804233597623408cba31c8a9e64d8b7e037941595acf3263665673119c263319951955c8260d4807e0ae804209ea55625a88ea945651f546a51e5896563311a55f3c4a55b3319c25955c82601f82ba09e8352954cf72221654f377a2fd952cc463318f123cc9c25951c9a22ef552f3cca5320e794054fed52e0e793f95a9d59667883a65a9654354b83a658f653f3cc991194ec3a659265373d68ff73fd8cc994ccf3254e652f3cc991994ae52a52a83ae567652b0ee839e5ab65274cf936e0e99471948cefa88865173dca515947c39e4fa64a3268a4a1946c14e16c8539945c88e3e490cb16390c9944c70683c650f23aa275942c39e5a965071578d4d940c38e0b7a4ff01f82b993eccb60db64f718c85a193cc12e20882da8a34fc326e82b63f064ef370846993ac02a04d64e723c8979938cc422ad64df058804d936cd7a3e664d7429901d934c0b28df49ff27f8f5d933c9a285b64cb2028de219f80da13064c737c8df635364c33898d4d92fc69225e64bb0fda4b7442904992ccd8e27264af3cc87ce3d7435b0d681de0e264ab2eea4a78fd8ac9928ccc68a0a3f62ee649f2ee9a223d4649b40491e9925c7ce3d6649330a8a79923c2da0cd648b04382d60ca648737887f63d96483049832591fc086271647b27691dd8fcccbe30f8b4e268a3f191dc39a91cc1da079804d91bcdea8b1646b8a4836d919c0d208e50d70b490d60719089918c1220cd4f031b68f01917cd9e8eb645b0b49b15915cc320cd64530b48335913c2d68f4644b2788b8d06fc2d206f644732b8f95910cd3a3ca506f2688cc641b8bbd709dc262f0643f0b187ca0c2643b02189c990cc1ea6c5642f0ba9b1590ac4463ce8dd5909c07a04d64230d48f72906641f02a8135906cf923e38cba3628e2e3966413315829247f4bfb0558189288cbfa8b28a21903cc66341505728990562ee640b01b818a00d81352c1e29a2c18a9d8a8c7e28a864072788b118ffc07a27142e30bb82e18a2e28a2ee4ab72688bbe2ada3f744a914547fccbe3c491fd8fccbbe8a1916e33262d3071a2d18bfccc6268a2fe2ef63a344d91c18dac17a27262d305e824605b9b168aac2de01362733039b15891cd9627240538e880515e0da222ee54cf358a21d480c3520db51ff332a28a2f051530b78285214c85245451fb8a18bbd455c02245551f736089c9478d1e23d451f33778a25478cbf228651df2a18ad5474c08e27251bf36089c146bc07201e8bdd467c0b630d42e30b8804d426c5b24264bf73178bf5462ccde8aa5183312a245446c73e44643ef35d83ed09fc57e09f517f0f594cd459c48689c51630f7a36943dc4968b44cf30f69781108c3d610846d30f786d11b3c3de1b3442b0f5842910cc3d610c44270f58425150c3da150453b0f68539151c3da151453f0f6853d26bc98a26b49b326289b12f1cb9a2f143eb0f483e90fdc3d20fd4adb3338ad92f0cb9a2f04bbb2e68bb9332ccca33c437f334837d2b8ccce2b84ad73338ad52b7ccce2b743f30f483f10f9c3d20f9506b43d9069404d17e404500f45f900d3fad1d23fa50ff47d90fd431d1f6431503b47d903944ad1be44a500b46f9009419d1be419515f47891dd449d1fa44950a347e90a1454d1fe454427347f8271439d0e6480515b439919d442d0e644250334599031400d1664004fef4598fed438d1ae43850bf46b90bd405d1ae4054d2347c8d21277d1f22774d234608d21455d18a3484c934588c91454d15e3244bfb4548bf9443d15a2fe50134558bf9277d10e277427340482718facdae10bc3d610b4c4f3328c4d42dcef642d63e30d1a27f0b4838d88fcf3288f4fc32e88fc15d8ccd65d84d1f0f68d1d071ccde0715b173379b1571dccda89f49c326489c1273c9922734f032ea8f010a1cbae0a14d033358d0133eccd633e4be72e88be52f7cba22f74a9f2668a9d271c99227149cb26489c92c4ccda2c44d073358d052c5ccda2c54b0f3368b0d2c6ccda2c64b1f3368b1d014c05271d439733783950e2ccde0e2438f337838d899ccde89963db05e816e8f4c04e42282ce0ca4cff3358c7233f63c70d182ea242839b337839988dccde88d63b72798c358e9ccde071816e08f804e0b79b158e7c9e22de8a798e3c1ce0d789060e4ccde0e4637f) (ReplayFast.packedGroup 6 0x1d8453314ca565428c96a3e38f06263991a40ba4ae3c6ccc62b9da222f0498f25a8f8e3c187be3e898d24cd47631ef99ce3e88ae63cc995a671474732ba2fa39c8b150f1c82601f82ba0d28bae0128cda029896625a83c639c8aea1908cba14783de8be43c72c8882601f82ba09d8bae33680a623e896625a881a955a2f60a2846e2638b1e2a08cae3e38f923c18e4a15d8d8a1958f2a10584e63bb8c3630e83c662e8d2262843c70d28cda2eb896a90681822c8874633883c51d1c34a3368bae25aa41a0608f923928f8e3c18b2222b87be3c687461d88d223d0d59694294691d8d586515839e5a547473928f4267187461b099511d1cf321d890aa42990a28a191d61d18bc692b83d201a8d760fb90464418dde26b4f432c88d2240b8b763d0502f56499365194f4366b8fb251b959a37780de71e4f1b2c899026448d233318ac28fd8bc12b9c7be3c68ae659195360e794012b9cd222b94f1b4fe963d348d52e5924ae77098cc6640498f2c8882601f82ba0d28bae0128cda02988fa259896a206a5568bd828a30189d627b89e22b9a29e32e8f6a8be83de1478416189898e3e1a252317ccea317841e95c98928fc98a1317d88a62c98be545989a317a54d33ad44e5f88ac73e889df5ad83a6569498f259896a22b87be3e685a23c186d25f8898e31489de2b18fa247f4ac73148fa23cc8f5a47590a63ec8761277cc523e891fe950498f168875f57983a653946d363085331078532314a56914cd51a0e99625107e57663143df35fa4d90f1d6620f183cb0eb83a64d043c73e88c5263491fe4d940a701f896625a8826206a5568bd828a249846e0ae803a010804a09a834a09d841e3da8f6e15e89220dc838a2b18f86339875e3498da289681fe2b38cea46080a661aa3ae0f183de14c83ca78793ee08d9e322be8eaa78e43cb35b846e01a83f2410902e8e2982a7e29f7a0f28eea08a8f1670e8f421449fad14cde2e63e9fa50f7c46e0f7853235c982a829a02e3ba83ea410902e8e283ca3c5822a3d09caa144a17114cdeaa2129e6d0f7cd6e0f7884a60a96590f7cd6e36885327fa9e4e3ba806a0f783f114ccda214c83da3b38eaa7ac8db67ae43db0f683ed14cd04240b83de3ba83ca08da0aa2be95490f7d03635b898a0f68d2214c97f90f1c46e59783de0f1884a8109ebe85e83ee410902e0f282363aa96a50f1dfba78f9fca35d9829029c96625a882624980a67f8a1ba81f97ee83c40a71ef846e7968eea7909b766dba0467b08d720fa9036410909640ba38a1b483ca0f18f1a3c58f320b1822a312830a730901e13881364539f5627e898e02989dd790d8fa7979e425fbc84a5fb86764f45e5b82f9e8263ecd7260ac3ea41c88a9460d182513d82a63e944e82f58fb1c387167b0582b7bea51286e5183460965e60aa0421c19e5960aced63aa96a61c19ef62be9ee15a9e18e2bea1b1597dffe3b38eaa8388db683b5183460870e1ce965b7918ece3aa9e7636d9e79460d1827fa8ece82b8db6552ceaa82d51831c59e4e3ec8f12439d83e19d94793ecd9121b0995d33ac8260ae8042206896a259803a012841e3daa5563db857a2488ac6339875e896828a33a8cee3e88c521ef8fb20ee946e5018f123cc99593eccc52566a5323c4995933bd3ee0ee951d33ac81a20989660ae803a010804a1078f6a3dba556248896a15e8ac6339875e89695a60ee94791d7cd4e3498e5635e846a1d74ce7364a57d2b1cf9a3ca8d263668d7e11a85a21d7c51e8e98189107c8260ae834a09d8bae010803a206a55695b896625a88ae8bd828a1ef892611b8f8e3e48f063928d8a15d8f2a34e8d4211a965a32e8a822a7954a956a57a597841e33b8cea339875e2f0914644a8ac265398fe60a86c27e39ff616a9f211d7d5965a983ba0e281d251a441f658959e64599e260d99ca31282c61b08cc62f0913e451914a429912a3f7875e2b08ac6460841e08b89aa26880f23ec90e63fc565f20982ba0d2896a3e48f8e362a57e1ef881a0a2a5560108bae09da2f6956a57a95b8f2a3508cba2a7965a00e8d3a11a8f0625988ae3e8965e670994a56098fa31182c65d990ae429894a475918292b80d2376851d597e56e32e954a9068182960554f54c96420e793fd506d65e553839e5065d331b09d324da933a51982c23318bc25d990b24525d332d89d320879ff5960d96651d983a64686c22d886767fd657f167841195ecf9295b8f8e3628f2a3508cba2a7965a95d951a62f83a60ee96264fa81d20e265773e898c1959d3e6588839e545655b2eb896a3e4834a95b80423e38d8a3ca8d4232e8a9e3bb965a25987be9598f9295b8cba3e38d8a3ca8eee3c1a55995ae56a3cc995a95cd5120e9961d95ad4fe0e99605956e56e248838a0748b0230d8c3a956a57295a98b595ce5260ee93ed956d8b262698be94ba559959cbae0d2a56e010a566505656f3378921959d65a3e38f0622b8cba2a789220e281d22c08c3630ea56667aa56a6459836)))) (q (q (q (ReplayFast.packedGroup 6 0x2987aa591839e50086aa3ed89811d8c81a02987aa1d899111eac3460db47630298826206876258194fe33a836e32d87a933ae2c233a47ab6118fb61ea8d022c88c463e48e4a1d9984933ac39e4f347633c48c4602988262068fb60db8d0233f8cb62c88f923928cea0a4876258d963a3d0ccc6268a4a63174ceb549952a1d9ccc6268a4a91d8c36e32d8f8e3e48cfe0a48d8a3ca8d42270876239681820e787664fc89a23779de9323c8ce5d94c7f27f839e50349df3e48f9a3da8f290bcc2760bc47630f7a44237e40a720980a631f87623ed89821a786aa01f89dd31fc346940476301f88261d886aa1a789df27781892f1d5a25ac839e51d49df00a80420ae4763209876227799ed1d8c82602989823e7a5560a2881a1d88bc52facf126794763206828a20987be31487622fa8c7e94ea52531fcc523cc995a4604beb3c491812f1cab62b5d9e63c498c12add96664698c233a88ce5ac4a073148c7d27fcb9a27f913e452a2864538fde476830a2818f5d275d9660e996651d9d63a0e793f51b4c08e8eb43c70758265029c0a623e896625a88ae209881a955a2f60a287be0f186d25d88d0230e8c7227587662fc8b2264798c665a99ea67799b61b099d23318a868bf8ab62808eba8004a033318a868bf8eb22ad47676478f425ad98c665a99ea67799b633486c22e689da2b58765275cd020a289d6280959a54e8b9a547957e52b958e3c48dde33482ca276902d2b5d0b24434a030a28d022758b228bd8a0264482c662e995e66b8fb25aa99d65d98cd227690ae44d90123239b466bd8eaa2b54a030a28d022758b224d982c64fe8a023c498ae37789da8bf98a1280c2c627fa2864768dde3d749ff2e68bea2f18a020c2901e3f7914e47b89fd280ca02284902d4fed89264f8f125d990aa8a18c5e66953672e6985a63d99065928f122768dde33382c240bd14e4758f5d275cb222fc8f3294f98f6377a2fe64046d30f180a623e896625a88ae209a5560a2881a1ef89d61b489de3e8902e3cca53e94c99062d0a41140bd02e460d59a0e996a940bcc523c491813d0c2ca0b194a91b4d9ee0a286d23c1991a33acc7e5ac99e665982ca5d990aa8a18c5e6734c7f3118c625644c5f3318bc12a0ca5a28d8c351b4e2f60a287be3e68f8e3da807e1d182ba00e804a09d8c5e2a0843e896851e3d086d1317cf6e3da8c9a32983de931a2fa31f8ac736f8dba30d4a838948ce9275d8c220980a623e8763547875f0e996290f1c0a625a882601f82ba00e87460f187621d78f8e32b87be20688260a2a55623ea2f625a851225982ba00e86d22a098c233b8182096812a26389d63178b666244a835138ac62a08f435988f1240b46d31b4944e2b18f4204a954e4d986c250653678388ece7ff498f2638b113d0c1362a0c18233a475f209896a01f82ba00e83c61d880a623e828a20687be3c1875e1b447635d88d0231c825a04d475f3c183c6034882602988fa25a881a0a287be1d88182096812a3408a821d797dd2bfccbe2f04a832a08afe3d0a53246095766738dde42851833e899593d0ca823d08dde42899ce3e88b6690450a32d4906d3d0ca8266c8fa2656a4123cc8b5a63a4aff94f94e22bf99aa0e996892bfcdde3d78bf62d48b666704a832bf8a823148c6231695752bfcc3e3128c4255d4a835658c56678498f1928b0d1d8c82601f82ba00e83c604d89e225a874609d8bae01080a60628f423628f2a3bba32630e882601f82ba00e83c604d82762eb80a625a834a1d189e2010818a3d08d8a3ca8eee8c98c723368f8632e8a829558e4a3c188fa206828a2bf96622638762506902e4d98eca3484f43259896a3e485a293d8cae18d8b1d2bfcbae3e18d8a3ca8eee8c98c7242843c7209896a01f82ba0d2874609d8bae33680a623e8966206828a0f181d618f851e37683de2bf8f8e32e8f2a2bb8b023bb8d024608c352bfc82625a807e0ae874625980a60f1863e14783de37681d619282762eb804a33688fa206a5568bd828a32b8f6a3dba2fa3caa4c627b8dba2738b0e30d8b2230e8afe3d053db4f796160e7950d4cdd3da542839e5844f4358a951e0e793ed2bfd44e2bf8f424fe95524cd941d4fed3fa4cd9536561957a1b089a241b822a7fc53fb515940251189a21b0a0d63aa9ff14cdc39e5a593365a34aff4fe8afe3c4946e5aa94170e795994fed952657993e50895564cdc0de41b4aff2bf86c259294060e795392bfdffe3aaa0ed1d1cce63e48f9a3da85333668f290f1c82601f82ba09d80a623e896625a881a955a2f60a287be0f18d02099874614786422c58cae2a48f8e3c185322bf933650593663148c4640b536725a8f8e3c188ae1ef898e64253371ef88ae14c89662b1991a40b941a3119d321d84aff2598266598474725983c6099882625a8d0201f82ba0d28bae0128cda02988fa206a5560a28dda13983de1d18f8e3e48cba3ca85768eb8d3a1958dfa2bf8a6e460cc3a428d6621ef896a3e38f0614c90a2) (ReplayFast.packedGroup 6 0x70051bb46e84761299c2946edc9211e9f3545dd1ba45d557727e8df955bde6a0de9d05554cd8e3658f99553cdde5bb541f50784a212284ba6f8541f50784ae11f9c15507d41e6fa554738f8799550d6ca37896c554dc2fa03d552f79a8846788552b11f83e9549c5d214f5503090825e2c453d331493d153bc47e1229e4d506d41a2d98b5a4b4541b4b68b3a4bd5357848a12e3aca12544dd41a44d83ba0e9935551ac3de37f456b18285693fdcff63d854677c4875a812541f1259df9503c4f210053fb62f99621b099154cdd3364d99e7e1cc9d6d4d9c72e1ca9db54cde09e769874279852a3364840545ecc668a74c5736e8f3d281cb722d69331275c82654789d64cd841d275d3366309366029881a45e899228196068d789d5281d3664fe96264cd98c2315917a02983ba4d3940e45c915e8a88dda45b91262679616330941e58492a204aa39e5868a068a0541f4cd98c24fe93665898c56503917245795be8a8540f4d9933650798c14fec0a645e89924cd98c20eea35e4fb517b4cd98c20ee917a4fb52ab3308cc94a6cf7e32e51eb3cc985945ec81a02993664a6940e4618f062f782b64cd98c231592aa88f91ea45e93fa507d616505ccc22d68cc94aad2aa58981c642a540f4d980a650392aa589a35e4fa540f20680a64d9929a4fb80a631a93366308c564d992a24fe940e45c915e8afa2a1503d6163308b4e33253fb071817a4ab90a94a6d29a581a35e4f352a331a96124a8a35d4fcc1ea077804d4f6c08a0248bdd4f4cfa22d6a5354d9d33663088260e9951d4cdc0a64cbcc665d8532740ba2360d182b60b9979e0e452478948f913d7d02e3d7a2360d183920ad82e653b524339f8469473ca96013518338b8a9d454cc6a29e514b34d8df9448c07e0218bdd42cc07e1ea50ab8a4a355404d02e0e583920b9a2a53d7e23640b834630382e60e48bde05480860134ce70208ce536ac15207f49d70ee93cd065c8ee26040a720989d654789d606580a66304ab793e8f8d1d7cc0e30b8a75029c9d602987aa1d74a075858b2a58649d73d78ab642a90120ee881a02988260658a0627590b23e783a61ea8daa4dc50b33c48cbe0a48bc28a191da88f83a642c4f5f2ad90aa32f90123c488260658a06029881a1ef8f5e4528f9e94c8f5a47a917a33291222d69545452cf5e2758ab642a9012209819628180a620687be1ea8daa3e89136448d12254e513752383ae4c949d73d78ab642a9012209819628180a620687be275953a3e89556448e5323c48f5a47590a60a387aa52b510f3508f29275c8ae0e98f120a48cbe2f0913e42990b20b197661ea89d542cc7aa59250ab2ad80a620987aa4604747020874540bc3560b7838d408c17a8cc50132ad81960298826404882602987aa0659662209818253950131ea83a657981825984ab706580a62098ab61ea966206097dd3ecc1860134ab702987aa0658ab620995925a8839e51981825f54ab702992023c48fb20a4901220681962098ab5407e4b626b501302987a93f7c3564544fb32098196568437f23382ca0a3834242b90220df4f5f029920136ac6aa2604d233fb9199333cafa2e34c8f2a18add322c2e68aa4c7f0738391312cb7e3404a8b6758e6a60c4a239268f61287cc722e08a7927fca1e448912e0848ad926acc722e08d05269ccce2768a211d8cdde624433f07c8391065c0a620987aa3128f5e31181960cf8fb63ec836e3408cfe32d8b223e48f8e3928f061d993350cfc7aa3ec93d9065c81a20980a61d88c4a3d78c7e3cc87aa1ef8f121b081960a482c60cf8c464808fb63ec836e33f834a1b89a5a27f943a0e796850cfc76220980a63128f5e06582c60a48c7e3c48c463cc87aa1ef8cc63179c2644f8f9e429976622b88ce260869e57a419731f87aa065428f0b28c8d065cf123118b9a3cc8fb63ec836e3408cfe0cf8cb62c88f923e38e4a3628f2a3b98c8a5259242491932e55b8cd20b288ce331976642a90ae42991268a1902240491d62b28ac2317837e92b89aa2698a8a2a3828e0658daa4554c8b3408b223c48c461d9949a0b288ce5d990a64758dde92b4c7f31187aa48087be3ed8fb20db8d0233f8cb62c88f923e38e4a3c18fde31f95421d9954531fcc463cc82920b18c7e594965627f8c8a3484c7f3118cd231f4fdf58293d20e795013d7c0a63d78fb33ed836e32d81823e48f8e36291ce3ca4f5f02987aa5aa8826505946d312d9ea3128ceb3ed8d01312c82620680a61d88cea5468c4a1ea8b223ed836e33f8cb6623a51e3e38b7e3c1989e92898a933ac7aa33a4f430d2836d33ad2023ed97620db8d0233f8c3a32d834a2c88f923e386e23928d8a3c189c233a957a1d9958533ac29233a994e3d0993933ac2921b09dae33a89a25a397b20e781825114ceb5f19696060839e51547630299202209881a1d898d654d990e615829233a896a0db8cfe32d834a63c86e23e48f8e36289c263f89a27739dae15d884a7644ceb20687622099536)) (q (ReplayFast.packedGroup 6 0x86a872e7ad528730287b14a0e1467bc871e86a527734f8d3237f522b0609289489cc6646141d72668d462658d3e2df81d62c4521f264899634f8d3231c8b8229a8a6e04a8dfd3b8d41e701849612b9e1513cc9de3ed84f249683a64c344f32778fb63e784f23b8921e4c3521733692d53b8cee24c3520f880a0663a5a2053b8c99256f8d4a34c8f2a3e5a4fa0a281824a192ae4bc8c522d691fe4c144f37a084f1075c1d639e8b0d13ccee22778fb613c8f8a26495be34f8d32209881e25a8dfe487803e34f8466352804a1ba922e4c292fa4a992764ad8f12378867e5199ffd3b8c9de3ed8f8a3e0899256f8f9e3528ce63b8828a0dba2da48983ae48a92324839215489c28a4c292fa4a9920f3c493365e7870a8424ee3339899a3528ba60128ee24b58cba1bb836a487930a4be92a63c493364839dc1487c3ae48d520f1be9d853b8ccda6db8ee20eb922a48c92164898c462d091fd3b8ccda48b930a4be92a64bd8f122d29b9913cc9de3e0899a2e9897213c83260da9b8e32e44f37a080d22778666392899256f8fb63e780322668d46265804634f803e0dc930e0eb922a48c8c463b8813a13c869207d8fcb39e8b1d3b8ccbe48c89922658d3e34c8c7a04b8dfe4838a6a3788b223b891765f349df264928273c95be2779e3113cd23248792263778fc9102c4f21025e333518d4a0128d3e34c8f2a4a386ee1d19dae51392a60eb9215277c99256f8d327a089dd4a0cd4a34c9e320609e823e6928245e8f294a0d25a0e992817a0cd4634ca25578cc032352804a34c9e3245e8f2a0ae8ab578cde3248b839e4945e330e983ae4815cfb32d8f91507dcfa7da847a7b953d333093d14a6c9922668ba64a69185459d41e78c9166783849e70a5e7b264899631e8a7579bc59a2615e5f4328981796d63a16852e33dc8f914b5c99a2e992d30d48f7232e4b2b4b48b2a2d392d54b4d2e22cd92d12b7cc862b755bf31b95bd790c99a2e9834632e5e3f26489960498c7a29b5e3b2c9a4cd78cd41e7179e5611e9f1176bcd4e76b93123535e2f0da8cb9788c3ae4865e1f432888d77addea7879e9a1c1a105787c6fa1bd9eb977ade7a826871e82d5dcf23a898176bcfa24c35da74bc92de26893055b9c15a5b94fcb2cea24a3f28ee1070c1c22a58b115f3cc3e33257ab795a0161c7a0354e9cbd627353a336d8e363534b6b4fb98860ea96292cfccda33593a22da97ce2cf97ad2dacb462da97a94e8ccda33593a64e88b364e650cb05690ca23a8575764ccda335825a2e35d3300980360625d070219c17363a3ad4cac3ae4ca5b8f3098c020cd5b770ee94ad6dbccda3358b8d6d4c15a43250f70f590f56d2c2569345a6f02c8131238c8e269b5b473358fb96cac77a6bfcdc21175a5b13a9a596bdc0f26a3cfee4115a2b34d8e59238c8e268a849e6a348e312888e16adca6204e5aaf23c897569bda6e68184ae6c758eb6ab894e63a5aaf6c1895a6d25aa702c80aa195566b59d89a259a5aa34dc88ba50845f717d968169dd0368d18d1d698da626bf9a6e11d9a9d698da76698849a6a85a77120847269d5a5b37080b21195a47386854167dd90e33796822349931238c4ba67d46cf1b388e20fd5a438d688a568ecdca11759fb60f8fa260e59df02f8459643d90e67759e36789a9e681847a69b59e3678847212199f5678d9fa1279a61604d81206793b5677d80e33788ba58059c369f9b0611c9aa5666c07204e57675d9999a6779afe11d84a6670599b5d9846e69b9a7612084b2698999a67d59df11b8472126849e6a8999a68559c311b97666a79a06666c0b2370846165ad96a6669a621289ab5666c48a11c9a8d65ada6e6c7847e6a7593f5b78cda172ce6a5d2420b65a993e172820964fd93e6c3596b6919b8e1719b29214cd4a013484f21388513c5cd723ba8f15658c54e223594f027984517dc8ce64c420b16985f617b9a3a0829a9d64fc5a617385c2690820a6ab593b37284611d5c7561095937177814e150590f33788c622d9665642c09e10b58fb3368cde63e59070918ccd63ec15263e58ff387854163ec23e5f758f702885f261158f302c804d63ac9466bf58d736d8cda3898e75634c30603a584736c84295fbc15207e57df02a81f956ed4c256e947e0ee9345530d4c20e983ae4c654c3530839e4e357c7372a305082ccda337816202f82095d9d7666d49afe1289a755e7c7221ca9ebd5d9d7666c784aa69b576712684b66a356c75b184aa1299cc95b1dece12f9bf95a9dece1cba1dd5a5c4a212b9c4d0c3c30e0bc568f016a21d442ca4a8d44ff303c910a3fc568b23e8c7d5a1c69a25d565f2d68b422d99999596ca56360807a273565730b8a3e0ca47673108765594c2ae31b8bde2f88d9605e816e2728126913832958ec15a15e563701e8d8229589c9584e1268048eba848458b38c8d921628e59581cde237797391f1d6061f187ca531560754687da5bf54b71fd87ce1fe94b556fc2ae2f751bb46e9e92783848e) (ReplayFast.packedGroup 6 0x849ce0a849607702986aa9705bb3029a55d19bc0e273742c30b097623ed8c7219b80a6050839e382a5ce972944919bd76231c8fb69709bb20508e0a19b839e8cb5bb31a7839e4eb4f1b2928a4614a89a7024a45d0b0e5d20b0466f84f830673f42c38b08c623eda5c291f8d022608c4a0298b2238282c2893973e3c698910b0ce0a66b82c2377a0766ec8dde318974e67580e619b89a660c88f294f624f377a24d975c2fe0c19fb9974cfb60978d01973c39e4e565cb37a80e673f65c755489c1970cfb626165bf35e85ad3c6cf120a48f1a92165bb34a8d3637f657b3dc8352239a57a7e665b751d867660e65b32988e090f1cb7a0f1633f022a33d96bc15207d65ab3ce8f3689465a74cba585968c45a11780c639f61473158a81507cc662f8a2465075d43846837a75051af29291ae272613b851a0223aea139967cf720d4a5968d7a3b2966d28e3e5896a1638889965cf722238886432896a3e44c8705a85792b2c9ea3c74abf2af8c862b2659365988ce646658f2e58e0a58458671c2884a619658b3028c0e1ec658795f83722f1658314a8516370a25d95fc1825f857373789735553cde255351f729191f5889cd9e889657b09e888541cd0720f465734e5a56b0e794c9959caee32e655f1a78985956cb96940a1296abc68e6ab649f3038c0a92787b1849d59a532a12655f655727a811629d654f335836a0558cba0628b7e2a7654302a813194ed59a268957d101cd9a164840584ce1327a584ae72565370bf9dd95bed3e619f96f9850e01a84c8ea2850652715fa4d1940cb5294065133658797021a3ad1e4c7961e48c35942cc0232e65032d8944166acc4631699a993de4d222364db27a8a79934c15a06264cf156888992bcd9a10364ab65988d260e4be75fc8be5929c9f22c764a333689e23c75ee31fe9ee11d9ce4a1d9649f110804d926c1ee01342770d1827688d64970749b1509dc39205482757d7e4f27d7644b29da44a29c648336386d1070c9e2070644f3cca495910c4da8a2c0b204e4b4f2d389a28a28cc9906cb162c789e22e54be78d48be5904c12631e9f6a8f6578b1f397898e9c16e6f3812609946db1f3a56115cc81e6ff83523dc920223996be0aa888a221815a15f86da06296866d485723e58d2a3ca514f31b914d8e7cf122f0636b0428a798d7e2228ec8d2e3508e5a3e541cb04181c98d6c2ae881a35746b83298ccc2660cd550b1fb880654257833c497818cbcdde3789385636c8c222e98d9701dc0659962ff39a8c8e8e88ed9323ce6a32362bf009802a07d531b19e86824c662b719e96c9658c3523dc99618aac6ee1ee62a70a982b601362a30d488fe89e62773778c5a33189a23c4a49d7e6e4fe0db5bbf8409f9a212a0956e9cf326395b236c89ba63a89bbd7f1c35289d5f937e49fc6831884a8575f938a89fb22109f918a8c85e211a0b1896c9962e98c3505fd56a0e7943505cc17205f804d895c86635e9a2988fd9e60ec96a9881d5be31ba2464534267303a44d072c1ca1a5843a09980ce27c8b85880c2ce0a161ff2ff8c1a0cb61b3302a32d85ec2d60335f5f31e81267d7a481849c9a237aa1fd4a1c2da4a1833583ce02e8108bb67665cf73019cf5809e026251895a8116027809894e84360ef83b894624e895a80a60ef83ba00a253a0f583bc93e24ca005835c12649d9e79701c8ba70160b729e8a6e82bcd828eb60a731b9ef981fc0aa7fcc06e04e52fb0ab92fa42252a74a990897f8cc7a0ca832e04b88297f2dfce837884a86457f731197f53d9cf66517c3aa0f096213d9d3e60ec934d3d5cc7a56f82ae292832903fcb622d68b2e51740fb323a3a23b7400303e800203f4bef3d58bee3d95fbb2d48dde41b57833318c465e05ceb3c48c4619e8de273aa4855e0cdde26897823d9578b3cc978a0a35fa70b681227e3c8220cd5f8b0789c757dac2d604483297c8c3aa51b4563158854e0625efb56f914e3c9a4397bdd5be4538d968da5ef331d825a33e514f0ab8be1444c9067104a272d48a25443cd2a4434a1b3348a862768a1a444912e45383762b64a2733189a231896c237791da479a2868b28bbe0be8a257aad20201f9ea97b9cc722dd8cf97b8cc620a4a55d7aacf7289e888a15881897a6c2926e35e830ba890a88d531f4c783aa5205e332df8cfa3018c0e2c48cb20e242e7331a54509dc2e609d804d52fcde237794bd701c8b25925b9b6e683aa0ec93396e6d4a60f09315584e2b658450a331090a147fcc5247f506f310906d6e3cc428bf568b5a2981d5a5c4aa5a55b4b0b783895e7c49e5a3552b35895291ccc7325e7565730196554d9c6fa4d94b9f318a2a109ccb9e09c57cf32f97cd4e9cd964e959f71369b495a2c5a667d540f36d88650c3c0ae0c343ef01d940d0f4c3d20fb54670b494d5507cc662f7533731d97612f6cc6a2f651cf2c68b1627c91cd3c7cba23c74b0732e81662c152f70d7838931fc34631f52b70d196894a0d2824ad87261ce9e954ade102))) (q (q (ReplayFast.packedGroup 6 0x26591c9447cd8e16850d31fe87e261050cb2d886768bf4bf33318dde9519b8e8a18bf247696c1426c9de50d50330e8817d2a5e2fa2a54fcb47596c13eccdde61b417f277817d3d4c50a20e4f1b05d82e137dcb7e3f1433b4478339301cf321f58f59300cd7a37e4beb23099192b5c43a1474aab3778b523b74aa305699912a5cf923e38f2289449df06097a522ad96622e9991213c2e22b242c384287367a7415b0b09336056457339f8465105cd3e3528f3e89643cf2668a964224207145895e14a41cb34f8996351899a3f2415b0b0815a0ab81ca0a28851056c1ca05682c2480836e32d8f9215d834a1b883ce209834e27797563788206382a25631e9f6a3ec420777ca1a283998667f541cb05682c220782da6ff897e26188f20f381ca10582068a381122aa44179719606382a13e10598b28939889105c7f65d541cb20783ce26185726ff86aa93c8b96971a50287da19284b81ca1c986f6886a39a83743cf26183260dba1fe01b82563278cb62fe859a3e4415b0b0815a20783ce48082a296743cf0b0815a2078aa224982c205688262079756378a59225a89720bd836e0d286e20f38e0a31e9f6a13ca29206197e10f3e04a779a0c2856867e1c288aa0f39032434415b0b0a5e6213828a0568851081c2aa48aa3a5072d8b22689889056c15a25b86660b0884e0a8a5e60b68572917841607282068a380d2630975637887f613090664798bea2fb4aab1ac81762aa420715c82a20b6a45e08187ae3028dce0cd80b266696861184207382960615c82a20b6a45e0aaa39a1bb8d2e3528f6a1038f96432844e92a98c25a9a119072c6aa1a484da93c84c6137a4aa91f8b96940a1be873a1167319eca8558a121c79889056c1ca05682c221382060448aaa05d97e12aac28a30092fa4a98c463318bc2104e286476a4865d542070b081ca034815a21382aa0a2a5e65818e0a2aaa57e2e5a502081a182848a4ae10441cb07282c22138aa30a2a5e6214e58663044131c79edd072c15a0b082da8a38e0a58181ca95f82072e5a502819a182882a1221c996f9072c84e0b082da056a28e38296060aaa4ae3e2a57e2e5a502963a0667b7a1821c796f9056caa20b0884e0aa82a20da81ca034812e04382063dc815a223a35e8888176214415b0aa82a20a2815a01392fa7ee92d9081c2c2979884e0a281ca034812e2aa81222e5810e2a889760aa82a20dca2f624884f22fa908a05d815205682061044aab62c9fba6224413940a55a836a18e1bd977d081cb963e2a2f20819a5a190961247380fe4838dde63b87ce6224207146820619541cb2a882c225d884e9798aaa0728f7223a8f96339852a1458dc235e846a37e82d68a341cb0b0884e0aaa5e60728c7a8a38c1a3098c2e0b5930e82da3a63c6a44a37d8df2422a2fa05541cb0b089762a88372248884e9798aaa94b82aa0a881ca13c8ad62e582aa0a8828a30181760548f528cf8412361852619091ce4d94f5366a852a3768f52476a28631797d5301cb96013826610e8336145a2ce1498c063398db685e81ee4d941cb48a816e01382660724aab0da89760a88f7e8ec8aaa23a888e8fe852a145a58237ca28e0b584692aacf7e0aa82a22aaa28e3068c260b5930e5724aab25d8372248a5828bc8d9a05d8f2a13c8d3a013843a8b34aa30b0884e9798aa2426810e2aa50cb0a886ee42281768c2509b25da4f25af82a243292861108aab2aa8176300d2fa3c492a52aad9e63c4977d2a8c2c22138aaa979a4f20aa82a20a2909a25d88f293c96be0b6833630190ca2a892862e584463008f9632b8f6e39e8b0e4d9c0fe884a20e3a5a069300cc022ff8f8213c815692750cb1bb878e34ea2cd2aae5e60a896be8c7a4f20a28aaa426c0d26799fba66c4aab93c82aa0a8a5824a1a2f2366844205d88523ca4aa348a816e9279fa5213c2c293e83260db806e0d2834e2138f063e58ce613ca5ea2a896063829dd6630484f0b0836e0d3834a32c8c9e0c9806e87fa4fa480a5e6213896e0958bfa1a7859a1a3a5ee3e5a5d213ca5122a88b965818e0a875a1c22aba1cd213c2c20db834e0d28cb20c9806e93e92029798cd225da5ea97ba52e1b8a5f23e5a3d674190ca13ca5ca2138aa331e9f6a013484f66a8b965818e0a81fa55a3d49bae77b9eea867a20a75aa1fa7f4a0e281c9366475806235d8aa22aa884e42665f30b089764808372248a4fa0dba5ea0d28cb2327832601ba1fe92b8f8a9728bfa13c85a218c86368a480b60448b1e2e5960638280fe48365cb972832597bc32601ba1b20b6832e3018c7a9728b965818e0a81f813a2c480b203f87b28c7a20997ac32601b810e0d3834a13c804d979d5be978cc6e0ab90c27be89923f09f6a8a465df3119c25976c15295765d364688d660e65cf31e8139972d22a05b9a1d969c5920fb658794b99e61b69919957c0aa07d645f1ed87a63cd86ed849c2ae56f88260c9812e01ea2050b0e5a696182c23ed976231ca5c68498fb66ec94e9) (ReplayFast.packedGroup 6 0x26891f163ac0825a158cf23498c962ccd323528f2961bcf12913586732fa39d613c43a85e41e3078a499612cc2a033519743f91955fdc8f2206a4bd5f5dce67b7847a7d857c3113a179067cf1206755cb30682d6572573327b8c355bac9fa82956bf2b18dfd594c2ae0c949df03589dd53ccc0a9154a27378a2c51fee5d628946cb056997d0afc2be52e87f654142bf1fe880a5ba416f0168d6a0fc40d71b296520ec815a03587d61fb96bd035c3b205686ca5948372035818205b97c1035c3b259486ca5cc97d6377815a27e99ce31d9fa633e9ef62df80d664094f267140d73168cd203599460af99415f5c3b205698a15afd89a6128c767e9416f31d9fa605b56530ec83a25df53a702393a5571c4420334e6709ea35d230c8c23994d0b22e97111b2c6ca0ec815a5d148ab3c48565200c15a5d046cb200973227e8e0a37a86ca0dc95c648081820aa867a10088aa3ee8cd631d816e4b58cfa0b6a3da09783366c691661138d0922adbb66eea421200d73227e8e0a2008dea1b2837222a8916636882a8464a1b2688a1922ac3b205682da200973227e88aa31d97d665498a28d688965af99c522ac3b205688020dc88aa652930e630965222596be88f57d722e815a654578b0228401099c9da2ce82655e0d15e09c46cb0e886ca338815a06094d95dfc15a562574f1fb880220194b15ccd7328b08ce205699a55cdc47a7a2573306083b205697c1571d2020c695c609598ea4b554f33cc94f20a356fb3118f125e256bf3c49301584c15a6264f033c88f0154ac15a56053e3121994d1b2c3b205686c94c0c67a37885654bfd5528eb51e3022a4ad476c0d20a28325455cd8237f50ef39a8265288cc621f88f3228850eb234981d3f5d1ca8da4bf32d48bf13f2c0aa0134f57316a46d3c3d52a8d0a3e93c2cd320134e6723197fd035c0d66334e6335d83f52dac1562a74adb02f81f52a8cb2691e484f0d490c11b2c3a256045673f58bed104cde237797310ddcc7633e43433f0884e8a942bf2e68f320b296bd09ccf122fb42673b7a3a22b841ab1428e09069c28a0ca419f2d48aa105fc7d61fb880653f415b05f841231d8cfa05695be0ab8be22648d9646b832a0db9efa0d38fc2099415b05680d60679989035c19e05f841231d8cfa056837203581a606a9efa94f827205b991265798ba0a390a63f299ad05bcc7633e8cd60d492020608f724b582aa0a8a35e571816e091a3da22388860998336247882a10e85660338c129534273067817e1048c7606a9efa7c841ab05f841231d81aa56f82ae3f0899258441ab06784128b09f21069c7be1f587ee61395be0ab81a656fa2060ab807a0c941a72928325035c19e05f841231d82da2daa35a0af817e1048c760b68b6a8d6819e0359fa67c840d705f841231d82da2daa35a0678cfa2c88e0a3179f222df8f5662e99ae5d3867a316974e67592fe4c0995e2a189da0d088ba225896243a90ee44b915e8b78ada4778bee89281aa0dd81a63988e663c38f0a03480d6455832a1b2828a09c4f5731d8cfa335835248081823dc92d60aaa2b6097a01680d9b1a24c8cba953a04a34a8d36391876a8ab42bf1fb82be7e983aa4f84c5f37797352dac17e0b6841231d8cfa8b08f560679f210afc8021fb96f5067c2be0568b6a0679ba6621a27665c419f05682be2da8c5e0674f5b0d49ea9317d8861f398e5067c4127b9a2c205682be2da9ba662198e650d9982958819e0a2837e48099312dac2be05698863c4815a0af92ce311817e1048c7633e8b222a8997293c972e92191da8a18c5e5e9828a06196110afc17e10482be20087d61fb8b6a1ef8c7661698920b6832e0cd828a0349fb92dac17e5c0a4f261642bf05f841231d8cfa2da8b7e2e096fa3118b9a334977e5e08dde478985a62b82be3cc96bd2dacf5a3c4815a0dc8b693d6d6fa3318c460ea940694a93ee7098f5a0a291d648090a60a394215bec17e10482da5be97d63c491e331d8cfa2e08c462c891e262457d705f841231d8cfa5be8b822c88aa25dfc1825ed56fb0ea96fa3c493ed5bec3aa05f841231d8cfa2c88aa251283aa05f841231d8cfa2c8a4f27b98c464fb94624e5867a73aa48639a91ee4eb93ca43ca2a250888ba22589615afc9da28851e32fc828a7bc83292a8ccc626891e1104c4120ea8aa15a9cf3a8ed5687161a4d1584df6a91a51e33778c5a47856070b688220cc54f342994f1104c4126304bc32788b7a82d485323f9fc5104caa251d9606056817e4be99e63118cc63c48fba584828a2148bc293c8411584c12631e83724809f5e0ca88aa659991a24582ce1b086e2834560705f92fa1fb99e65e099b14bed5be264965105fc15a05f92f94d9c19a4d954f347597f505fc3aa05f536706794f14bec15a40c934240c818253a443710d851d4b6c9a25664d0731c8b76341511f8d4911e27251e32ee91468a1a2ca47691e14a9ce462a74b332cca2811dcc77230d52873198be1483cc722788b7629b51cb)) (q (ReplayFast.packedGroup 6 0x6399c62dd87ee60b8c463c499be39a9cea5d1a05220899021ea8f32301828a475a5de44b8add4abc1c640851eb0ed9459435e2062714adb1848ad9432cd7626ca4b60f44ff73e989dd2efc06e04d4aa32a882e52d1c3b62b8c1da545499f3e981591d8cc8a30d41db07681be63041db07698860f09859076cae243287621ea82ae0a882aa0a281da0b49b168f896ba23e92ae62e989261690d630f8cbe31e8b46332916e8a18bbe26798c647a815236a91ca02aa18e29d87be3768ff5616c7aa4ab90d64fb51338638da9432c1da62b476307698ae1d88ae306f841d1d8cb361ea82ae1d897ce62e47631ea82a20aa82d26c5a3e22b892ae43587612b8c18e45a912e2768b362b88e6a5fe88fa4a7a4711d8c3c24fb41db4ab82d26ea9b1506fc3764ab81be62b8b768bf41bf4cd988631d83764ab81be4fb86828d598ba6318c462c89cf23e782d26c5818e8f881da7f898a25fe8e6a4328c8e03e8e4a44c8de2457970293c985a2448c063c1a269076d3366218c760dd92ae06f93ee1a098c62c89cf23e782d26c58346624876227690ee5fe81da079908a0db63570d190c17f8c2d26c59e8207681e64229fe18cfdb16337803e01184167a081fd8bfc37631d81be0b49b162e29bab81281de7d8513f3a58eba6ea435702a806e0d54aa344f912e2a862cf3e791798b2c35e32e46af1ab81821ae62c738e8a9d892c34623ba2498adcf9e73c48d35c488d257056bf36196bd5c1d6de4e597565c483ae23295c25ae9705819cdb238785da8195e0b8cda3468b98d1245f57d78ad9e0a12597d58adc3e212b97d58abe1b67ef85da7d5628f619a2223bf8cb9814c12e8a3604f91c863240b604b0b5a43140ac2d240a85060ca599b05692bd1edc2da1ed83360cb962f02c999943bc1a243b560b19f942557dc3aa58255f34d6815a509416705981fd230c8c257d962e22d95f157dc8b222f95f5668e04a8148e8a813580b3799445600c2d64674413104975a37999a1230c8ba2304b6b2da8cb95ffd80a57e88ce600475b21785d21d697fd572c2ce57262838a68aea2a762770e0a5650cec35221c8339896d3365e95e63798a23b88ea1823a2a185798e18a8668eb6869430b1f680da0c25d6b8439ec211d9f55669c28a1ea519731b82ae48095be43083260cba56e01e9d69446c4a61239e010b0d9a644682c1427c73a79850571c39df12d5cb561c0872e7994b577a1871682046cf013836293345472d589a2415401b0158d5a2848bb626c919637b400b0029076151800600686cd002e30e4278009893c31a893590b016990a8d0a21d893c072141824a950624b0dba23f01f8275886e57a480621323b897d883c8fa25d620b1a38985873c35e87361fb2c88d01873c90689e4903240a3e1870e18e42261bf0baa235863c2d6044a28d855c622847cafa22061178f9917d82ec64a2205fd318a8dc28c1593738699357b2caae28389ad2a0ca823825ebf30387863464bb32ec8f2979fcd821e55db77b28fa63e8999161ac70a2109869346cd1a11980c630d5dab2959fd14f0c2262b493c175bc9661ae4a1b2e68a191c6c71a82e9daa1ce870676d471b75b9e7e7af871a7995e7f1c2873e79f5d6f75b9d761c39d8576ae0ba76a871677760bb1d087361c4a0b9839c03600a8131409c5121e08c5736e902631560e30c6836d836c3222998141829ca5a382609f35c874201883f17a7c05e7a780f181fc14e34781b6400907d81acd620fc50834189082819c42a00385417f4cd82381433f23e833d7dacc725d85f6342287a92f0c12631e8bc17d7c0aa36a5f2307ca3c57bec76a1b85b9b50993620ec94514c7d31e0ed83a24d24f673d9960e4f583ae61f556354593220f095054cadb9a524932a5585ef77308a1285f5ef32798a757bac04600c81897b7cd9690e4a932a48b1d4edc67e19e93b57b2d9963eb99ed6ebc8ea6eb5eab3308ff57a7da8e0f45e431688f9689a8f6e15e4ff73148ff578ce3861038d8629d4f0b3c2840d787c0768f742b331b82b28d553278f883461ea902e4c94d5f35790f626b90fe414435708f815204c804e95783568804757120875577cddf279fa0ba1c7a09d77cddf27af86fa8425df31bd87067a75def0d49e1d775ccde7905dc359983ae5085dbb43587a975cc81e6ff5d6b32d834a5725ce70d197760e25cc72c38b1627c81f5709c0a216f842904fc0b2133813d701de4a7a4848a77f43930d183916edc92605f98e16ebc68e25d5b4b94e95894c9d3267e659af0749e3166ac77a66a453b053853966ac63e1328459669ddba770873a75c595f93c96c9323cb2e32358db6369c052bfcc3e2bf42e731082e5656c23e81f590f31e9f695a2d90e5a24c870d59b492cece463214a032ce8a0142ac17a42a59533119959415cc42415594b13786b9651ce722c7594301280320ae58672eb8baa1ba571f5b481ae5c755233149865434d0d254187ce54859138478a1284f58ef3718f3d070cb7a07051f3) (ReplayFast.packedGroup 6 0x7c4527f77f9dfa12d9e0d43ec47211f90f9497dca27258e8e726522b3378cba306838d281ca064ce8b62560487b35a968d18ecc7a04783290bfc63a21e42770bf880d022c346022902e337838e89f8c0e0ae929a09d521f34ba375481c15a4ba4fab78892c53d8c3be4984e67209a4612cac4b612a9be913cc3b24b244174368415049c12613c812600f8b2a49c8fb65d88d02303927d2cad2722ca922a4c392360ee92592cac12648a8e65049d2ce50693120498b2a3d8820e0ed93aa49b92524c08c7a5504f6350681264c3921e48d4b2b0ea899e4ba921e488412750692ce53981262ca8c7a550939d2cac3be481412753993124b38faa50689de5368c523ea899256f81262ca9e7a376925e1fb92aa45c915e2fb8f623c48f324ac52ab4aa97ce4b9525f076925d539d2ce50683be57394e649655cf4c0939d481c3c248155433378415539cc7a7e9a0d5538c2d26f354df8a78f7e775541b506899256f92ce4ea930e536c3be496541b4b393123e993aa5068b862648fba769a1f54ead2ce4ea8ff5520c3b649553ab52093aa48d83b6496548306080d54eacc764ea4ff74c492724b38ff60ea92354eac2d28cf539f0ec83c248244170b484154e6c64607f4b4f30f8b4d4d2e2364e69b15399c2d2399509f77c934a4278b554d2ddf21c98b55399c04600f8e654c7c3aa48b53030ba804600f9e8207f9b154b5c352245527f88d9b1623e824636a51df1409e1d399e3e26c588fa07f4b2b2c89e3e2ca4cd33298c9a30d4c7f6608e6a6074c5b3e897552e6c6128c14a1b3568a1201948f33168b9a23c88fa8d58a1a60e4c5b2e688f223d88fa60193ca60e98322dc8c3e60f8fa25f39172457986e5fe4b9b7da8b9a23e98212e6c8fa60f88fa23c93ca2e6982e4cd94fa03799a67ee4b9b4cb88fa60c4adf7148a230879bc9286d3ca0ee94f9240d0aa02948f306081bd1fec3d636c918d0cedbf61219e010b2c51693b852906fc0d65f8928a06f97a676e9c2d06fd28a5e181be5e893da5ae87aa76e93265e5a2f653a86c25f2a2d21f28b5a823896a8374267266902106fc1c60d18cde3dc92d6480a38e01f902209d8bae09e833a22340d709982ca03587fa06f99ae2408fb65e997e61f58a1a23c9769286e38e07393da5b091d6429a45a31f88ae53a97a23999785240cd024a2a2d123cd3da2b789025f440d7035826623c8cd606f8a1a31d82d210589fa8bf4a1b3ed94ea87e97a523cc0d609988f25e997623039ce523cc9268a78c0e88d9b162ff8d0233f8cd62e2a42207c89111fecf325f942cb0359795099c0d633893da09995ce5e4815a5e3426709995ea5f981be33893da2778fb64cd8c4a45e8d022c88f323168dde0b294de5388a1a53642cb37782ca33493da1fe97ba5ef89da28847fb4f68159099c2664cd97a61fe83aa57a47fb33887f9099c0d6338931e5e982661fed3024d242673ed8b9a45e81be0e795e657895ce3cc95e64f687fa57640d75f98ce24f680d65e996ba57a815a5f240d74a297e623c976a03595ea0ba9b1606f818e27e82668bf93ae0ed94e9099c1be4f699ae5f486723778e6a09940d74f6892603548f37a097e623c97a64f695ea035c0d60ea93ad23cd3da3ed933623c94ea06f9f6a5fd898255096ca382869a039814273f50fb11da0152e6d4e65204a232e68a21399c2c61b090f92aacf123cc87ce65449032768b2619c8e6a2aaa3a247741bf49f9cc606f93365e9939e08383aa57a89020d48f724808e660aaa4f54e7e2c24eb53034f6939e05693a906fdcc64cd927e731a2c25e993ae0ea97a25f997a64f6928a57aa3e28d588ae5f681be7f88f121fb88962449302657539b073891149fdcc68969cc649f939a8bf95d54e6c9265ec93da03583aa4e65cc75ed94ea73197a68b0a1fb0ed93ad7a6c622187839173ae34243d5cc77da97b5539cce24f694da05694e54f6dcc64f68f9e33f97b54f6dcc63e7917a4f697e673c8d0253a97da5f48b7e4eb97ca0379fba0a497854f6de9a73a93d97a6dcc63e7a1f973adcc63e7917a27697e65f697ca3779e9a5e153db73a94e9254d3da2544547037854590cca622e563e70b583358f6c8f228b63c77cd84a27c263b74469c1d8e9df0e74785d67de5f1f1069f1d8e7cbae2e88caa7e65a3b1de9a398dac0720ae635f0c68d1629d594365087a93d7c8fa3d7635b48087aa2485f1f2329f1d739c346739a2b701f836d814c9a27374547331854573ae2b6731d7e63e897e170bc3be53a5bab53a83a657a59bf45e80a564edcc60805903360a43962ec61664e58af30d878a15c589320f86f15ddcc6e461487701b82565dd40670198875616c0ae0c581315fcc08627297f28eb440b01d84095d1c07a92c4d2337b8d2203d41573968f6e0554c0730199d12b7cade5a691eb2498ff5301cade5a689260ea8ff65164adf2b7958a47a81825f24adf4bc8ade67383c276e94592b7cc7633e8b2270b8f9e0b489264bc9b168d5a2fe6289fe2))))) (q (q (q (ReplayFast.packedGroup 6 0x5b9ac2126984e62446f305b9ac26b786f21d3ceba6b846f305b9ac2126984e6b39ade35883ea40e908e25082766a586f267f8fca68d821e1a18ea21698d0e6b946f36b7816e6b087be0f88ba2034852a66b82cb2849d066b5416f61382766a58baa2e986f26b98dca4ac99fe01684a605b89260b28e263538d5235e8d8a0fc9ade6ba90423d290be0c188150b2c16e24982766a586f26b992b267f84a601682ca61383e641090be1eb84de1d39afd1ebc2766a586f26b992b267f805a129816e6b3984e0f990428e290ce42f89262ea8bae6b787ae6b5889e6ba8f4a3c5977a6b1489f2e8a5111ebc2766a586f26b992b267f805a61384a60f990464419ae228495d66b6939a68d809a0849e9d05bdace25182766a586f26b992b267f8dca2ea8ba63048bfe05b8e263538d7a3628d8e6b79aea6b58a763d28a1265b416f1eb82766a586f26b992b267f84a601682ca6b3984e3288c126b883e6410904642f90ce3fb95026529ade3ad9ada4e69a36026816e377881308480f105bc89e20f8baa2eb88125de874a244816d1ebc6f26b982ca220474f1d287ad1bcc2ca09d9a961bc874e24a86fe6b78f4e3a79ad93d3c2521ae492b1d386f224a8e5e0b29ace09d9a963288c1268d8b1e4369ade3708a2e67f84a63d350db3048ca23978b1e68d874e1bc892a0b29ace12a8f4f251971d1d3c6f20b2984e09d9a9611b84da13799fe6b7805a81a90463a78e8a3fb9ada6b8874e68d809a0c1995d1d3c25263246f31d3892a0dc82ca61382766a58caa329896e6b4888a0de9a361bf9ade12a8f4e1aa86f13d3c37223496cd1d3c74e39782766a58ca230484de1bf8b1e3d3474f1d39aed24ace5e09d9a963288c1224a8b1e1bf9ade57782766a58c123288e5e24a8b1e1bf9ade3a29ae209d9a960b28c123288b1e2c386fe6b784aa43684da094974a632c59a1ad574b67f87be32a8ca63288c1a2ff896e0cd922a0c194ad436c25232a99de1ae90da570492b0b2892a632892a0b282766a58a2e3709ade12a97493d3c2ca09d9a966bb9b2a28b8dc26b784aa3d397596cac2ca632d9fe129974b5d28e6a5b7492b09d9a961379ade24a95df3a69aed24ac2766a584da67f82ca6b387be32a8ca63288c1a2ff8336251830631f896e48a94ad1ebc306203474f3a69add1bcc1522b642cb09d9a9632a8ca630686121839a366b4839a22282ca0de96650b2c2766a5860e1849ad268d837a09d9a962ea8caa329860e2228bae6b39ad22109ac61bc844e0b2868e30686120e68c1232886162c795de0b2869a1a48c1a09d9a961848caa183839a68d86166b98ad26b695c212a84a66b799fe2989ff10b2dace09d9a961839ad224a8caa30686120e69a360de968105bdad224a87be3058c1a6b187ae210874e632400367f805a6b0849a61387be0f8852a0009ae205b90460b28fee02580e9000c2766a58dc2016984e2e89d0635e9ad635d83f24118fee55d80010b2c49a1ef83e20f9904240e90be423880e1a1874a16982c968ec9fa284a47e6b559af016984e12683e64118fee09d9a963a8997e6b9864668d597f026821603c595f08480e909dc276613c71e6b3427709d87526b18baa1d2984d09dc2766b358bb3f29a3509dd8ba41090be11d8ba22eb894609d880e69482f693f42772518275654dd063ad9ae162ec476624c3ea61bcba235d8d6a6b59d066b8584f2eb86e93f2c06e2e98bae0548fc960ccbfe942582f0e880e9601cc0665f47ff1ff96fd5ffcd2634a8e795fecba232e57bf00f804607d509f1df87823344b032c08b622d694412c0d43a2dc999d1ccccda3048b0232e42c30b097be1cc9d761cb9ddd415d0562d59df1010c03a01081f5415d05642757c735f8f295efc2c21cc871e1c99d855eec05a0f997b36a380f514fce1e176853d5e8c0f62db80e921cc4228de8cf121bc87221b52b313692b15e4c68219c93c55e3c0de737529323ca3e1484d2124a48676486521319c8682484577b204889e1d298914e6c1520918afa02f93995dacc327af574f179a07d579c8c25ff53c317393c1357c05e35751f32d491f1280c9da280501f01a901d578c64a84755db043984d432c06a43255d73599ec93c5c7163c555cf35aa2ed2d3ccc22d355831909a39550c23e97654e7144a0d9019cd6e019413f01d813d506c4e66ca4f033dd8f01072c1ca04941d707581254a9c5925de52a316792a105ac16a4a951f331191f12fccc462fc40fb2cb80f9280cc4228053ab331a4e14cecc4661b4f033cd8f010afd74e0af530337084ea8f69a594b9c15a58a52c70c080f5407cd7640783d14acc0b262e52ab24488f224851530219d06454a4b1191c6465f1529b16c814e69151a346891a68d1a30e69180060fd527f7a4849677f4e873af8e92853448f123927e3a184b612c9c2949fc48e7069f0a12e9f35123c48e49f84861229c9149fc48e7138496805448f12084921239c5d43ed27e43e9c061208492795527f49fa3c612684aa) (ReplayFast.packedGroup 6 0x9aca0a69a360289c2610a9ac20f8c5a617a9d6e6b4429b08c807a0b29ade2e880aa04e8a4a6549ad909bcba62eb823201e80b2013817605b401301882ca6b78d621d083f64119106410901640da33608c80026b28baa2eb8bb601989fa108846e1389a960a6801209ba3ea90d9ac50b2c2320009aca2e885125969ad601a8d760b283e269485c66ba8bb61d083f641191063f3806627e842305082f60a743e308c8ba2000892a6b242cb060816d09dc9fa050423308c9ada67f842268d821a026805a1a889fa09d9af635742770b282320f89ac20009aca14282751a8c3e26b080026b281aa0b244230f89ac209099fe0b283e26b086fe6a5847a108805a35790368cd895e0009aca14286b9108c2326b683e26b080026b282ca14299fe05b86a608b939508cc3e26b080026b282ca142823267f805a32a8ca610882521bfa2626a59ad211e8d5e40da33625786ba2229705108c3e26b099fe05b80026b28caa3069a3610889661a990bd108d9fe0b283e26b080026b2850a1a886ba1088f151a8c3e20979ac1108d9fe0f89ac20009aca0b2850a08c86ba1eb8fba6bb42cb6b783e26b0816e1089ada0b29ae63a286f1108c3e26b0922a05b42cb6b782ca67f84220849a35108dade0b2820e08c8ccd0b2d9fe01684ae35790463fb83e26b080026b282ca6b9842203c809a0279a366a584d63728b99108cf4e67f42cb0009aca67f805a0f89ac212b8d5e4118fee40da33610882ca3a29ae1108c4226b680f2026809e3a69a366a59aee094895e13589721ae442328580f2026809e68d9a9613586463a79ae50f8c3e26b684223ab9ae5108c3e26b684223b49add108cdb622799fe0f89ada016849e35790464418ba23048bfe6b895d66b58d82021a0b627343e367f805a1278d5e40e908e4118fee40da3360f889fa3d39ade1a89a36026821603a84224509a95108c2f60009aca16f84221a1874a249882d1a8c3e21a889fa08c8afa0918b911a8d9fe0f88f4e6b789fa4369ae50f8d9fe127805a35790463fb997e68d90368cd82320009aca09183e26b78cce6b986b63a59a965d79ae10f8c49e0168d5e4118fee65f9a3640da3363a89ae64e69a9602790f619d80f108cd9fe01683e21a89ac21278d5e4118fee08c91566b78f4e65f874e68d851e4e68ea26b9474f67f86a26b08232016849e35790463fb997e68d874e091822a4e1474f1a89ac267f91566b78ba23048bfe29d9d061d351576b0823245591be6b993022dd8b82016849e35790368cd91be6b986b66a580026b284e637090463fb997e68d80be119877a32a8c1a054838e07e53034369ac146fc49e0168d5e4118fee65f9a360009aca46f9a96027822a03c51bf1398645455c9fa6b090da6b98db6227816e0f885a1450c0026b284e638250db016849e35790368cd80026b286b66a584e637091423a59ae11adc5c24f842332e89ada3b49ade08c89fa28391be6b542330009aca08c805a1278d5e4118fee65f80f268d809e6a584e637086462199ae63a49ae11a8d9fe05b80026b290da1ad846e142868a1a884d66b79a9602791566b6922b3ad86f1455c05a35790463fb816e1669ae23d38caa3298ca203c8e8a0849ae668d8afa82e922a08042cb2e882c9436cbfe25ca29d1add9fe32a8c1a1ad86ba3c584ae11e9ade6a586fe1839a3642fc38a6b482120de93713c5c05a32a8c1a3579036411a3363fb895e68d838a02682124d1982e4e04d5f61ba21d257c5a618886126b9994e6a547af05b847a6a586166b98e8e1bcc59a6b8427767f8c122ff84ae11e9ade6a58e0a370895d05bcc122ff816e1bc87ae09d846e35799fe12b847a6b79a963828dc21af8b82257d15629b42770009aca09d805a01899fe2579a5109dc7ae1bc816e0009aca1ad86be14199fe14282766b746b72ff825e33e42771bc827635c816e0009aca1af86b61358f161699a9673a83f13d3cba268e4f171ce9acd357c6f205b80026b2850609586bd1ebc7ae1bc8fb9257cba224acbae205c31a8da480f2848d5d1ebc2763c18ca63e346f309d8f0605b80026b28ca625c8f8d09ddaea09d8d8a2ea8ba23ca45c72ea8ba25f142776ba816e0009aca4f69aee25c9ae235a8baa2e88f2a35f8d960359ade09d9ad601a9ade05b80026b293da6bb89725e98c122ff96ca8878506135904667f8a766a58fee284809e5eb83be03d42770009aca32a846e12b883a83899fd05bdac205b9ade1289ace2e880026b296ca029894e5e9416f4f69aee0009aca2e8816e6a584725b280a60358fb905bdace0009aca32a8ca613996ca12799fe696877a1db9ad22229ac61c188425dc40030f882766a5984e6b3816e6b0894212686f237087ae410903a42f908e2058686169880e68d85ce1719ae66b4889e16897a65b2930267f8306000489f2ea8ba635ea4c1203cdc26b39ac2250895e8c1874a13a880e0c199fd205dac22059a3608a8fca67f4817083821608999fe6b6806e02c84ea6ad47af)) (q (ReplayFast.packedGroup 4 0x69aca13b816e8d29add05bda520009a660069aca13ba3126b58bb60048c1a2ff832a3048bfe0048dda29d99fe6b58a122e882fa55c401b00499fe69480560009a662e88c1a2ff87be0c0833205b846e13184f66a59ade0278dae3568f4a0069ad647189fa348416f00499fe0c080026998ba28c49ad62ed9599004c00269983ee000859269940032e88bae0009aca08c80122059a51004c2ca6b7823205b80026b28caa2e98bae30680620a69a360e280126b084a20878d5e40da3361089a9613880b205c93460de8ea26b495826b9401308c825632a8c1a0a6838a68d80126ba823205b80026b28ca62eb83e26a58462183868e6b4837a1a8a3b222498da5a046a36b480620b29ade35880026b2874a1db9ac61c483f640d909645888426b3446302c85062ea8ba21188d263ca43e30009aca08c85060a69a3601882ca6b7847e36b80a235790368cd83e210a442336b9c250a6cfca08c426f01e9c15004c01201882ca6b78d621d083f609b823205b8ba62eb84226a580b205c426f004825608c401301882ca6b78d621d083f640da33608c80026b280126b5826e6a584221418299108c2ca6b78dae11f823240da3366b09c2662e429b0b29ade36b847e) (ReplayFast.packedGroup 2 0x13d9a966b29ade0278dae05b9ad628492c63f8a33610b874a1d4a3926b1416f000901a699401b00480026999aea006816e11b84c613b84f66a59aca6b78d5a3d2a2266b78dae67f809e3048bfe6b58a760178a1237b9192466a3363fb842e03d87ca623416f000978a699401b0009a66))) (ReplayFast.packedGroup 1 0x130009a661648002699801a1b1801267f8002699801a8bc9a52015846e13184ee)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,28364526629),(2,979480920168980043301),(4,28366427178),(5,14315832778760),(8,7298155903778819076),(16,11978433962127),(20,7327705995700744),(25,22280832846357),(34,17686450224789),(41,28504847017),(53,115372),(62,2309720447592456206),(63,15420849431117),(73,105667),(79,13766353039497),(80,13766483845257),(81,32140284588),(85,8354394077223051),(86,8812358572575),(89,7261954095783558),(90,54105771),(95,12527377613369),(101,17618139177119),(103,4511926112784949),(105,14863981678613),(106,31325254321),(110,14311925770760),(111,45170321),(112,27835835019),(113,41755271),(114,51207310),(117,59082385),(118,41759284),(120,7296520127323780),(128,14179607584911),(129,1700385279739406917256),(130,4295286040600321071),(153,27284546182),(155,31865277065),(156,6777925768230236213),(157,11565311005257),(159,25684435627),(160,10351841726713381),(161,12252775786643),(163,10915478337514015),(172,28628561029),(175,13216728019513),(176,16792291452981),(184,13356179985540),(185,23376050819604),(188,6414433838246534),(191,32126883471),(194,2584131375349496293393),(195,12528190827145),(201,24736245896),(206,2996169743511343652),(207,14250881662618),(208,2272956225645335882378),(213,3501068108847718025),(214,27824827531),(216,13356717902980),(221,59089049),(223,4261370867760654),(225,3446882592060413062),(226,21381065870),(227,25543128214),(228,49888910),(229,25543126158),(230,13078081645710),(241,7297001305481864),(242,20438893087),(243,14252218067590),(244,39209685029),(246,20075359522853),(247,67228389),(249,20073077033476),(250,20079522631717),(252,10280715587439108),(253,20079522630148),(255,32931145365),(257,32929829029),(258,15691842407049),(260,26887639628),(261,4006809719719933081),(263,58786356),(265,10351222040580135),(266,10351220965264902),(268,10351222040579590),(269,4185791312452470920),(291,8175442374234153),(316,13426099274271),(331,32139233448),(332,32946890917),(333,17006251835059),(334,20486200776207),(335,20493317461543),(336,20492643227146),(337,2093335253306585617),(338,32944540840),(344,12874075152516),(345,605581031157650915618864),(346,16448965925035),(347,16311526185131),(348,2051487103507484191878),(349,62223531),(354,62215845),(363,31869461163),(369,64344787),(370,14178789908008),(376,31871062700),(381,6768202486939191),(398,13833189533829),(401,32122162831),(411,2143357926889411858961),(427,25816292520),(429,20218437193225),(434,6764211799621663),(435,2309344500429030493316),(436,30657317525),(437,34425395941),(438,1182775520544469838356),(447,31319215759),(454,16791486146613),(460,17207704499343),(465,67217573),(469,5299826304731077671),(470,3357093644141876775),(471,15969947823752),(472,1163753641890543205946500),(473,8346679073872457),(476,2272956331817464852147),(484,4006810751191576243),(485,59877573),(486,31452649643),(489,13081444705446),(490,81556),(493,1163698012723294937100944),(497,11565304672823),(510,7335878853892539431),(511,5919229587253273),(512,4041145052993441823),(515,3699591022661129),(516,4758337232088337412),(517,14593398482057),(531,55932569),(532,17205015961261),(537,31870799016),(538,32946115240),(539,7825388855981739),(540,1006394290253691112966),(541,23801699977),(542,20080727443977),(543,25550480554),(544,62758062),(550,31870767271),(554,310057376929979254859393584),(560,6556823548625471),(564,6555859303554600),(567,2272956331814239162006),(568,8178122433302569),(572,25954172462),(576,6839055918899846),(587,20081806692389),(594,219929),(596,16865318754469),(611,7332601490144943),(615,8327961805343),(617,55675557),(618,34418823825),(619,11406618723912196),(620,11406619797654020),(624,30657319109),(625,28506688132),(626,30654171780),(628,31870771879),(629,25952604724),(631,13213634720287),(639,412456891740386830560672647185),(640,4544635778404884),(641,15413601673752),(646,11407790846519817),(647,8178263236616840),(648,5005534751367688),(649,13238136261865001),(651,15828877659785),(659,16383207117454),(668,15970888681608),(671,1832547665070607),(672,4439755275993698454),(674,14596223589972),(676,16386830994574),(677,9023035391968429),(679,31461054090),(680,3876132708717076),(682,2310106995448637972),(685,67233940),(687,22829382801988),(689,8213862748890262),(690,8670639898832007),(693,4185544952321740935),(694,6239131256561290),(695,6202225922679304),(696,15414528600088),(697,13272492107934228),(703,23380216818196),(704,15420044124744),(705,8812546828612751),(707,16383207118022),(708,14321487285390),(709,16383207117966),(710,16383207115918),(711,16383071587470),(714,3176313734648058376),(716,11687544348772369),(718,27295046827),(719,15351332020305),(721,7892238646667281),(723,4511584128113225),(725,6486178573613109),(730,8812203231255706),(743,13238136266059289),(748,32946899029),(750,11970670340647492),(751,13764334260870),(752,7473338832462468),(753,15414409109600),(758,60140233),(759,29046966420),(760,32805857940),(761,32805046932),(762,7893819194637855),(763,13238136269230136),(764,2310106169745895444),(765,3479087575113048270856),(766,8811376976928900),(768,31870799048),(769,38977),(786,34418826897),(787,24206461155401),(789,33212951720),(790,15415745245736),(791,7472853358531156),(799,14182027681344),(800,15418974089336),(801,41756302),(802,13352958760068),(803,22962928639502),(804,7642403933415576602),(818,12393708111573072),(819,16454074572943),(820,17281662946454),(825,121509),(826,59089089),(827,20438893108),(828,20493049027627),(830,59093200),(831,67224265),(832,67224272),(833,34418826953),(834,6555846821302303),(835,32140254375),(837,64326293),(838,2273100658525699920039),(839,40026002959),(874,14179603914374),(893,30254931601),(896,16042292236455),(898,61182120),(899,13766485398046),(900,32138419371),(906,16318115456154),(920,20075361880580),(921,7613109953178769),(927,8142874722520726),(928,16448965138058),(929,9023579214881336),(952,4295601049061874729),(960,32670840503),(962,5922332856618116),(963,1893415378380147206),(966,13356185759364),(967,8670639898856598),(976,75923),(977,151305),(980,16037456470680),(981,13238136257932841),(982,25550478992),(983,14663337467551),(984,6874167928699929),(985,15418974085172),(990,25145463962),(1002,7894725453447199),(1004,7050084825202740),(1007,8178677569393288),(1008,55939717),(1009,59091664),(1010,55385737),(1012,208749),(1013,1097585026462719624679044),(1014,16311526184586),(1015,23932512403),(1018,203529),(1019,207625),(1020,5857215541300956164),(1021,51216542),(1024,207631),(1026,217873),(1027,219921),(1028,13357121608836),(1029,204565),(1030,51730597),(1031,5232362016805),(1032,26076586630),(1033,17005033648777),(1034,7612010443125396),(1035,49888915),(1036,25809665561),(1038,201509),(1039,49114783),(1043,187205),(1045,16792295131189),(1049,217897),(1050,221993),(1051,1876493624525727752),(1052,42565128229),(1054,8177645703238280),(1056,7317582353863036967),(1057,221999),(1058,13352152929414),(1062,50364432),(1063,8846147426546359),(1064,3665026206672904),(1065,211767),(1066,28639306374),(1068,81541),(1069,32931931799),(1070,2364612248773882307631),(1072,55915673),(1073,201533),(1074,5782117830693),(1075,204605),(1076,6767926818668601),(1077,26895266436),(1079,15487971180185),(1080,204607),(1081,23391694897),(1082,6767365236487711),(1083,1182467938350411046417),(1084,222017),(1085,20217631100425),(1086,8175442374248489),(1087,201541),(1088,2273154701721233337481),(1089,207685),(1090,28103232137),(1091,64345812),(1092,25144671894),(1093,8175433353818161),(1094,5851883828957705),(1095,7050435822441604),(1096,56732293),(1097,213837),(1098,217933),(1099,211791),(1100,3718050819520929935),(1101,7894102416891962),(1103,16386429344305),(1106,31602362568),(1107,64072345),(1108,8354667072948872),(1110,208745),(1111,215929),(1113,8174891275718697),(1117,189281),(1118,67224277),(1119,20492642438671),(1120,31863707274),(1121,32805857988),(1122,3501489288103136388),(1123,7335878509758284834),(1125,3843905800868813977),(1127,4439367835568378503),(1128,6579097431457682981),(1130,4293623424367744527),(1131,8036908886493833),(1134,4185825808144715817),(1138,13839362495620),(1139,4294759445659458692),(1140,30654171797),(1142,24736180745),(1143,61164169),(1144,32927468181),(1146,19493323295),(1148,11548800530551304),(1149,31327619716),(1150,14678217186379796),(1151,2310106995455191572),(1152,95892),(1153,7894716857499679),(1155,15489718126728),(1156,13426113454129),(1157,54363835),(1159,63820456),(1161,32808217284),(1168,2051487103508289498246),(1169,9024411665007789),(1175,4620076141512781832),(1181,61179560),(1183,2143142813759340562441),(1184,8601229325293621),(1185,32808217236),(1187,67233979),(1188,25945780782),(1190,20493046666767),(1192,62214309),(1193,61170341),(1194,13150432353326),(1195,26079995025),(1196,32124522121),(1197,25949978257),(1204,29851489467),(1205,13219822910619),(1206,7469542597233176),(1208,67229883),(1209,5567943148608052),(1213,25140472974),(1214,55915153),(1215,34415413892),(1222,5921439215804952),(1223,7894718998413855),(1225,50953375),(1226,7894514733752344),(1227,59091649),(1229,59081369),(1230,13238136261078581),(1234,6768205733112977),(1237,4620005501124517944),(1241,3717098623224259087),(1254,32132910735),(1255,13421542163009),(1256,8847939646900418),(1257,32935873173),(1258,1948551218563944980),(1261,6767375970229289),(1264,3717098084220822031),(1268,4265433515727416),(1270,88193),(1276,7296517979840132),(1278,7894105629704243),(1283,32140284584),(1285,24206461153357),(1286,16037322251431),(1287,15490523146372),(1295,27701354577),(1299,9023990740877365),(1303,15414386255889),(1305,25953123993),(1306,34420935848),(1312,13420730548753),(1325,6415121025102389),(1327,7048439722725912),(1328,7892864658853919),(1331,20080190573060),(1332,67233947),(1333,25953123990),(1334,26212352577),(1335,16866527512223),(1336,13837352645265),(1337,16040811896969),(1339,6203733590430247),(1340,33200091784),(1346,7047336037483065),(1352,11971014608316948),(1353,10492235617949223),(1354,4040582103040015896),(1355,1755653242558547256356),(1357,4758337232893643780),(1360,23395376777),(1361,32123738283),(1362,8386129953842225),(1363,13766475698740),(1364,67226309),(1368,7894513926301720),(1371,3429009824099616799),(1373,31333140553),(1386,13352152932998),(1390,7892865466310696),(1391,55937177),(1393,3573301278731210887),(1394,8811374824468100),(1395,25028539209253),(1396,49903274),(1397,11407237869474308),(1398,6978554304994439),(1400,32132923023),(1401,3465321337369165358),(1403,32528492167),(1404,1773738781402554466320),(1405,6555159625230353),(1409,7612422758410376),(1410,6765305263055401),(1412,7890111706458143),(1419,7048441743351945),(1421,61180553),(1422,31455796395),(1428,28636689032),(1429,16038668087956),(1430,31328406153),(1431,27701330513),(1432,15414409109624),(1434,1958964517782580133918),(1441,22994559108),(1442,15350261963839),(1443,20079519484425),(1445,6486037373407781),(1449,4169151857939541654),(1454,50687647),(1455,4205180654949845654),(1456,13238136269738552),(1457,4186036773160776233),(1465,31455797931),(1466,55915081),(1470,2310106167325256223),(1484,4439684908055109270),(1485,1755761110833309175305),(1489,31862131337),(1491,3910831196610054),(1496,59093185),(1497,7858783027546153),(1498,4151137043749097111),(1501,32805062809),(1503,5356836916051480),(1504,7588573701156925493),(1507,2143357926889411850769),(1508,7893275889402417),(1510,32140282028),(1511,20079521843721),(1512,4758653892645096452),(1514,4185826495331068464),(1516,5280754790071274500),(1518,1298869033782743558),(1519,13423693340815),(1520,3573301691450724487),(1521,32946901716),(1523,24206461151824),(1525,2143575159334315774473),(1527,7258857692533897),(1530,13837351070868),(1531,14177456430726),(1532,32808995476),(1533,17618138128041),(1534,17209721459866),(1535,62769838),(1536,4439367835569164935),(1537,98380),(1538,7046786156089872),(1540,1903479536090854473231),(1546,3522843456327717),(1548,33611420826),(1553,10351839440555526),(1554,8701967509033095),(1558,6520674013221508),(1561,55405747),(1562,12790294406677),(1579,1050361397559950229449862),(1580,64334019),(1586,16312332278928),(1587,1774244517161117179423),(1588,4757809466641222660),(1589,32140284639),(1590,12806291751487),(1592,13218607067193),(1594,44911248),(1595,33215340214),(1596,6837263969882756),(1597,20218434833935),(1598,58531465),(1599,20493314315786),(1600,61182149),(1601,32136864399),(1602,1840990801406741001),(1603,27017947271),(1604,2365369490687534592009),(1613,20493050336783),(1614,2198916658883004014218),(1615,15347841293864),(1616,28505357976),(1617,8141842048179854),(1618,8211176638467728),(1619,10351839440555529),(1621,5588725115503012377),(1622,26887659145),(1624,25145466541),(1626,8178122433841193),(1631,4758337853920645636),(1638,3519571921148608543),(1640,4295746325535816752),(1641,81429),(1642,6732950629850758),(1647,17622435721897),(1648,7858231926880297),(1655,12530342776463),(1656,7858231926919209),(1661,23800393865),(1662,30110450222),(1671,6836301899043977),(1672,193365),(1674,31870273708),(1680,40147121204),(1681,20493045880330),(1686,31320526473),(1688,7858783025449001),(1691,5922471102452356),(1693,39354914319),(1699,150281),(1704,6555170230271504),(1705,8385998717784711),(1707,13287603134125),(1709,4204719950711295108),(1727,16036111405223),(1732,2272847611142675662896),(1733,41757838),(1736,8390129547567212),(1745,67485376),(1746,14595412494872),(1748,62217387),(1755,58565264),(1757,10878103862289),(1763,1876493624525753364),(1766,7894514731620368),(1769,13218598940224),(1770,23126945889),(1771,13288006049453),(1772,17620690885289),(1773,24467505721),(1775,4257884227614307896),(1783,8423450695245967),(1791,28636704409),(1797,31865277060),(1808,25550470806),(1814,2253931786957059811878),(1821,16383070510219),(1846,595841864647956746922434186),(1851,32139498190),(1852,67224217),(1853,26749511816),(1854,67229851),(1857,62236869),(1868,45162631),(1872,4186038148366626847),(1882,4618171372370163753),(1883,6732951974400144),(1884,28639063705),(1892,58565257),(1897,28506687045),(1898,16042559885449),(1899,8530729333014657),(1901,58818689),(1904,12803066872378),(1907,17618139177135),(1909,65635999),(1914,8386548874665013),(1915,8812405492381362),(1922,26737658318351),(1931,17209720673429),(1932,3898195765886259332),(1934,3753896878680609340),(1936,4403828866153793674),(1942,4259643996797229732),(1943,17624046330027),(1944,16386971770940),(1947,17624046334125),(1951,61188293),(1952,48062111),(1958,32124526239),(1959,1299467168106156550),(1962,1182775521852830816824),(1975,64327877),(1976,2310108438563416601),(1977,59088585),(1978,51206288),(1980,8178677567555720),(1981,4618591518413066812),(1982,13150433142418),(1991,1755653094604706176553),(1992,27831131807),(2007,14179603914377),(2008,13352959284358),(2018,16383070527115),(2019,7612422758411400),(2020,8316592448919611),(2022,28494606482),(2030,4263160532183048),(2033,17205419663021),(2034,4619016622739333179),(2036,16034633436815),(2057,17616928309313),(2066,27824829063),(2067,6837817086647940),(2068,2143357926891024847368),(2073,10505161318092839),(2074,10281059184822788),(2077,15490387104401),(2087,20081801185813),(2089,31329723048),(2091,31328406148),(2093,3898583485611839620),(2094,32132136591),(2104,24870728329),(2105,11565311006345),(2107,25549692993),(2108,4402421487757457456),(2117,3736558609911311),(2119,32132914319),(2121,28639056537),(2124,2180901626364667392041),(2126,4403832715787429944),(2128,4295746324730533944),(2129,2236261213161363172502),(2133,32132915855),(2142,6977933679333511),(2147,27026076295),(2156,33200091796),(2159,49901215),(2160,7085415104588426),(2163,25144679071),(2175,28368253588),(2176,12252776573075),(2177,28640883332),(2178,17618138390189),(2179,13287601299103),(2180,17618139181215),(2182,14594482204312),(2183,20079519484420),(2184,32528492181),(2186,7613041099483272),(2187,2364142396675182580260),(2188,15418974085240),(2189,49888918),(2190,16248989605436),(2191,26088128149),(2192,11406621544843780),(2193,32935873156),(2194,26088928927),(2195,12736898866825),(2196,16661983364269),(2197,31870769320),(2199,32944540872),(2200,6732951972814991),(2201,25543124622),(2202,64084155),(2203,15489718391438),(2204,56966798),(2205,2309849608791141465743),(2206,13081845258906),(2207,25543128217),(2208,4313266633564828810),(2209,213845),(2210,7048441742037636),(2211,7824836412650645),(2212,26078940292),(2213,3716535675418321423),(2214,16455554409626),(2215,67224280),(2216,25146777261),(2217,14663325914246),(2218,2273315703342694476946),(2219,4620071603609303087),(2220,8424900260371610),(2221,78981),(2222,16935246204054),(2223,11978433175173),(2224,59085457),(2225,32132142730),(2226,8811376984815263),(2227,59091585),(2228,28102442641),(2229,7047339137067017),(2230,63530651),(2231,215881),(2232,32943220915),(2233,10351220562611727),(2234,64084123),(2236,32928516757),(2237,25012299413),(2238,33749059778),(2239,15488776748697),(2240,32529540757),(2241,15828877659791),(2242,63822508),(2243,203557),(2245,64311461),(2246,4617535428354661929),(2247,32932193938),(2248,203589),(2249,8670227180917398),(2250,8177095005516424),(2251,7048438648984080),(2252,3897948511188619396),(2253,199463),(2254,25550480045),(2257,199467),(2258,31317905573),(2259,16311525660298),(2260,52529829),(2261,55918233),(2262,25683385492),(2263,2263913103147229590165),(2264,16105367754383),(2265,33604335282),(2267,44912805),(2268,201515),(2270,153383),(2271,11565311005318),(2272,33736451730),(2273,51728549),(2277,16455287541928),(2278,32932193941),(2279,108184),(2281,3176526907431739439),(2282,32812947635),(2283,30657317508),(2284,32931145362),(2285,2996169743513440806),(2286,13217941772431),(2287,4439367835568381575),(2288,10383794401464336),(2290,203559),(2291,31332585639),(2292,3897946378871049348),(2293,31853726340),(2295,31316855428),(2296,49888921),(2297,14868143214727),(2298,10351428197436934),(2299,8283611403474586),(2300,4510276845343252),(2301,174925),(2302,32928254613),(2303,28506688137),(2304,32139498158),(2305,14321487286926),(2306,13767020716169),(2307,34418830032),(2308,13838693247121),(2309,32677678254),(2310,8389301556027534),(2311,7047339143139972),(2312,17622037526188),(2313,7050432593597062),(2314,8389854532038313),(2315,48053902),(2316,16041757712521),(2318,59871429),(2319,5047131594090096648),(2320,7049060217328260),(2321,64084171),(2322,4187236623983911048),(2323,6777925769841634869),(2324,14868144796296),(2326,41759374),(2329,9579574526485006),(2330,26077105284),(2332,6837815472627332),(2333,1792763079078849356932),(2335,55677125),(2336,31865277077),(2338,14866129954951),(2339,14868151087752),(2340,8706511870202504),(2341,27824827537),(2344,16933634019990),(2345,16383071558791),(2346,7894104549654047),(2347,32927468164),(2348,31862131332),(2349,166693),(2350,22347265362436),(2353,8530729728574633),(2354,10422894707880465),(2356,23130349700),(2357,159513),(2358,8177645701632135),(2359,6837538849098884),(2361,9020486857875631),(2362,7047339142091398),(2364,27025822361),(2366,128660),(2369,4367592539003116203),(2371,8809381025897114),(2372,64334021),(2373,9020073733338250),(2374,20486201562639),(2375,10878116229172),(2376,33199580821),(2377,23801438340),(2379,15417622195808),(2380,12527377640984),(2381,8313696806793753),(2383,14592988474964),(2384,5921439236297348),(2386,1182774358907616520724),(2388,25550480538),(2389,8177644760814215),(2391,6132957785691273),(2393,4511425017170179215),(2394,11565283687953),(2396,11565310955551),(2397,30098649652),(2402,14936870577318),(2405,13288006313114),(2406,4512197902166481562),(2408,4006810749039628455),(2409,46484105),(2410,17005571305133),(2411,11978433175174),(2412,31327604873),(2413,15416554471473),(2414,61723304),(2415,31870771883),(2416,30249676976),(2417,34415415493),(2419,3915045984511790212),(2424,55937689),(2425,109209)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s32997,get4 s32997 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s32997 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d2d4522e399ba2d2a191667d4522e5999e2dba19167cd49a52889a252559af4d883b6526598750f8b8a86449ab26a917a91fa17e55e9586268959565ec9aa45ea47e85f996e65e89a2661560b582971966ace0e868413f4cb80a626aa29e340a0a68688e0e104815a5d684ba128848a7309ec204f9f55657cb3a8fb566f7578cce86d475b7f6a0ea87a875a7dc566b59a966d5d9d76623759537ad86fa82c504f41382e516fc5d27de42ff33788f223e896a968a0467d585be16a85c27579fbe0bfa1b525bc96a25ba005644c2e2928590b01680f66a38bb563fc12607481c9633ce52894a4c67bc58bb2018bf11d9cf061d947fb1fe906143bcb4a37790ed105ccde105589302190d561bc47a6425853328a281473d3aa47347e724987e5613c252333576b3069769610d32e81d4bb70168bb5073c90a07355d701795d560dc0be66a582f02191f5608c6220949bdd055c176055581b0c7a35d572cc2657257d7336a2755ebcf7277b50330bd90315e2c0d25f557333368f3a5cc577b2bd8c3555cc99626695715dcc68219c93c9108c7ea614435f0d784215dbd63a227575f2d098955d5d91a5d5841a60e574b0b581020cd573f9488c355b8c9da2c99b8d24de16a24da10d46add1e46a9f791d4c7525b8571f53185a15c4e316168553354587c254c57071a0867a4e357030d681ea01350ef27690ed5b3c4727ab55e79068b8d577ccae3e355b33a7a03543bc67643b402b00a8579560d30601355732c78125552c142728551b16686b1540c3ae51b54ff0ed946d532c47e7064c1305a886d1ccc16a32e41670308c1232e873205946eb33786ea1b898663bfa2c9123d0fa12380768f554c7020a3dd52ddcc27b084ae86847e71ff82be1fa87e653153e30af98e11ffc2be54687fe62053cf3bb8f3d4ecdfb61739d154eac9962668b0e049538713fa3494cac4fa261530335392c73da8f223e3527b92a96b148ac5be7bf521734e8f3a8aa495331b89512afcb522688abd406cc523324953406895246151f3389a401381cac638151df2a193a9474c5ca25d516303795b1455ce7e28b50db33f8b8942fd1d257045cb42f869e1a9916225b85ca4369156474c3ae5d551976ff9195455c5ca1a795c1436dcf245545cb458896e1729cf245888ee1a79712458896e172917a47488f623b90da1a386a61a7834633fa29e91f8e0a0508c0e340836e5d69b168478592166857e8bd94b677a9bbe4978e8e644973d172c6a61a785ca4e591db5d58ef30ee94c9172c68e1a7916223da35647488f223b896e43687aa05d8592166807e8bd82a23e48f9a3bc98b23ca97fe0139dea81285c9474c69e5c051c734ea41546fc87e8e08889466cb722d69389458d1621a9869e466519331ea18e422832d1cbe0f67a991921cb872a859a39a772519b3ed927a4e597560eb9326570519383d9ea61bea0a1458d0da25f48d323496dd436c69e1a990da20796ba455e57257050db436869e20c51431668f99436c9668f8869e43695c1316cc5a5d650db25c869e20c975a4369cf231650db1a788325d6897273c90be0eb880142fc69e1a9939542ec59a4b8509742584a612c9e55425e0161279e91413d1da47c4e4f4138e4d3d3d32a3d390960ee839e59e50974ca83b63d34fcf23095e63f388ca235964d3f3d8ce58c4faf48991d24a14f4f4ca8f4e0ef83a24da4f4f50b83a64d64f4b05881fd3c5d8222319691357cafa2e24d2303a8f466534bb735884ae8874b9b3499a29273ccda220495f0908da924ac95e24a477f1df8c350e1c0ba0e1495f3e88fae606492b6058fa660d489f16893d9224dca670e885e71b47af36ba1151d5c2c28c090551d3e0be5529fe916ec5ba707442f1f2842d1c8c6c242e402f00e802e0cba5ce0c946f300b81391b1c6721a093b116ec5ba7d146a317585e67d345bb12b9e01073c2ea0738399118d216049442f1b0a081108c90691d417317081710feca4a8ff43ef44f9b210f8da7a1289b590c0c302128849e689430367c84ba6a242cb16e87550a6c51a43e96c908cc77a18f99dd05ccdb2109401b16d98fd004c6b617084868f040036b38caa3298baa2eb801a222888e1ba876a23980126b080026998ce66b882320009a6602080126b09aca2508ba22eb99fe05c82ba69483021c8950505ccc1a2ff8335006cbaa2eb86ee00680026998c16306808205c87b20b284d28f741730009a663399ae2020801205c9ac1006cbaa2eb86ee6b19ace0009a662e8801a1c385326ba401b2ea8bae1bb9ac60009a663399ae202080126b0801a6b2817305c816f13fa3dd006c29a67f800269980820049ac212c801a8f7816d006dace0049ac20a699fe0009a660b284d26a5875208a80190b2c0126b080026998ce605c9ae10a6c0126b080026998ce66b8823347781733ae9add05bdade03480026998c122ffa3866b58a7628496ed006c0126b080026998ba22eb8c1a2ff89421bd976e4f398420fe8e660ae94fe0c09a51) (ReplayFast.packedGroup 6 0x509cc21649ec221e8e0a52d41976dc9b7a9089cf20d4883e065a04606b9fbe4b88cfe05099867308f724a3825240d92a27b0849e0bfdec20f49ede85f42536dc9b7a32ea3469469d5e2c18aee089e1b63aba191073c92619a93b506bc58e4b8419773c86ba33f85ca0508e0a16494b503fc04204f81ae03f869277340ff06580fe33f825106bc04206b81ce66f8985073c1ae811813e01080fe73c8226073935a19d95f9073d03255741af04f804203f81ce08981ae089813e01081ce03f825373c917a91f935e85f422704f819601041cf6dc9b7a1a7a42106bcd0608081ae757419703f892633f89a903fdcf20d4a29e3408c0e3198c720dba47e5359c424bd9112054807e907818a730a17e6dc9b7a2e2a11e2bba1b621b81ce7ef4043010813e40f813e0bf804206082fe03f81960d4890607c854e89991bd065c19609483ce5e4a04608982f6076841684387c21fb9915105c46e14184ee14284d67309ec28689f56027805a2ed90463fb80f65e889fa66e42270898a890f3c19666442531ae85ee81141970bf96ba88481961a7946620c422754c87d2108404304f804206082fd010c13e010825281184163d385ee1f2822685a83ce2088936509422781185ee04f82fe1539fbe20f8226757864a18fa1b67d5853e41da3ca1ad8eae200422781185ee65e822608588011f2d36a1a0967917bc5ee1a0867e5c945ef5c1942d105c2527738041094c2fe01083521a38f4e094a2790f3cbea66442530bf854e7ef80fe2b38352186861e1839d5e86da41a7d580a25d380fe0db82120f39cc204487c9010c252010a0465e4942e19d9815010c2521ae8f4e03f82fe0d490c21058b12757a2be01087ca2788c7a93c812e2d2a0b646fa16a333855a86d8ada17b9f552d2c2522474b1309486ba3d38b1265e93692c4c22208488038649cc204b8b95105d5fe4f183aa60542532f182fe2139bb2094a046699997a19f8801094c2fe2139bb217282527578416010835225f881e15f91bd105c8e625999de1649d69094c41609487cb2e58e66864441785a837a5ac4253239983a259a18e09442ff6dc9b7a90842531ac825211685ca3209f561069641099c06e95042534ff938e116a319071def6868413f04f9b720d181c68a78d0273c8c0e3198c720dba2360e2a47e01f8152091a17e9079986357818a73081f25f5a1b60749fbe09481cf09981ce811426708a85b64ef946e26893b9094d6ba23c9bb2677a2ad074ce428d841cf1ae8592166846e7b0a1ae21e8e8a40da1a28cda3466529a25071c13e0d18252074812603f81c6073934a0b79021073c1ce2d241d304f82fe071a4960748c2e0b782662c4813e0bf81c62de930e1f242ff0bf9f22105a19239982fe094902a5e4a0461aea4f22e18a05399d99e2d48b010bfc252105a19240a8e660bf522f2d4945140ad9762d8942d105c2521059992399c1f29168e65105c2521059992399d5a22e1c3b651d441709482fe0ba8b966dca3e2916a04a31e81de333a4f28c997321aea3061e0841680998150bfc9120bfa169105df5686da45a8ab85c28d8a04635186ba4229029094c2524ad84162d2c88286d88cb6768e6a60e441710582511f2d9ce42aa47e66aa17d105d2b607481ca92582de4ab425303f83460cf82525aea5b60bfa04685a89661f2a10d0bfd96664688ca60e42535ae9b728f882d29168416925825286499ce2cb99d9094c2d22e1825231e94e239982fd105c41603fcb8e86480fe2d244178f888fa0b4a04a0d684164ba9826422999e8118c7a259832d105c2d20d6a04a105a1922d8922e7d844170b4835a812a3e223e83462e58c7a105a5b6422a0460cb902a75b51634589496038947d458c0da45841af59a981206681ae50a566b4d6967206895f9509d976056998d4d7d42659a49ab45ea47e85f9cf226a935e0ed99f166ad9e626899b1200c8025d6597b51c98430569451320c19a60e413f67f813e320984250989ab0e889a9509d55e0e7942665e9431509c15a2779425610d17a33fa5c66a3a17d4d7d9ae51b89a24d7555f557815a55949ab0ea933227789a94ccd33e0569331320cf4e5ac89de3204a8b20ba10d04fda5267f8cfe8a78c6691fa17e66a813e33fa29e319a47e85f9ac231298422208e0a86da1a22a2841205689a266d5ac36b0839e33fa29e319a47e6b199be6eca10e0c1a40a7305ac738281428689ef6104815a5115ac333fa29e319a47e85f80d66ec8e0a86884120569596268957966accfe8a78c6691fa17e33a99aa843a5c267c830673082620509bb29025a8f5a696aa268969104fc13e6a35a978cb94456a3db4a0e79a8d04fc69a970813e8115a8f51e9a8b056945966ae29e33f99be82999a91f2d5a264687ca630582760986765145a6757f86764da5a5368e96b167fdcf269496b267b815a27799fd694da5268a5a3b68e99ed694d33668d9a3b05699cd68dd33667b5a2b4cd96b1689e0667d559ff51483aa65d59bb2e5a191)) (q (ReplayFast.packedGroup 6 0x3928ce22c8825a90ca1a212881b6934818a7ef814a05480f2757a1b616c979a2e5955227e819506dcce2096a43286884a22c88e4a1639fbe03ca1b63338b9675789fa29285b2053819785f83da432901e40d8cbe5f3a34645b85424498e222b040f390c8ea2868401b339801903bc59a0978156062401b006859a7309ec2016819686480ee86894b62858d6206d820e0909d5e02680f23f990fe890a17e363979a089ce9e86d41b703b8196864801a1669b726de9eea04f8a720218d8e4548bfa279a2f903bc1968649cc27b0805a006859a6dc9b7a35e979a17885ae055a1b64ea8e2e38a9fbe0d2836a778822e0be822609090227578b160258ad2179814e59781b627e8ffe3fa80ed089cce204f818a281808631e965629b41977309ec2016801a16686663928ce26dc9b7a2c8825e15b8b962e38b9a27e89e20bf819686882263978e265e6955285f8a7630e8e7a16986167d5880e3b691765054227730805a27e89e26de9b720bf8196868859a0898d8a554a1ba3e3a17e32ba41a054818a01f9de2827a4b62864227278859a6dc9b7a0558e5a0628e2a2a4802601f80860d181f61d7863a56e86923d341971669b726de8d7a5e685e286d8e2a2a4836a1bf9de27d5a2ae0be809e6538f4603d401b3398226868801a06081968648ed281142270068182065a04635ea1925e680fd065c20e730a0460919d5e065a1a20898d8e5e68261089dec2730809a811849e85f9ef67a741977b0a04635e982e396979a85f8e3286d8d767ef9a765e7401b7309b726de801a089819629c89920219d06363915227989ea8a48e2a4c042278119ec206589fa35ea192127919a37c82265e6818606ba17e264a3ae4b1a25106bcb5a40740ff3aba1b5006dcc28119ec2338801a8688b9627e8bb6127805a4118fee65f8ea259b401b7b0a04660ba17e35d8ce22e589fa2c8849e0168e4a5a390ca40790364118cbe5f3a3368d18fee45b997e4499d5e2b08cce2a3a1b600686b67ef9f5618a9b5103ac04203a81ae969a1ae3389ec203f84c6864856a3389ec2131a19201b82569499fbe35a8e1a58da17e01a8aae19a89fa39389ad131c46e095806e6dc9b7a165a1a212a847e8439f5661699f602c832204e857228e84231e28c3503fe1ae0958ce2108a1921eb919a108a19227e84c603fa17d1ebe19219ac25604f442301b82569499fbe165a1a20948a4a85f842214f459729882510fdd85a04e8a3a29798ad086c06e0969ab506be1ae81180ea06b825a0fd41af86ba04603a804206b821a0fd44c72ab901d086ca6219a41af1658197864813f2dc81ad03ac04203a808204f8592065846e10041974a99cc286b8ce2065821a0978a7226489a631aa4da42a421b86b92a68688592020a5260629fbe0548e1a75796ca13187ae7d54197086820e09782428649d5e0268195086c592020818a0549d5e0268b96864821a065413f03a80827308042811813e11b84ba8f7a1a1065e352065a17e0178ff2575413f811a1ae04f866b3aea1a104fe1ae19aa0460209cc2338982e85f805e1f08b9627e87ca757997e3f8a3464a6813d1f2cce27308b962968a3627e982e85f805e0208cce86d87ca7d584d278c47cb02786b64178fee03d83ba03c47c30609386261a0265e9413f5a19fbd03adcc286b80427b0813e81180ea0fd805a127887a4118fee27e997e7578ce20918cce3a5a1b503adcc2010813e0109ec2811849e86b887a19a90368d18ce203a9fbe4a69d5e0918b9503ae046127887a40e908e4118fee01680421f0820e0608246757809a03a83be1a18e96169954686d47c3165804119ae04686b83f73b1a19104fe1ae7b09cc20168ce20fda192097856e21e813e411982e3fba1a219a89fa3a2a1b66139d5e026881119ae192165cce22e5456f7b09cc26dc9b7a11b94b611e84a67d5a10e2e38b96370a0a65da89e230d878a315413f85fa1920978ce27308b9627e813e86885967a7809a15b45978648ce2084856f757984e14fce8a86d413f0f490463fb805a14f9e9e026809e04f453f14f9f561bf8212757453f02783ba03d43f77b09cc20fda17e14f846e52d847a360a3ce7d5453f2c89cc2016887a4118fee2dc853e360856b3ada1a114fc086730a43a8eb89fa31a80f2025809a0279d5e7d586fe184907a25743f77b08d6a730805a2838aae575901e441846e52d847a12990467d5a10e3a483f6370a1b61859afe1db854a513440b3648596102442361392b27579f56105c47e0f3de0a40d83d10bfc582908856a15b9f8a8d342633a8a1b5093c24e04e41af2d681ad094c2622e541af2d99439065ca16283a1a2640a17d04fdd5e1bf9f5503fc50e292a1a23ada191010c13e6dc9b7a01081829084043010813e03f9b726dea42206581ae33f92e28119cf20509cc2094849e12184ba7b09f568688d92380425366192e2811854e7ef835220f8f724a392a20bf825240d41af065854e169883e1669fbe73ca1ae33c90768c38cfe) (ReplayFast.packedGroup 6 0x938ce605181824f6414705185f267e8a8a19d86e72a39475051ddb617c865223e88ea05197f625e80a620989d64b186e659891361d38fa21b0991925eddb626185f305185f21aa869625e892917cc1462c08b1217c869e28d45f32c085f267e4b13632824d263ceca3a9a1991b5d5e62638cae1b54b03051869276d498f3968e2e579497b09085f1096d6d63e896d9051cc5a051833a263825a25e8ea63b5a03d263c1460ce806e1009db609387ae26384020ce99c2219a5b22c08dbe25e8fca68f9b026da8b1a4f0498f6a9821a2634b032198e0a2998ac52b7cfa25694a8f3e89479051c24e1668a8e16e81461a84a8f166a255263c06e195865223e9aa6054995a95081fa28f898e32ca0e22614a8b7c39f7a176a03d25ee0325b39f41100c97a7c394ee80d433b100833a7c34a5f2d899cd0c5c0b20c5881e0c88571296cdc251a4a3b372862e38445e317891a915bc56e7939c5212ba035285c4e626144d31348a6201da289281cc3261249af1448985218c8627be466b2b7866a0849d1d1f4c9fa2e546bf08ba1851acc0ae46745b3539985a2b1459716ca3a514bc07692b44030ce8a0679343db174a1963a3a199093c24e00684020f686aa76d43db09383da16480827ba9d328a486be3e644030f68082100824d0f6c52e26b87d20938a3a00685960f645d33a68eb286943db26b824e174825e28e852e1ac817629783d926bc24e174825e2e38b962788a3a14b868e18586125799f8a26b45d314b824e0068a5a2a28a161bf84de1744a5f67796ba2b643db0f695e51f4cdca1f44a5b1858a89241c0de52c47d33e48e3639e45d336d888239e97fe38ea4068e5452f28e801a093852e165c69e4f6452f093801a28e8f923db89060978b8e2e58f9a73e87d24b896e632b8c9a32985d25b7852e16e86a229781ae0db831a8938832579973239e452f006824e16583de14b8a8d241ca8a2858db651a869239e45d30978b8e2e589e200686b217481760618a5a0f7854a49d852e36e8ac257947d30978b8e2e589e2006868e1a49d321f48c5a16e86a201b8132606836d1f4c25e1a39eea2e38b9627887d27e28905174c6b205d81862c08c5a17485ba02a81328f8a55d2c0c9661a885c92b0c7627364aaf2db8b012a4ca928ed9f292a4ca9211e911a7a14a936fd84767204a8f2a38e8e7ad9f4a11e9cb52a3df4e7ae847a72e4a172858ebe3b2a1952a2ca8a8628e8e8614a8b3a98ebe8694a3b76d8019285e1863aca181282c0be3d2489f3378f4d1a8c6a2227a0fe11d9eb1257c0be25745eb17aa1722859ca9174c5d228e45eb2828a0e72c45df8609eae12b9cad174c5de74485d274545df17a85de7bf4a3b7529f3e1759fa1227c89e1a84a3774c815296b90b20624a230af87e61fc9565286e19a7eb85e6754489f124847e7a14403164840116ec5ba227847e1259bf526bccb2241e2b6062489f7ac9cb211e9f451a8df4678084aa7ca45f317c9f4e7bf85e674445f317c86a21769d5917cdfb617c9d151f4cf6a0f793a11afe2f20db463b4278915093c6be006824e1f4863a1f48f923da8f9a80e89ae3aca0351f4ddb622787d22414a0711e9c51241d2e2241402b92b802a5c449072278e3e5db46bf093801a1af863a3e68f923da86be24189af3668e3636d84fe14093a239da25e264920e26ac98676d46bf1af83de24146bf4b8889e3e48e365db86363da8f9a26086bd25ec97a11c848a7ac497b78084a27d1493782a9eae1c49dd1241cec23b3a1951d8ccde1d848773229b150e6cc8a0e648135c983ae56b480f8c8806516cc5b274585aa7444803192898116cc5b248a47d318d89811f2c07669b47b30b887b11f0c1fa02ea3bd1ebd85a261479b73c8cfe05046bf1af8f2902ec0ba07e475f8d1a0651afd17a76d466b08a8a2118ec08292b8f99178d3b216d85b275645af422a4690fdc0b201b825a0fd456f15b9bf612e9eb115bc4a21279cb115ac626506433b0ce849e11c9c1d131c9fa2e2440b08da1850f6ccae3e442ff13889850a5c5c2611426327e89c907dc20e07d425309a8295093c01a093a03a3a3a03d093cec23aaa1a5089c3d285d41b723d897906bc06e0959859065c05a5a390463fb809e055c22e634414b1828e3e03f414709586b21af8876259866103fc57e1e640f313a9fd103bc0aa09340eb02c84ea0864043291a351006c04203a801a03c80ee1029ec103bdb7a6dc80f2166801a01b825606280fe868815e054834e03ba192051813e2e6a4068ac4147089a19103fcd7a05540ef03c859a006806e095818a0549d5e057a5267ef86663928ce26dc9b7a2c8859613180ee0948b8e8688d52362955227ea41a86ea17e39792b201a9f5636ba2e63b6905241891b240e90fe456a28681aa09e26c952237b40f3339801a052818203ca19281180fe051819503fe19203fa045052c01a03ca1927b0a04605281973b4a1a1052ceae86d814a11b940d052c13e27e963606ba17d03cdec2811806e))) (q (q (ReplayFast.packedGroup 6 0x2888b1351e83ae5ad4a233148f3228883ae4f49699288c6e691391d6429828e4dc49f777099651c6e2ea8f58719239dc660879bd5117c39e117481b0ab8fc220648db51b9456511898e814481b643a2911b8e2f63d086e11ebd6fa54046cf1eba4c9082c182082455f48797c5082cf720d48a222c4855e222857e082455f239896a8d692e20ff97ad082c9821188f722c48352221932642d8ef6222855e288881a20f89263ed920209e91e288881861d2881e88687761db86ce8e78f262f480963538da25cc89f608088822e38c360828b1610c905241690c643888a26d599c253088d92c5dab26a79aba4f09a312c4c3523dca5992c3cade5684b0b1a695a51ccccd67b98731117d59e54a94a5116c45e1168d3a57b4b0366d99ea8fc99d12b0d6460eb94012abd4ae0eb93412a3c39e5694a8b4d4815a4fd481b0d48f72206920296583fe9664a5b5ef81c928dd54e5bf8de66234a233dca50d286cfa25ad46f300e86f126bc1ee26b452f478852e0c9496f25ba10d285c67e19d96d1282cd3e3518e7a4ea49d33eea21526bc9f257649ab87488467f3498f8cb9809257d1662b1886637f8d2a796492b3e8991d074c1d22cea3625fe910d138c46e28843f713883f5240d1ae0fe417f05f90d11a5dbb61a548f70838aad051cbae05142ef0bb95c523acd6a468480332598511f2c62a28244cf184895d099c4ce1f2423f08f826506bc50606b408b25a8089059cc1e059448f11b848d1ecc1f2049a471041cf9e04147af41a91ed130c7de3d58dea03891e641984c11e9cfb2620478711f9c311dfc3aa526474f5598fa656945eb63685e91b5cde641b46cb63c87b11aac2da208832d1a9c6a600f8bbd1a9cbbe28d802602a88751a6d77e52b469743498e11a4cc76923464f31da4510e1c386665464334a914917dd5f250c45f356b839e52e45eb17d98e5178cb6e37780de2fd96c1070c1c264445df0ed94490f8c3a20f845970ed950d160d50e0ed93dd11ac46a4d383b6522446b0e883aa4c8443b18787a5108c7821df43e30ed93710f1c2da7e343871b29681096d55e52442570e896b5093e27233e42470ed83aa51f424309083b60ea94a9090d33e0e8936d08cc23203680e255e423351180e64cf41b74cc9315055cfee055401b006810704181b608c82560938612166a3b908cc25609381b6041861208c8242546423309581b6041861202f84d61aa823296b88f625f423306d869e0418256093861202f8b9a11a41b704181b60959db6261823226041b704181b613889a906dddb6041825a09580be17c824696b81b6206846a3738dd234f80a62e88cde36a81520938d0e0f18b962c395de260838639f8bd21ea43c79288c6a4488c8906dc1b6081424776d8256091810626184e61a942ff17a8a89096ddb6041825618f8981095c1060f182fe136825a093825654643c7096825609383c654685810f1c25a095810609382fe137859a34386d66d4880267e42ff0bf825a178824d0bfc642096ddb604182fe18382561a38692096810667d824e0f1881e25f425b0bf825a09386924a88256316868e04186161b585950f1cb9a74c84650bfc2fe76d43171e184210bfc2fe0968256041824e31683c602c92a201ba37e10ea28a1eb8c7a0f8831693985710f8c3e26c042ff76d81060bf8583095866a1b9443b6d79b061289a7d0f1d2a215b425b096824e2268105096ddb604184de2854257093810610e83c6160864e09782562749b524a885962008259165c98e17745830f1869a76d43c709383c66d48106072858216543c710e810629683c61d3464f3728e261858e7910ec106093843a13786aa1a5825e6d4864e24a8803286898e3a6a189193c43a1a586430418d0e093443b093810610e81ca16085e36d4859717899f9160ce2637297fe4718d4d10eddb604183c655c843a24089850f1c106190898276d430f08f9f5d051c34a32e4107160824e0518e2676d88ea041830e27391f22208e7a2c28d3e37183c608f8a8d0f1c15226188260298ce62e8851e02a806e04d8c6a2b0430f04188ea76d8802051410723a9db616083c64ca88ea093810667e9b52165410776d858223a89ae14680a64b1881a0f181460938106163864e23e81821a98b8e6db8af22e58e7231a8a4a3cf8bde0c38f1d041ddb616088ea26b851a0f1814609380a6209979a34c8bda902810642a49af0f188ea76d89ae16043c723a8582051824e0f18a8f339851d0f1ce2647c8db639d8c0219a83c61b948eb051858276d8692093869e38988e92a2e18272b8a1285b46a71a98ed63b2a0351a9e0323b3a181160c24e051940e31685824a88401160ddb638985821a9869a23acb9a39e4583316940e16692a21a885ba01b818a7ba9d328a4a0e283945770d192d5051c8ea1d3824e051858238c85763968d8a4a34a3700da4e925ecaee05a48eb76d897a23a824d25ec24e96f814523ade5e051474f1d3a03e3a6a0351d3ceaa3b3a19917ccce60934147) (ReplayFast.packedGroup 6 0x2e7441b4cd9a2a5ae87aa8d5828a076837f94b991a67386da67941b7039808a00581b66ab86c22dc964a5a696b63308c5233291724578a265709b76592a1265aa933a58a41b706d87aa0a2817603980160df93120ee95a68d5908a8638b010dfd6ba1ea83a60df83cb4a592aa88f437f1ea81862dc837e0e996ba005841a1e685ca0ee86761ea8b720df8c525ae953a562941645c915e33b86e20f2441b2dc8de20ee953a94c958a1f79ea90dfcc520a29292916a3560b482a2063837e0768cca47f916a4c199c644b970232399d506dc08a5ad80e60228b7206d8a5a6dd801605d82da75c96aa5f3969a45b91728a1a2de41391925a441b7039808a6dd80e602281b62489202213828a592962a2aa96a906dc18605d808a00589761e68a5a580964a199841a13081b65a443cb1f3a44e25b828f1c39fe5039c28e022937248d94765ae90de3ed932e33f883203994050a3c08a0a386c24dc43a7118a2490a3cce202280164dc923651e96ba1ea8c52501945a88f941622b894a23b916a4d0942242999564fb408b022828e0eb99ee4cd8a8d0a3d47a022c28e022815a0e983720e786990e9d336673428f6a2808b0eb80160229aae05d837229683a60f282da75c946e32f828e5128c4e45b91728a1a2de41394590a3c8de5fa408b0dc8016022a5c23ed868e25f90ba248408b02283ae68e41b786385ad022c3720228ce24cd8fb64cb8cfe06d408b51e80160229bae0dc87225018c520e983722ab94220a38a264e5a1261eb93ed0a3d1d6429828e4fb408b50183722b083a6005837229693ca2ab894a25d879a022869e37887de6779afe750494b8d691960a28b1a4fb41b706d80e62a2940123ecc76043908923cc1863c648df8709341235d13291648334379341209c0da724839e38347db4b998a11b5d9d267a99b61b597590c2c2322c540e71d187da6ec8e0a00580e66a5a13d0b1c2c60c2481b20690c11e6c01647440e700587466ec87da03995491d1c01617289851b0c0161a3a20d16adf328488496723435702a908a0d544fb6578579129ceb680d431f415a2f60b04293045a4d9043c10e8f9420b0828c2e27c9189082dc762c78cb20e6402b00a9e59059db0e6c288dd029deee84f84a673f408b1f7841a2359f2d005c1820a487aa0a2818605d83465ae8cde082816602989d6209869e4cb82a61b8808a26088ae23c88fa1e6831e0058e5216787461b085aa51384fa04146c367293fa4c286762d88c8a21d97022e39ff513ecc62646996665586c242b894a90f822a791873a7ff40170a9818605d8f9a3e48d162f48f6e79684fe13ea44a2e58a0a32288765c0943e00595a203799b10c7c20a0a496ba1ea816602989d6209869e4cb86e2022898223c88fa1e682a60c783ba1d1cb0e1d1431f08282925ae87aa05980a627588261a7932e1b8808a26088f223e879a05d831e0ee8add1e6c2a605d86e61d1831e51d474706181760d18cde394859e51385ab3e19dd65fe8c8a21d97022a7431f3e68f923458bd23db857a79684fe13284fa912813e2e59fce81b85aa7d9408b0a4818605d896a88d808a3e09dd6322408b1ea896a0e4808a02982a61a7818608293261ec8d4679641670a496ba0598831074e0022129f81059c1660a483461ea96ba337820a8f8a3564cda45a0b481da0c7831a1b8896a25988fa1d199de1e68d1615781d291291662e5973a316938e5c38b6e7f241670a496ba20c8ce20a483461ea96ba337820a8f8a35691682d2076831e0c686e225a896623e8746677879a4438d161579e5a91291663958f8604f8b963168f2a0599b9e257ceee30d479b3e3944e329895e316437f3308cbe67142930df8292029932e117c45e4dc9b765ac445f25c83ae27d9a390a4c37e0a4845e4cb976233a8fb631ca0a61e6a5c638393724589a8e737445f0a496b20a493720df9b750a4c37e0a4845e4cb976233a8fb631ca0a61e6a56a9718b1208c839e2c5d586565957a379a0512c4cde20e7866f6d2866e55f445f0df82920eb845e27dc39e2c342930df89f64cb976233a946e31c8b220a493952b6d46e0a4c98e4d093ee516944a0a480e641b49f70df89730f287232b094710dfc176082881e1b893360df896625c868e17289f61c68722646927a1b0a0d21b996b267e819a7c78ada74b47232c58b1228687225804b131b088ce0eb86e6834437f06181764cd820a0df871b1c6892b58898be626a576056471b58a83ae4fb437f209881e4cd89f61b8892a64686c21c6831a0df96ae51c9752672930a19f88ce4228b627fd9c4a7fb8b8e084892207b9d190dfd91a1b08ac25ac837e084821e712471b646836e1c6a4ae67b86c22b09a5204196b20df821e79187367654ac31b98a23610936924ac826207933627d87be288828a0ab8b1224a8ac25018b7247f83ae58f4b132c48b1a2ce83ae2864b3b3cc8aaa1eb95b66718b723789ea92c6c6e62aa946d288c6e20db871a3c18a222c5d4060eb9649288c7be)) (q (ReplayFast.packedGroup 6 0x810429b16880d505dc17603541d77f180d5072c0324c941bf00ca4dd06de39a8eaa30104dc136062c1da24a413773c8f9e07681271f698c5011d89662a899e58640330128ff601192ce00c801606d98fe7ba404704d80460ed83a2049930e00c899231994de489412700c812649b8df64824137011892600c899256f92523199226537841d011c03226495be53640330728032338818a04d804666692c9011c1ca00c804604d83aa3389232056922100cc18a01180320df818a0118faa01180320d5418b0628047011804b00581bd011c03204d80460129cf21098452072c03249c404b0758fb9011c03204d81d649684261148f6100cc03200fc182035403348d9eea005834613083ca0db828a07285920a6833e52080320ed924900cc13600c804a011803e301925a62e95810cfc0161188d4a31d833e8f894de1ae81da24488221d5429b04d92ca4b092be4ae819e4a741cb7ba801613084f248483ca04d89920729da681841cb13081267ba84f22828b22072818e00592120d1836e0a283ca775846233680323518ba60128996011803e33d8f8279699428f882d23c2891230d882253c829a91944f30d1804a0cf9f99130deea00592ce0f0930d0f2c12600c899a0128b760f2a26d114c9de13c44274c2920649b441f48f924e495899e48e413704d8d3e3528d323519dae3e7841e4bb8fa64af441f0498c4a062c032011818904dcf9e04980323518d4a0118d3e34c9dae3418dfa3129cf21078136062c016062441f34f8d4a34c8d4676b81263e79cf23128fa6520923104dc03200f813626492ca4b092ba48f921a37789a25e3441b106894e256a101106e03a251a0190f2c7b2282437f482837e49843570d5920a0dfc3c249b43574e7931d0cfc03201287b2916430b1c382c7253a0210acc2b27f9894e82042b325689467fa429b00c804a011803e401a2864bc92de0b9958108cd80e59988c664c417b22e88b658040d703581be5e983c205e93ad06fc1be05e978603593da5ae93ae5e583ba53aa3565f697e66698aa906fc17a03595ea0eb93ad05ec17a06f829905ec0d64f692fa5f6928a0ac817a90482310acd7863c497e505ec0d64be97da32f817a4f6828a2bfa28645b97ce3138b425ed8bc25f4429b6ea80d508cd7ca2d397b506dc3460cf81263d7419b1589b51035c0d65f8416740b87b20e4413f1e0877621f40cb032831503dc88a1da8f79003dd7203d800e1668b9903dcba231b82da03d819a5a9412373f847a7db40f704fa205003c2da31b8ba2003895203d81660488ac60a641230b68ba231b81665cc8cd669893da5b2829a1458df20488b3e2e49ba275c8fb9059cf3a11484465d996c903dc00e2548f3a0b68c6e2e8881e20880f639f8452370877a1db8c9a32788865a29a860599b8212896c903dc822003895231b80f606d8232678996a0c68a562f7423300388225b241b725496ca3829969003c0f6005800e066cc9a6d18f9103dc13e2e88c6e0b680f5003c59e005813e0b68c6e2e8858e0039776066911d003c13e0b68c6e0bd8ba23e2800e03dd6a6881400f1638016368874a3359db66a49b326bc81b66f085b638782323709abe11c842684590524179a4a40ea3723fb98fa0f4854268b9b92001800e44789fa03d42336f08c1e3cea42a3759bba11484a264f41b76cc9a9236898d63729bba6af8d6261b9a2e7648ed26e8419b5a98c9a6d18f8d04fc2da0ac408b62f961258840170608015014c8f604f922e51040170228f9e00580524cd8d028a7932e33fa5c21d18b223039bb238281422e2a47e1a3819a06d96ba6c5859a16499de2be8ee208c880a1f187f261542333a3a13106dc14238281b608c82c620987f294742c738288d906dc142382880a2098ad9066c14238293420c294be19b40530228f9e005a20a02280522c3819a1b983ba67b4053022841e0df8f9e0058186261874605d869e450852e06d82d25ae87aa916a3561b882a267798b215797020d588d62e3943e5e2805216a41b7022819a1b981b60eb99ed066c08a10786e60df8f9e005819a2c38c620f296ba1ea874625f828a22b83ba659991a655a4d60b143cb022819a2c386e60e781b5066c08a107837e3e7801606189861d181761a787f606682d25ae87aa916a3561b885920a899de415855e62c908a5c083568638b8e50f85a9066c08a3e78016261817625f99fa1b9837e06d89220669d721668a5a73e8f9a3e4836e32b8f6a3ca97fe422a18e2e588f664e9d3d0e9dc6a1c19bf10dfc08a3e792e20059e6d06dca1a5ac40e78be9245022c01606d808a68d99ee335a5c25d88cea3ed8cfe1a785ca2ff8c0a3038a8205082327289cfe12a8592703408b06d808a005841a0398cd6970976233a8fb633f869e1728bfe3028c0e2a08142378859202940e702280e606d841a05d80165ac96ba1ea86c20e981860f2867613085ca0a2991a568930e29787e221da0122e393f263082a60df44c3378846e64695a25d586ce) (ReplayFast.packedGroup 6 0x3e783763388b9a2ca81761b38a96293a5b258b8a36123a0721a093790b1ca5a0aaa5e631d9cf23e783762c08b9a2ca81761b38a9696c962e65682c52e6e26a06d42c7123975a0b187ee0b04b2b2ca8a592c0ca5a31d8b022cac17600c4b034158ce60aaa3de05da13a1b38a966568b02810a1aa3aea19d0b1c2c68088b2a7514b031bd89467ff8b2a74d4a5b31d8cd60dba1fe86c83262968b012cac21e50d494325082c5266c99a2ca437f3288ca62c7888e18785ea6d09aaa6a0837e6d34b0f31d8cd60c6806e2c3836d2e4c03a27c91ca2e24b8773c8f9e3388385293d60e29398712ded92a0eb964d2d9c1e2929804d213c84e3d34b4f05488512d2c1461c848ff23f92020ff88312d1c36e44884c104cdaa604c4b436a89435221c3fe0da88852cfc49677d4b3b021a5252cccb327c0847a7114b3312b847e704499b2669f5a11e9cc9266c4ae2664b2b7b39e061259bf92c9d6320eb98dd2c6deee786849670349930ef934123ee3e2186a45912fc49212f9be11c4c71223e9a561cd9a7123ec70a1c19a4d138c4e26c041cf07386721a088f9138ccaa1389a9a6be9a6a1c189912c5ce3e38982991c4db3e69e87126974b1302a804d2c3ccaa2c0c6b2130435b0b4a04a0d68aff13c87a92b7cbaa2e885312b6cba22694ac305d804d2afc67e1a097212abcb2e6264aab12f8b292a5e18e13c4a8f46697422d8938d2a0c6b204c47fb3ba87f9297ca5e7a5847e7ce4a5f12484aa7848e8a78545bf16fa029296c06e01f8325293c15a620492333889223d94a274f989262d18f65286c16a4608299248c1da3388922558413733881350b9c2e68fd8abd1fec7fa10c437f11d837d03dcf7203d498f11b898d282d63a0a649f72c991dd109c06a398411b1dda521040c11a04084c2109836d277c4c232e45b314485b11aad14644a89a23318b310b1c2c6842457732a85760b686aa0ca832e01b813a1e09801275c8462129fed266c47e70849978a59366521499311f8f0d1bcca4e1bc91cd231c8c660f9602261c15a30147ff10d882e14a46cb16d941d0c7c7560c786de41542bb0ae87fd092c50e09286b9175c15202f804d14bda066808cb9138db1a6c78cb90afcaea8b142bb13882bd09fc74a1c1807200d809602c86ca7c5a58a3ce80ae0ae8bd6822827e152a09109fc47e8fa905240e83d102bc70602a9d2a02c9f1602b80366ce9b3614b81124e9a08a09f85d6824847e4df88960129381175cd7e381427f08782227f9a08e09f9f86175814e166a09669190768c383d211fa5b282449831c49de611f9d8d25fe0163a2a01d1fcccde1fc49771269c5d25cc97211f9da21c49ff925cdf061c49d8925bc41e08c445b1db845925ac0be4904953425895212b9e49259c75e40d46e71b98659256e0c21c5a1dd254c4ba425494b1ec86e124ac4ce14846e71de86550a1c28601342b70ad8ba216d86e203086e5248c3be0ee93d523ec03e4dd48f71b0838923cc7aa0ba9b160a982b6054a2ba030804d200d2020a88f720d48c760dd8cd605d883215384f28ec98668a3a2223e58e2e2a78aee2008d3a3be859a26b8d1a19548ef5d28425214c34689fa45a1ea87da24440d721480d5237d14203548db8ce80d51d8c762035402b00a80d51d4c75203547471d180d51b6c6da03548d75c780d522ed71203548b787380d521dde42035466f19b80d520cd96203548278a880d5207e27a035446311880d5206ce52035458716180d5164c592035459b16680d5163c58e035418706180d515fc57e035455715580d5154c552035480b39580d51a2c68a035454f15380d5156c55a03547f30ba96a5039c0e603547e71688d011f8c68e0cb476773e876653447df041a10d1f6c1e613c45c70d492023dc888a9549b520ffa26903fe45a0aa81520a8804e02f87220c3a3560b48346337837631d864e20a80fe4b48c3625ea5223de40ff6198f7a6d4a26a8fe910e17180fe14747cf02a815213c47c71ea85e91d7e3361d747af041a1ad00cc03223e479b00c88191d8c03223c475300c8a95039c032039474700ca505078c032078420b00c82091c8c0324fc46cb00c86c9070c03207046e700c87611b8c03221d439b00c83991b6c032633435f00c835d1b3c0328cc46c300c8c891a7c032813469b00ca2fd1a3c032572434300c834119bc03296a45cb00ca23d16dc0328a942e300c82e10d8c0320d845af00c90a916ac03240445a300ca2d1167c03291a456300ca3d1150c0328be452f00c9a1d13cc03242244c300ca291118c032894445300c8d4d013c032013442700c95a9029c0a610984aa12b9ca1109e22e7a842c35c597220679719060c73a85440170c7a26a0b09056888827a10982ba0c78f760d48c263039186005a4b25fe8d42114803205781823228a9e7b98f4d114e30a88840173508d2e0058e59109c2c2415a2220c780323dd95c9107d0ea5a042bf0af87e65ca43cb3c599710dfc6fa1d4435760c8cf90cfdfea7938716)))) (q (q (q (ReplayFast.packedGroup 6 0x205831213c89a62e48a762e28ce60b1837e89a8f9617a8ca6032a17a07b896d0dfc37631d80320a8a5e6205808205b89a629d8b8a0c4a3e233582c689a8f962e685ea2d08ca663a8822032a17a07b88d20f2823224c80e222442c7335837d046c176002803231d8376335811a020a5e604d831213c85362e482c60dfc5322b7895d0b1c4f200c82a297988160a2808205ba3e200287be31d9cf23e7837633889a62e48a762e2837e20884ca26ba17a1718d5e8bd841280a99a27fba056162870e0b1441315886c50dfc0828f8800a338a3d60df82c22e6a02a7fb870e815413731d836e33998ea04d88ba8ba42c319e8439046e3e205d800a00c87be31d9cf23e783760bd8ce29798186104882a11b81360db828a0a8881613c80962e4811a29382c21a09e5271583aa5ee96265878bf2585411b00c836e0c4828a979a3e200287be31d9cf23e78cd633885361589b0a80a9e5230d87060469fed158c68219c946e158947a2a2899e5be93be3d69411158d3624d4a54a4db45378f88b85104e3e2002803273c8f9e33888220df8412123c67a10e972a582815a56b443b1a093924e2899e4d144130b6837631d8cd66c2a02a79487361c19d9e7fb84f21dd8b9230d437f8f89cf20c2cf9e0c2433707585c50b1e3e20029cf23e78ce229382c21a0a02a7df89d657d42c34fa934e26793dd04dc1860daa48a130400b166800903bc0ee7b6870e79a40ef1ce8706833400b00280ee05d83761ae803220aa5e60b682c204d8f96033a4f904dc0320dd80ee1ae882a0b088260b6a5e6002817603381360dba31e1b7a2d90b0cc76113878a2c380ad04de5e631d80ee1578f0673c83761ae803220a88260b6800a05d88fa19987be3e78b2233880ce0dba22a15f818616484c20348b0e64387821988e5e04d81260ac8e0e104815a5d6898e37983aa65b42b33b791c246d900e4578bee5d682b22d0823a0de96b50acc982830413700c882a31da22a2c3878273c8f9e3388126043c136383956e0439d7a1c29ea504ddd827ac870a79d410f0de956e742986a74040cf0aa82a220584f22e480cd002c13603b817609f84f202580320a8a5e6205810e8989cf20dd86ba18482da23692160aa81e206d874a188860623e85a63e782f633885922e289fa0ac8f961508d5200281260b083360b1847a0df87061c59f510dfdf1a1ce9f250cdc336799952e24c99310cdc33624c884264c43377ae9eb67899e02385885e36c84328de95250b0c2c26fd9c0a1c39bed0b0c2c271f873a71b42c31c1871672f400b0b091f60df83367349cd67299c3e71c8e1e1ce884a002437f7819ec678a9eda79a9ed27b58db22628e1a1fe433733882c611e9c5a04942c701697b25a342c326682c20b1895a5ee9cc90b1d90a7348e8a73342c37a99e0678a9e6a7b4884a21c42b3157981909fcc760dba22a06180aa130413703b882a00c40ef00c8c76208850603b810e04d868a8af827e05da48a158427f0dd80ee00c8822141810e04d9822979850a13b84d611b9cf20bd82022479ee62bb8b86236817691f88c213c809606681b6335836a15f8cba3df827e1d6a0c68579cce8759f92871870e284986109fc27e732a1da7d69ece7f0896621e427f3a2a1628729cd287ba0ca7b58a121c397b9066db7e6e28e8a6e141371ea88fa03f8b4d043c37673d80c22bd82aa0a88daa1ec97ed03bc032141837603b9cf60aa81762e484f103bc032135850631da17a02bc176061856100cca5a0aa82a22b08c7600c8a5a23b80ae0aa837600d82d6043a18e2e486ce1ae8b8a58b80ee1668f962e68cae3da8cd22c7843a63b40af296803231d88ee0aaa52600c8b2a296a5e631d855e04d88ee05d8a960dd82aa1b380ee58b84f292b9cf21ae8f7e3e286660a88f9e335836a06686b232e8eee0af8f2a1988d2623f85364f39dea09f86a20ac82c21c780ad0b0de921bd9e750acce8a297427f22b8f065d682c21fb82b2225827e5c28dde7a442b31598e8a840419b29682aa00c8b2a92b9cf23e2836a0dd8c7623b81762a58b8a13c8b921b380ee58b86ba23e8c163288b1e1878f5a1ed81b60df403331d9cf29798a5a0a282aa23b819a3df868e0cd80d205d80322a5855e92b962e0ac90fa0b142b373c819a3df8f8a9798a5a31d88ee0aa8f9e1a3833605d80322a5a4ae58b869a43e975a0ac82c25ea8e0e0eaa32d0acd75a0b0841a1fb894e445419b29682a20aa819a2b0428f0a387261c09fe9066cc768638a5a043837673c8f9e979828a0aa88ee06680361b3a5b258b80ee034848e2e682b2916830b33881250accb220ac830a1b5467b19e867e50d428f0a3a0050c2cf1237887f651b8abe80542b35d682c23c487ee0ac8c5e0c2a0fd123c48e0b1975a0b08f121fb946e2af8c5e80542c75bf96ee5bd9fba5bc419b0b18b020dd8a5a0aa819a0769cf23e78ce2293a0ee245869205d80322a5a5b228da072250a19d066c3523de819a89a4b0329682c607682aa31d9cf2) (ReplayFast.packedGroup 6 0x16c89fa152a1aa09fa4ba019407303a9eb6840807212684aa11d80f380ea1961bf9f4901cc0ea0349cb6840819602a9eb600f8072776806203ca23a055a09e0fca1aa35da176295965a01ea4262f281be0b3832d055c0d272d80ea7ad9dda0188196410901694d84560949dd903cdeb601c9dda01880d272d8e5e79882f640d815501cc0ea0349cb602a9eb600f807206aa19603c90360a0829a143813a29582250a0c0d272d80ea86182820f9ceae80e4283012860609240f306aa1960349cb603aa1028619eb68cd82f603c9f4a0a0a15e18c8eae80e804a09242f78d1a33603a9fb20a686fe8199f4906ace9e86141977ad99521ca9dda09e8455055e1027ad83d253383e685da1964a0872a2958561034e18603a9eb6034805a13aa03a88e86fe06a9f4a8408a920658d5235d8d7285da1aa05583e61ca9dda2f584bd055c09e7ad805a055904506ac4ea80ea18603a9eb61bf9f4a06a829715f9fb106ac47a012805a06a82f63d441ab176994e4178fee02797a103ac1aa80e80ea13a421740e858903add5606a80ea72d9eb60a6a03a085849e02685ce397858a40d903a8cd908e0a586867d2831280e841a24f856a857458b2ed83d2865982e85d45770fda10103ac1aa80e80ea13aceae86140eb06a8e5e03a84ea03a846e06aa03a7559eb63979f4a028829614dd05240e83d285d982e0c440eb06aa03a7559eb600f80ea7d280a211c8296414903a0f4a176292989205040eb06a8e5e03a831106add567ad803e6d89b6615d9cb601b857e7ec8d1e41da30e8f281aa86185361629f4a03aa4420fda196292a102358a17612a806a887453711b84da14d458b63d81af11fa5b286541ab15d9cb615f9fb27558d1e3a7a19614390768f2a30e012806e7ad803e6d89b661ae81aa3709a5a9108a3e2998a560c5a176152928210941ab7558e5e00f9b626d99f4a19898f611da10206b94e606a902644045770349d560129cb60849d56026857616285c1179c83e8c745c300f857e7ec974e2b38ad22e3a185162cf9e026803e338800a4d0857e7ec814e1798d1e41f900206c83720e885f515ddd561eb803e026857e7ec974e2b38ad2436a185158d3a6776454729581a914dd8f67d245333a8a19513ac4ea0c4452f27e8e09138c4a61eb4487121809e1708d2112fe1024a0a2e265443570da835503fc0fe24d44a70128fb9118c5ae0a980363f541ef07b8461078c952078448f7a29f2e11fa119118d1ba11894ca6fc446312b927d116c6c24bd445701b81522c4443b80c95b280f4413012800a08384690fbc9262488a250f2cc0a924437f05d85b62d1434f6c8913e6c68e8a6c9433f3c88f2611443370cd8ec612943378608eba80c431380ea1963a8a1a50b1c0be96b42c33e08cb90acc27a7e6427f1cf87427ad413766881363ae8e96876413704da1d5095ccda5de41ef46e84aa12f41e372496966fc41cf00e9e8236a8c8504dcea287941271c886e1046c2726889521043e00e8058a1271340ff03f9db21cd9e7103fc70a1c19d7d035ccd622740cf0d38a9a5fe40cb1a78c85025c91e221403372d8e8e72e402b76d802a3e7803273c874d00cddb600a803202583b651e40973e787e60954033665802b3e78fa676d802a3778cfe65c402b3e9909a6018fa600c998a76d8f9e73c956a33f802a65c8f0615140338b39db500acfa676d8f9e73c956a33f8ab665c828a03790a1002c03e0dd80ca0aa81760a8804e2e4803273c80963e2914e205802a163836a002869a2e280d60338915035c77a03da17a07b8919002c0ca0da8096339837631d82aa00281760a8804e2e49cf23e2914e92080320c488163e08f9e3358ce27b98a764608cba2ea84621b68da2370882a1d280d61239e820738a1650d40d7305852e6c49a6a6cb9a9a35b986d032c02a05d8c76335836e15d81860d2990e013409700a8c763358186025836e15d990e13040970328032002818600a817673c83760a884f22e4810e3df8096033885224540cf20080fe24740970dd84f22e480960a682a221883129798c76335874a20887821de81e21578c3603380d6328a11e0fb84e1043c03231d887689a8f962528639032c0320028186979802a05d8c760dd816e04d89a60a888160c484f22e482c629da26a3e5869a18e402b00ca3e2046833620882da05d8c760dd8cd600a866e2c3a22a0aa82a213c8b9230d8baa118845616395d2485402b00ca3e2046833620882da032a5e600287be31d9cf23e783762c88cd6338833e061836e480832a09f8caa0d284c28ba8b4204980d20fda5b26438f06443802a8c7865e0438e5e0ac972e19e89710acc2c20ea8e0e0ac433717a8f720cd433f14d8376046800a032818605d84f22e480320a8a5e6205a3e273c8f9e33888220b0837e04981b607889320cf41e32088816443855e606802a2e281e25f0437f3388f7289a81d68d9855e11688c645995c1032c11a979a3e205d800a00c8c760dd8cd6020816e04d82a2)) (q (ReplayFast.packedGroup 6 0x587899e62d42f762791ea58542db27d8aa23a296e10b2c04a33f8282340917a338987a0b285a22df8a4e61c8a0261d42cb0128cfe1e9800a541917a61e82823408b224f580de41b98710b1c04a88c412f04b82810a5c04a0588882274428705d8a190a0c03e51282820a199b10a0c04a002957e0a0803e17742870f08283012997109fc1862b0426780c9c52283a02d094c0627c384a278040cb0328949092c76e57b846508bc04a17c42270d18399085c4c20a141bf14681b318b829906bde8a821870683d41ab31a8461065c3460db8b0605cc07e1b841630129db5053c01214fa1a104ec23e1b841335cb8d0a57041070028fb903cd02e17585a9020c61e2204077321861a40b406716f9f0d018d4ee80d84727ac405b13ca201004c012869805a01d8636187829a020864a1388ce2018803e028a1ae3ed943601980eb51e89864dc40a3012802901dc06200f80721388926002805a0188012869803e6d89b6601d97fe22082421ea83467b9817601fa29a90e94461a986e290095e20bf407700f80621388926002934201d83a24dc4077004a1a622084e2018803e6d89b660d1a29a39e9ee636da1963779449016c062857803e01680730129435016c926016406705d86e1016c03e24f893a80ea10201986ba11b850a14184d613ba19672d9f4a7ad8dae027805a5338d6240d986e8cd88be10a406724fa03a018801286985a618886161829d567d29fb20de80a205381b23ff8ffa8f2a37245f853a34488b210c4063018a03a0198072018a03a004a1a62be80761ea85ca08a864a0c39cb501dc072004a1a62be806280e803e05497de08a9cb501cc062102a039019c21e755406301280627d28012869806672d807286182227558076164862200f80aa36a86ba141a1020658b6e865a1860889d5601b803e2dc8eca86b80ea907837662240eb7b98fb901dc62209240731649eb6004a1a60529fb200f8072755807603a8142624a17606b83cd03aca62292a196105a17501ddeb611b85067828a7e84090364a0872a0f49dda85d8a4a4e9407302a86222be8da9019c012869822e084a1868559d55018c01286992b272d80624e682127554063004a1a64ac86be72d4013004a18601983e5004c04a01c9cb6019a03a2c88062004803e08a80ea04180f201d93824e3893e0ec83be85793464d0a45a8d5983651b9f4a30f8cbe5f3848645b805601791f901dcb22019807201280ea01d80f30419cb680e822a00fa102106830650b93420c996520a293d651b91fe50c40eb01c9cb6019a03a08a804a00f80ea8408306002934103ac0660048e5e020816e0c440770048e5e13f831101cc0120198e5e01c85020c4407301c80aa0198e5e086831101cc06601c801280e803e01d9f4a134853101ddd567ec8e1e0188db284540731618011018c062019c592004406311b801280e806272d84ba86585862354063004808280e8062755846e397803e01982660509f4a122a1961618a6204ca1861bc93c1019c01211ba36e019a1020c8846e00f8012020985a80e80623979b626d99fb201ca1961229f4a02c91561b9857101cc066840831a776832211b803e0048082616a4ae86a80627559b626d98d8616c8d1e76a8e0641da17627e880d019c012020a03a018846e397803e6d89b6612d84b2120a19672d9f4a16182666968dc28a28a2e1968c7a0b68a3e1e88c35018c0120189cb6019859280e406711b84ba531a195018c01211b859280e81521158066018a195019c03e11b807695082ce02a813a31e9b626d984b6122a1027d2983615c902e0c589e25f7406353180137ad80ea01980120189cb602a846e6d89b66086a19611f84aa15d9f49018c4ae127847a03c4013018829a01980ea00f9b626d981620049f4a01c818617540731f28aee0b1815640b401305880ea01c9cb6004954101cc06280e80667ad80721ad4013018816203aa03a004a15e0a680666d89b660c38aee055401322b893e0049cb6115902e5504163018829a80e806603a9eb639785a618a86321539f4a857893e0049cb6115902e14d803e80e893e058801272d8db20128e5e05c82ca84081aa56b85120c441ab0eb839e233953e0029929058c04a1a1935a5029092233a3ca05c401308a8011055c1620e0886e13e4063055806272d806603a9eb6397803e012858a15f90364129fb2456875e7d280be1bf84ce0b1a1963588da61ab84d6174a1ae06a8dee3eea1020129cb62dd864e0c1950a55641ab054803e27e8a1285d808627186ca2e541577ad806272d806603a85a61849f4a65380730859051018c0ea02a8066018a1961438219018deb635880ea018a102065804a00f83ea40d80721ae84da7d2875e0a540d320f84f901cc6121819f4a1d79fb1018c04a01980ea7ad803e893850677680621ae86121819f4a7ec875e96c9036533a195019c0ea39780d272d807205585060199e61055c3e686140677ada24e776806200f9b626d9854685d8d7601b995a) (ReplayFast.packedGroup 6 0x28afe42f405f00f859a01181524a8805e741808616381ae0818f8a45341af2e88cde0d1836e0a98722043405f00f859a01181524a881ae6db858e017822a6868f8208b8346959810d08bc046081800a14d83c21344207091822d017c1ae163803e6db859a4a89e4e714a02e0f490424059b0279381523e28f82017836a78b8aee043405f810a02e0179d9a83c82fa1d0829d06bc03e166804606b828229c8d7a01181ae0a08a720818a6e2798dfd081c04631c8c7a2a38ef2134a03106bc26608d822a72b416b3a58e8a80d40eb29c82fe0a040bb3f189a501cc17601c800a3358ce20118c7233f9ee63e780ea1ea84fe0db832232a834a06181ae02e85d608097de1f0816a081850e7219dbe7cb822a0bea00a09685925cd8245081ccaa1a285161498ce62b193ce8ba41af1ea832213f800a06b82b6138811906bc36e0d28c7233e800a2928a6205a827e95580b21439f2e8449d3a087a00a15f85927e5848e0f39e8905ac00a0ad411b74e8212721410f0a68a1a0b040eb03a836a01f8c7233e8cfe7b9817601c800a33580468bd82b68e784e20438ce6164811a07286c21b883ea82e894a0a9817e3e58f6a05a83121068682851897d05ac1ae081816a0048e96841416b05a894e0b242078268e9682541af0a3a02105fcf7e0ec416b6ef884a7dd8e967e7411b3e7800a338832213a9f9683ba0f6821825a212839e0e6410f00284e28e782b633f8f9e7b98cd6043832213a81ae025410f05d81ca1b883ea18682860b0829903ac36a01f8cfe3e79ee605d80720028cd601198ea05a82b68e784fa32e8f6a3df87560328097338841214640730028cd60d48f7201c9ee610b817648083520ffa26a460a28d01cd202002807203a88320ffa26a2028fae02540eb0cb85c5025d2020d482b220c407305d920201f8f72335845a01c8b8a2bb8b4901cc00a1a9817648088b60a08f720d4804634083563f18f9e91f807243984e202580ea460816a89a83fe3de40eb05d920201f845a0d487220ad827a043857e3de409705d920201f845a22d83521908e0a2a787220ad827a3de857e63a820501cd2020a0828a05f84be2fca53e1789599011c11a0d4836e0a28046002934251e807220180a20f882820258fc651b8bf212f4097011811a00283520db80ea0f88cd6025a26a202858e3eb82b23de409705d83520db807e3dc83fe20c8f7a9548096116897a8e781550f8c04604680ea0028cd605d83520db8f727b983e289a83fe10bcf7a8e787310f8c58e460a28e3de40eb011811a33880a201c903e03a404751e842e04683e2011928d10bc11a0d4836e0f8a26a1638f7a09e827e05d807e40f845a07a91821ba40473e7811a28883520db828a011871a12e946e2d691fd0f8c17604683520f88832129a5150f8c11a0d4836e0ff83e21da807205884a64b8859a80943e304695d216384a64b843b34438b690aae3e2119a459046c3e201c947626483b24dc83e2058947601ca356076a45a1ea835a51b828a0a882aa5188456054804e030947a1fb91fe0468b222cd8dda8ca82810ecc3e251d83b201c43e3002934201c947a028880610b94060f8942207287aa90b9e8222b807e5dc85767b987220a093ee0a98dde22588aa51b457790b9e824f2946201c977206381ca22b800a4d0947a20180a212f8c8e44e90f215d896110bc58210b458b7b98281160c072508857722593ed10bc0721d2800a4d083e250881ca1ea83ea01f8176252827a4fb82b610b4573278828115ac2ae31ba48a2d145631298019152d78245c454731c8281119c7aa05487da0fa4107119839e0f9404b0128105035c04a035453f0128a1514ec04a19e45370128811002c04a00245330128b79146c04a29340970128095144c04a2c9450f01293e10aec04a0ae450301287fd13fc04a1f1441f012841d08cc04a08c44eb01285e904cc04a04c417f012817d138c04a1a544db0128c7d0e1c04a0e1425b0128259134c04a17b44cf0128fcd12fc04a60144bb0129b9912cc04a6e944a30129b45127c04a20a449b01286b9121c04a61c4483012997511fc04a660447b012998911dc04a649447301295ad11ac04a5cb44670129565118c04a55a4433012992d10ac04a61744170129921102c04a20e43f301298810fbc04a24643eb01289110f9c04a59f43bf01296790e8c04a59d439b012964d0e2c04a5a04383012960d0dec04a524437701288350cbc04a2474327012890d0c8c04a245431b01299950c4c04a6214307012998d0bdc04a60742e701299910b2c04a64c42b7012882d011c04a21340332f881760ad402b00a803200f83ed00cc04a00a987e00f892100acce200c8046012802a293404700c87aa0a282c900cc04a8a78c0e33f8d02002917a011846a0d1838a1ea86a60a2a47e00c94fe544403335785820a089a20b98e4a00c9ce285fa2d62518bf100ccfa6255a2d600c404733f82823408b2245e8ce21688b7e01182f60c182da0a287660db4307))) (q (q (ReplayFast.packedGroup 6 0xfc03e073421b12b9909074c1d281142171a0853d070c25e2ce41bf27e89c106ac9fa271416b29e8281050ca6a0a0413f29b828104ac9ba0a041232918281047ca4a0a0411728a8281044c9b60a0410b26f8281041ca420a040d70448281033c11e0a0409327a8281022c9ee651407b2c6812212b878500cc2822e08045007c09200c89a6367816e8e1807a8d48c6a2b682b60078f02022813e03d8c9e0d983620b88ac9022c746156854e279a42a0b889ce5a9401f339803201e82b6022801e269a35231a8d9e2b687521d896a5007c01e12940bb32c836d022cc9a32780733e58043345836d007c01636789a68d4809201e803205ba38611b84ca0078cd60ad8c6a1d88aca0df401f33882b630a83ca3ce878228787520118f9e072809600780420e183b6225948d010c3aa0e7825900ce35200ca38637c89a6367875201080b900cc59201e89a6367801601c87520228f8e32689a62f9a35231a8ada8e185261118dce1128e7e00c82f1022e35236789a601c875231a85920058d168e185261128b4501cc9a68d48c6a01c8d168e1808a0a48b45022c01616480728e185262698d16024a35228a808a31a84a68ae80c62d1408b022852502de14225f8e963aea135022cdce0cf8c2230c8f7e03393ce110879e08540733678092164801601c8ce63e585423738526103407300589a68d48d9e3398c6a3e58c9a1508fbe1298be62e081760d0807101ec9a61e6a351005c01601e90d6044808a0a88ac1022c01601e90d6044859d005c07a00589c629483fa4bf8cfa1294017005963601e8ba200f808a365a2462f2890202d840a0ae8fc605880d62a084a61d4a14a4d58dc63a140b7045837d022c0163e6808a4a184a5022c0163e6803e02281422928fc6129408b2f380163e58c9a2e8817616d86b23cb80b601e82a611586e20a2803e08f963604589ca11782823e58cae3e68f9e0118ce23f18b8a2c797fe1a281be1ef81061788b09014c7761dc40175d18a32292807a09b881a08f96360058f8a345833e9038162014808a13887de7a89dc61cd8029022e40e0588c6a2e8866e1fc808a04a81c20ae87de84b9ea2771873608a8219022e40e11740533e2a40e206833e31a8ba210282b604a87f21174017005805231a81aa2f840530ad866e0358f1e05d82e1005cc6a2f88ba2014808a01180d60429056005973d042c4e2042868205a859a804416b2d88595042c3f21218b628489e8e83ea12a3568de260a408b04285ad014c80a31a8ba219b824204a81c20aea2c205880527a887521f7a12e854873a1fc816a022424319b8c6a2e880d61ac837d08fcce68d4823e8e1811634589a631a8b4508fd10a3e680bb02e84a5041c046090810508cc3b60e1422b05a8aad086c16a62941e32dd828103bc0ee8599ea61c5a0a105ec0a20254103155810105acb5a5d7415f08a8212749414f31e828104ed44e00a41032068299036c1e22aa909625d9c0102cc352223406f01b841e08c406f05e8231016c05a004406705782bd018c3da053405f29d8281014e2c2129401f164800700f80521618ce6004805a0179c5280d9f0e7de809e35583d636b8e1a8459d1e578806680a90f64209052417a3723fb9a4633c8006007883e217918e7fa8ee68c09d9a35789fa54d405f00f805233980120118eba08a9cb1016c16a80f8eba8664053147802d012c7ba13a402f00f804601284a2017805a00b83b60ea931a12994ae1ea807e3828c7296e817601c80521b09e8240f9b025af8a0900bc04a118803e011802e0ee846a0368f9e19f9c5206181760148385016c05a11a803e017801200b8061016c02e00f8046012805e00483b6018931a08187aa072807e05d86e208680531268076252402f00f806e011813a040800a00b805208b80aa02ca45a10090bd014c00a011806e12688fa42f82c6014811208b40530a08b960148dea860402f040800a011823e42fa45a8f882d20d1815211580aa13c805a00b876a127423f14e810201b823e08bc4c208b423f00281121648b96014a031040e37e02c810204e823e10286a108fe37e02c810208f813a011859209982521028245099e0360879d51094c4b61249f0d091e0fe801848a7ca413b012813a050422f0db822305d84f1086c33680d95e23a2a03d018c04619f821a19aa0363a28062191a03d086c046126859216e8612185821a3a29cba0849d59086dcb20849d51018ceba71484967c3405f017859a018866a06bc03e011406316692a2018803e8df814202c8102100813b2988a66839806e04e8cfa1174103839804601b813a0814063040800a017a45a4a8804642f853a6c19d1e018822290ca031018c0627939b02747a0367c3822212a81ae80c405f017859a4a8821a08f822d086c05e00f859a4a8822e14e9b02086824680d843a1918251091d95a31e98fa01b88663e0868e2b1422f15b889a0ce421b6c19b0279380aa086a03612a825206bc3f6801405f00f8046054805e08f80aa) (ReplayFast.packedGroup 6 0x58865202f85b62f88f8a816a1e23a8a1f1006c01e005810622b806602280720a6865a194817674180be16d8be23e2801901cc68a01e88ae06b95d201c80ee04c407302281ae09180160458b1e32b8cb21668071022c06622b807a06b801604780ba6418669019c01e06b801604180a606f81020a68d8e6419d06019824602281c333685420cf97fa0da8be106fc0a622b807a02ec68a18895d20e48131029c0a622b816202e81ae091868a01e88ae02190be03b820902ec01e0058122041829a196865205d9d0602f85b62f88f8a7e09fde3a89fd5029c8ae02e407b06b8016048811e007846e029916616e823e01e860a187813a26680bb21195d209d407b0058122047801e029916611b81ae08f85ba01e80ba181861a266813a211815f480827504ecb326f98b3e78d40bb00581ae01e811602e40ef07c8245029c0a6005811606b82ce185861201e80bb09180ba2c740a70058122047801e057801e00581060478116048807a029829e0ca40a723880da0c5846e0dd407b11b81ae0058122045811e041801e01e867e029823e03688e204e80ed029c07a06b801604580a6184861634582462c78cae1668f95029c0a601e846e0058122045811e041801e03688e28e781830c58375057c30204edb1a69a84ae68040a70ab807a11b81620058122047801e34586d212980a6092813901ec1620058122047801e1298079052c40a07b402b058801a7a8818200a40ef0c5a5a1005c01606b409732c834a2d9406b45391d9005c2520058d8e09881be3199121005c1ae0058d960218261005c016011c08606a40173198be2023826234b801608391f60a98ba200781c205d827e45e812627ca26a0028cd609d86ee011868a0c287560ad842201b80ed011c2420ae840a011806a4158905005c01e02181aa0988d9605d982e06b8c662f8917a3e782a6021800a00588762e68502252840a415809502ac0aa07f40e305788e5020cafa0914007001939a19a406b37980e271e9cb22129c45011c21e164821e0a1808272580467268e927238e8a724806a7279c826fc873a087866606b9a0a684982e722842640d90420b4a3464338ab22a98d1e229823a21688564028c91011c06a7279c826fc873a08781ae08a9c86187823e11b892e41090ce229883e0529c360b4884a2d89c6a7238046148878e0fa414b08781ae08a9c86187814a08f422b01a9c9e72080827259bf21ce821e06b822a08f846e24b904243388a62119c36052c14a28e852108adc82087860a1889c366f188466909935020c59a087406b087859a725806a724822a70d82323a28eb67269c8e01980826859a0e08dd2d209d40830879a167209a0e20f88462129c8671a8082129861e0fa8af233d879108cc06a7249c963ac9ca108ac57e087406b01a81621299ca101acd7e087806a1668f924978e363da8db6114406b01a823633881ae6859a0e3e78f8a3df9c9608a852e96e81e200281762a78cba0d18232096422b01a821e720846e13d9bf235a982a08a87366f6a39a345883e7229072228406b08d8d7e087806a55d852e36d8dc211b84f67269c1a15f9bf270d875e60b90360f49c8901ac23607881220b2806a0289ca101ac21e06b823e08d81227228d7e7208f8a21a921e7258d6624c9c86180861a10182c66fc907601aa3222ec89b10b2dc8a087846e13d868a1379bf22209c1a0f49c9a40d875e0a1c57e70d423706b9c8e2db8285087dc4e0b8821e72682363a59c9508dc23672382e20879c9a71381ae720867e1a0982e3399c8a6fc8d760b29c9e1ce982908ddc4e08d81ad0b8c2e271381ae08d9c8d0b8c2e233982f10b8dc9214a80da0b842f37139c923ae9c950b8dc4e06b82163a89c9a0b881ae1929906072800a08142d34128fd216695ce725414b052821d011c2d26f19bf270d821e60b8046722823e11b84de0f39c190b4e156087dc4e0b482f22c581ae0879bc62be9ced0bcc2d27208ce61619c36361806636d9a1668385424b481463e582768c7884a71a42e30879bc50b4dc4e7238ec67258ed67288f8a2c89c8e0b481ae71382f233982e10bcdc4e7279c826fc8d721ce867e1a098290b8cec672542d372381ae7279c824a99bf21ce8b62727859a7259c826fc814a70d95ce46988ea8c385a624b82cf11b823d0b2ce963aa9c963e29ca10b1dbc670d8d1e72641831c781810b0c3261338e8204d42b340f827509bc2d609b42a322d82750a7c2d60b3827d0a4c6323e58f220cf874639181560fb42871518cf9092cd2e349824909dc2ca09d83b606b4143050801605a42775558276002996509dc276555428305d8afd09dc1ae0f0841606b83c210a8ce214ca35611d81622d797ce45ba2861ea828a548843109bc09230d42670ab8c6e15a90c2448849e32d87e1097c16a82b813d083c20e131425308387d1091c20e2e341fb08381f907fc20e07f4243083827508fc20e12642030838201011c25e011415718c815508ac3a672041cf139849d)) (q (ReplayFast.packedGroup 6 0x224017002889600f801601b804a14184ee14284d67299ea68569f3e3588dae61b874a0ad404b2258592012403f225859a00481ca00188ae164800a8e781761ea8cd61a0806a028803e2d5805a0659dea3a280a615983b656940a71fa87ee569403f06181761b0834623d800a8e781ca141850a1e088f27e6803e029804603a81c633d8255016cf6a0168f7e82f9ec21bea10d029c54607880a5027c14e02740a715c8141027c12e0f1400f453800e3c984a61d440970a98125022cd423bf8b69021c3ae06b40830588482056830501ec3ae0ee837901dc0b209d406f20f806d01cc83e0aa406b20f81b5019c0f609d405b20f8755014cf7a09d404f3048275012c83e1cb40430d7827500cc82609d402f3dc8275006c35209d401720f83ed001c83e0fa40030078016047812200680320108006013800205d802e012829a021854e032820610d851e18984ea04d404b001868a006800205d8042005803208187aa01d808e252402f00680020018042005803200b868a7a6820500bc01e001804e00b80520068002010801600c8122047851e072820500bc61e18d8299000c04e0018016048811e007800200b827601491661878049014c61606c404b45985ba266860a211813900bc002005846e01380060108122047801e153829a1858149000c01e0138016048811e000802e266801a0108116041804a2e88ca69448f95012c46e07b8cd6108837500bc00200188ae00b8c1a3058baa3298caa0e381d60dba302012402f005811e048801a007800222b81ee11b80060108cd6045810600b854e21f80520dd402f16e916609d884615f8139000c46e006804e01080163358122045811e041801e000834e06080d9000c46e016804e0018016048860e17f80663298caa06680022228276211802d019c01a001860e007861211b804200580323358122045811e04180665b1818204640670078006021846e006805a010801600c81e23358116041818218380f23358066113806a130837e09f817e0c7817901ac362207406723684e9016c01600681068a7404f005801a0788cd6041801e741858e16681760169179001c01a010801600c81e2047801e05d80060138882136a39e01980721ea9202080806e01a407334585ca21d820201e806b75882127344067006817600581e23358122045811e041801e01a8072019832e0fb87920d48c123de4073286852a4b484220fa406b005801a0788882041a29e05d8032335811e007823e0858a1a0a69c6221d92d215e82123658f7e9448d360a49d21013c016041801a8a781760788cd6007804d001c016041801a8a781760788cd60078006013d18201a859a013406b7418ba24b4404f3f6804e016cba2043836a3e28be1001c016041801a8a7817600c81e23358122045811e007806a0a68006220834e251893202d81361088c120b0834613e400715b8006016406b005801a00c823e04180420788122045811e007806601a888201c83b6265407b22b88da01b407308086820ed83aa52794863238e6a44e9d666f49d0e7569086086893202785f901ac3b61df40671ea85ca345a26a3e583ea427892a90b4043002801900ad8661c4401b01e81ae010801a476a35642f401b01080160448ba206b81160478106019801a0ad87620918cda5cc8c361298f36039401b005804206b811e00781220918cda148812a0448ba20458106006834a0da84c217597f203182ee11293ce30d401b005804206b811e00781220918cda148817604a8ba20068116041802a2bb80be1758cba16d81f60b78fde334879e25a402b0058042047801e0418116019837e0db82ee34584e21298029019c2ae5818265010c7961299551006c01e01a808600581220068042047862a147863201e81ae05990bd010c01a005811e048801e01a8066147862e01081ae04582462c78cae1e58d8e3658f95019c1ae09180420058086705a3ae3658116019a4462c7406706b807a00680861548636019406b010801601a810a1e5406b01e868a0068606180855201981ad010c01a15f8016048801e041811e06b807a0068556154811204a806a0918072025851e010407300581ae09181060068556154811201a811618a8b1e32c836e1638d16911406b0af824639c81c1006c1ae0058122047801e00682463368aea39c806a1a28ad60a6804e36380862e88542277406b00681ae0918e7239b8aea3368016041806a2e88112150833e78b8be101ac07a00781ae0068082013861e05d8086019c22642f404f7418299006c07a06b801a1a2804e03b90bd013c01604581ae00682462c78cb201e868a0138796010c04201a404f005811606b82462c78d8e365a445006c01a195801e021829a7418d8e0408016048811e04181760198ad610f84c201385b61148be23bda2021404067007829a741807a06b806a007829a06b8162005811e3e280e1006c01e06b8016041811e0a69d06048801a019863e147837e01e81e642f4067054829a) (ReplayFast.packedGroup 5 0x682d600d80260cc816e008960600c806608f855e1638875008c092053804e00982d60cc816e00a8cda024814e013826e08d81ce2bb8a05004c2220578222002809e0a09622025806a0048252029401305d926a499808601f804606ea032774969e07e8056753827e15f859a0268192068826a7ea8012008907e69140a705380ae025c09691687ce1ea4097027800a5ac408f0228c4202380a602580b21cf8bb9027c07206b400f002800d00fce6a0274017005803d02cc6aa12f40a70b684bd027c0fa12f409778e84bd023c9a212f408b33184bd021c68200f407f2d884bd01dc3b600f406b225803d016c7ee00f404b1f5803d011c03e012804606b858a0f083b6568404b0118572053804a04f80ce035822d012c04605385729789e7e050404700f804a06b8046076800a517404b00f84be06b80460028162020835a5ba83c25a8819e5ab404700f84be06b8b621a0808201d80461ea824e0ed8fc6016807e1c8827a54792da00fa16e8178896012405300f83c2545404712f803e06b808201d83462d881760db83c20ed806a01f88f6049809606a81f209e959253d89a2011a16e15f8896014407701d803e0ed84be00f94aa5228fa60678fc6528408306b83aa00f407700f83c20ea83b652940730f0803d011c4be26884be2d481ae0118676094a05d00fc03e021803e0dc807100fc0760e281ae00f82e60d683ba118407712f803e338800a01c831a11881ae1ea828a01f858a37780de428847a05d809500fc4be00f800a01d80821ea9e8201f81760c680a211884b225282a60c49ee211e408300f8ce201c407b151804d01dc03e338807212f817600f81ae1ea807e0c680a211f82f613686e243b81a219d80aa07f80c215180fa376804d01cc0a20e1403f06b82e612f82462d883ba01e807605884621299b9e01c803d01ec4be3308b6201d816201e85120eb83e6406a5e645c83a2457933a0e0407701d808a0208372023408b11f84be01d8b2e02283be023c07a06b408b06b9e8209184da0a5407712f816201d847e0228b2e979809e11e808e7a084a622084da06b823e085a079023c1620ef83e611c83825f38de21fd8549022c47e979847a06b84be2768a862d48cc631089a227f8ab901dc086020405f12f81ae2d8835a22082466e5803d013c16a000805d00fc3460db818605d88f60728cde00b82b2013803e01d406f053825d01ac3aa0ed8ae2588405b02381a9012c01a15f805100fc27a8888722))))) (q (ReplayFast.packedGroup 4 0x6185ca01181262eb97d5003c1ae01c8002568400b06b800a7a0a42e05d818e003830e07f80c20048dda0058dde01e401700095a5004c08600094fa00f958d003c00a061817686fa42e0ac9e821ea81ae0218cde00080462bd8aee0498bae09e81465478156003801608f400f01a81d23df8cf6810909e0a3400b06b808600084a60ac800a811806a014400b002804612982b20d1a42e07a81de2be836e237859a1298f923da81ae000805216d806a3ca83de018400b12982b20ba81ae01f8246002890a0a58072232400b06b807e8649b9e021a06e0d18cde0e589aa0548606034400302081ae027800a058807e0258012009803a0b5800e006814e024804e376801e000824656f835a5a896225ab81a6008401f053800a097813e45382ae007818a17980fd006c00e002801a076806a158400f00482d600e8026027800a0038252011801a01088ca017401b00282520118012009809e588969e5ba96a206a808d003c01200e8026025807e027800a0538092006806e04f914e0ab800e007818a8ec80fd006c0120248096053804e376809e0028162000824656f835a5a89622006828a5ab80230228c460168f122b98271006c00256f800a0918092053804e) (ReplayFast.packedGroup 2 0x807606b4003020800600094ad001c0a206181761b880060a887aa172800a06b8086000861a54e95a601282b6547806a801400700387aa172817600281ae000800605c818e00580aa07f80c20048dda01e8dde569401705d87aa05c802e)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z157:=zu 3 0 [1,19,35] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z275:=zu 5 1 [4,7,13] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z281:=zu 5 1 [4,13,21] (by decide)
  have Z284:=zu 5 1 [7,1,13] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z287:=zu 5 1 [7,13,21] (by decide)
  have Z290:=zu 5 1 [1,13,21] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z304:=zu 6 0 [7,4,38] (by decide)
  have Z305:=zu 6 0 [7,2,14] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z315:=zu 6 0 [4,14,38] (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z326:=zl 6 0 [4,2,14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z362:=zu 7 0 [6,15,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z376:=zl 7 0 [6,5,3,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z469:=zu 9 0 [8,25,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z729:=zu 14 0 [15,10,6] (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z800:=zl 15 0 [14,13,11,31,47] (by decide)
  have Z801:=zl 15 0 [14,13,7,31,47] (by decide)
  have Z803:=zl 15 0 [13,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z953:=zu 18 0 [22,26,2] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z972:=zu 18 1 [19,2,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1014:=zl 19 0 [18,23,27,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1057:=zu 20 0 [22,28,52] (by decide)
  have Z1062:=zu 20 0 [28,4,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1228:=zu 23 1 [22,21,19] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1260:=zu 24 0 [25,28,8] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1296:=zu 24 1 [26,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1331:=zl 25 0 [24,27,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1472:=zu 28 0 [29,24,12] (by decide)
  have Z1473:=zu 28 0 [29,24,60] (by decide)
  have Z1474:=zu 28 0 [29,20,12] (by decide)
  have Z1475:=zu 28 0 [29,20,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1505:=zu 28 1 [30,24,60] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1543:=zl 29 0 [28,31,21,13,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1593:=zl 30 0 [31,28,26,22,14] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1597:=zl 30 0 [31,26,22,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1644:=zu 31 0 [27,15,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1669:=zu 31 1 [27,23,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1748:=zu 33 0 [37,41,49] (by decide)
  have Z1749:=zu 33 0 [37,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1773:=zu 33 1 [35,49,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1944:=zu 37 0 [36,39,33] (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1954:=zu 37 0 [39,33,45] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1960:=zu 37 0 [33,45,53] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1968:=zl 37 0 [36,33,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2023:=zu 38 1 [39,36,34] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2034:=zu 38 1 [36,34,54] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2451:=zu 47 0 [45,63,15] (by decide)
  have Z2454:=zu 47 0 [43,63,15] (by decide)
  have Z2455:=zu 47 0 [39,63,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2478:=zu 47 1 [43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2790:=zu 54 0 [55,52,38] (by decide)
  have Z2793:=zu 54 0 [55,50,38] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2829:=zu 54 1 [52,38,22] (by decide)
  have Z2832:=zu 54 1 [50,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2950:=zu 57 0 [56,59,25] (by decide)
  have Z2961:=zu 57 0 [59,49,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3185:=zu 61 1 [60,63,57] (by decide)
  have Z3186:=zu 61 1 [60,63,53] (by decide)
  have Z3189:=zu 61 1 [60,57,53] (by decide)
  have Z3195:=zu 61 1 [63,57,53] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3264:=m.sepC 63 (by decide)
  have Z3281:=zu 63 0 [59,55,47] (by decide)
  have Z3282:=zu 63 0 [59,55,31] (by decide)
  have Z3283:=zu 63 0 [59,47,31] (by decide)
  have Z3284:=zu 63 0 [55,47,31] (by decide)
  have Z3287:=zl 63 0 [62,61,59,47,31] (by decide)
  have Z3306:=zu 63 1 [61,47,31] (by decide)
  have Z3315:=zl 63 1 [62,59,55,47,31] (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3335:=m.conC 9 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3382:=zb 6 0 (by decide)
  have Z3384:=zb 6 1 (by decide)
  have Z3385:=zb 6 2 (by decide)
  intro h16 h22 h56 h63 h70 h78 h81 h90 h94 h102 h120 h124 h126 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u6 := (R u70 (m.sepC 5 (by decide)) 70)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u110 := (R u126 (R u109 (R u78 (zu 45 1 [44,61,13] (by decide)) 78) 109) 126)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u62 := (R u126 (m.sepC 61 (by decide)) 126)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s32997 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 6 4 (by decide)),(zp false [23,24,63] [] 0 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨(R (R Z930 u81 81) u90 90),(R (zp true [7,26,59] [] 0 0 (by decide)) u124 124),(R (R Z930 u81 81) u90 90),(R (R Z930 u81 81) u90 90)⟩,⟨Z1431,(zp true [22,26,31] [] 0 0 (by decide)),Z1431,Z1431⟩,⟨bk107.1.2.2.2.2.2,(zp false [3,17,51] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩⟩,⟨⟨Z172,(zb 33 2 (by decide)),(R (zp false [27,29,53] [] 0 0 (by decide)) u94 94),Z172⟩,⟨Z1031,(R (zp true [11,25,28] [] 0 0 (by decide)) u90 90),Z1031,Z1031⟩,⟨Z1610,(R (R (R (zp true [26,37,62] [] 0 0 (by decide)) u63 63) u102 102) u127 127),Z1610,Z1610⟩,⟨(R (R Z2485 u80 80) u110 110),(zp false [6,9,17] [] 0 0 (by decide)),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩⟩,⟨⟨Z350,(zb 63 5 (by decide)),(zp false [39,51,53] [] 0 0 (by decide)),Z350⟩,⟨Z1176,(R (R (zp true [14,22,62] [] 0 0 (by decide)) u63 63) u127 127),Z1176,Z1176⟩,⟨Z1841,(zp false [3,23] [40] 1 0 (by decide)),Z1841,Z1841⟩,⟨(R Z2677 u120 120),(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z579,(R (R (zp true [41,62] [32] 0 0 (by decide)) u63 63) u127 127),Z579,Z579⟩,⟨Z1311,(R (R (R (zp true [19,25,62] [] 0 0 (by decide)) u63 63) u90 90) u127 127),Z1311,Z1311⟩,⟨Z2035,(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),Z2035,Z2035⟩,⟨Z2942,(zp false [18,20,51] [] 0 0 (by decide)),Z2942,Z2942⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(zb 17 3 (by decide)),(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),bk65.1.1.2.2.2.1⟩,⟨Z970,(zp true [7,35,47] [] 0 0 (by decide)),Z970,Z970⟩,⟨Z1467,(R (zp true [25,26,31] [] 0 0 (by decide)) u90 90),Z1467,Z1467⟩,⟨bk43.2.1.2.1.2.1,(zp false [3,20,39] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩⟩,⟨⟨Z192,(zb 41 1 (by decide)),(zp false [27,53,54] [] 0 0 (by decide)),Z192⟩,⟨(R Z1065 u22 22),(zp true [11,28,35] [] 0 0 (by decide)),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1636,(R (zp true [28,37,38] [] 0 0 (by decide)) u102 102),Z1636,Z1636⟩,⟨bk113.1.2.1.1.1,(zp false [6,27,51] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨(R u70 Z382 70),(zp true [11,35] [16] 0 0 (by decide)),(R u70 Z382 70),(R u70 Z382 70)⟩,⟨Z1192,(zp true [14,26,47] [] 0 0 (by decide)),Z1192,Z1192⟩,⟨Z1874,(zp false [6,30] [46] 0 1 (by decide)),Z1874,Z1874⟩,⟨bk113.2.1.2.2.2.2,(zp false [17,20,63] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (R (zp true [7,11,62] [] 0 0 (by decide)) u63 63) u127 127),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1327,(R (zp true [19,37,47] [] 0 0 (by decide)) u102 102),Z1327,Z1327⟩,⟨(R u56 Z2057 56),(zp false [24,30] [40] 1 0 (by decide)),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨Z3063,(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),Z3063,Z3063⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.2.2 70),(zb 20 5 (by decide)),(R (zp false [24,27,29] [] 0 0 (by decide)) u94 94),(R u70 bk65.1.2.1.2.2.2 70)⟩,⟨Z994,(R (zp true [11,14,21] [] 0 0 (by decide)) u22 22),Z994,Z994⟩,⟨(R Z1514 u94 94),(R (R (zp true [25,31,59] [] 0 0 (by decide)) u90 90) u124 124),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨bk45.1.2.2.2.2.2,(R (zp false [3,27,29] [] 0 0 (by decide)) u94 94),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩⟩,⟨⟨(R u78 (R u70 Z287 70) 78),(zb 48 0 (by decide)),(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),(R u78 (R u70 Z287 70) 78)⟩,⟨Z1125,(R (zp true [11,37,47] [] 0 0 (by decide)) u102 102),Z1125,Z1125⟩,⟨(R (R Z1675 u80 80) u94 94),(R (R (zp true [31,38,62] [] 0 0 (by decide)) u63 63) u127 127),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨bk113.1.2.1.2.2.2,(zp false [9,17,51] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(R (zp true [21,47] [32] 0 1 (by decide)) u22 22),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨(R u56 Z1221 56),(R (R (zp true [14,31,62] [] 0 0 (by decide)) u63 63) u127 127),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z1890,(zp false [17,30] [40] 1 0 (by decide)),Z1890,Z1890⟩,⟨(R (R Z2837 u120 120) u127 127),(zp false [17,24,63] [] 0 0 (by decide)),(R (R Z2837 u120 120) u127 127),(R (R Z2837 u120 120) u127 127)⟩⟩,⟨⟨Z764,(zp true [7,19,31] [] 0 0 (by decide)),Z764,Z764⟩,⟨Z1393,(R (R (R (zp true [21,25,59] [] 0 0 (by decide)) u22 22) u90 90) u124 124),Z1393,Z1393⟩,⟨Z2093,(zp false [30,51] [46] 0 1 (by decide)),Z2093,Z2093⟩,⟨(R u126 Z3186 126),(zp false [20,23,63] [] 0 0 (by decide)),(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 29 0 (by decide)),(zp false [24,30,51] [] 0 0 (by decide)),bk65.2.1.1.2.2.1⟩,⟨Z1014,(zp true [11,19,47] [] 0 0 (by decide)),Z1014,Z1014⟩,⟨Z1578,(R (R (R (zp true [25,47,62] [] 0 0 (by decide)) u63 63) u90 90) u127 127),Z1578,Z1578⟩,⟨bk45.2.2.1.1.1,(R (zp false [3,29,63] [] 0 0 (by decide)) u94 94),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩⟩,⟨⟨Z330,(zb 55 4 (by decide)),(zp false [30,33,51] [] 0 0 (by decide)),Z330⟩,⟨Z1155,(R (R (zp true [14,19,62] [] 0 0 (by decide)) u63 63) u127 127),Z1155,Z1155⟩,⟨(R Z1778 u102 102),(R (zp true [37,41,47] [] 0 0 (by decide)) u102 102),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨bk113.2.1.2.1.1,(zp false [9,27,57] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨bk43.1.1.1.1.1,(zp true [31,41] [32] 0 1 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1255,(R (zp true [19,21,31] [] 0 0 (by decide)) u22 22),Z1255,Z1255⟩,⟨(R Z1967 u6 6),(zp false [20,23] [40] 1 0 (by decide)),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u56 Z2855 56),(R (zp false [17,29,63] [] 0 0 (by decide)) u94 94),(R u56 Z2855 56),(R u56 Z2855 56)⟩⟩,⟨⟨(R u16 Z797 16),(zp true [7,22,38] [] 0 0 (by decide)),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1414,(R (R (zp true [21,37,47] [] 0 0 (by decide)) u22 22) u102 102),Z1414,Z1414⟩,⟨Z2178,(zp false [54,63] [46] 0 1 (by decide)),Z2178,Z2178⟩,⟨Z3320,(zp false [20,30,51] [] 0 0 (by decide)),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 8 0 (by decide)),(zp false [23,27,39] [] 0 0 (by decide)),bk1.1.1.2.1.2.2⟩,⟨(R (R Z934 u81 81) u90 90),(R (zp true [7,28,37] [] 0 0 (by decide)) u102 102),(R (R Z934 u81 81) u90 90),(R (R Z934 u81 81) u90 90)⟩,⟨Z1435,(zp true [22,31,38] [] 0 0 (by decide)),Z1435,Z1435⟩,⟨bk107.1.2.2.1.2.1,(zp false [3,18,20] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩⟩,⟨⟨Z176,(zb 35 0 (by decide)),(zp false [27,30,33] [] 0 0 (by decide)),Z176⟩,⟨Z1035,(R (zp true [11,25,41] [] 0 0 (by decide)) u90 90),Z1035,Z1035⟩,⟨(R Z1620 u127 127),(R (R (zp true [26,41,62] [] 0 0 (by decide)) u63 63) u127 127),(R Z1620 u127 127),(R Z1620 u127 127)⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨(R u16 Z358 16),(zp true [7,22] [32] 0 1 (by decide)),(zp false [39,54,57] [] 0 0 (by decide)),(R u16 Z358 16)⟩,⟨Z1180,(R (zp true [14,25,35] [] 0 0 (by decide)) u90 90),Z1180,Z1180⟩,⟨Z1853,(zp false [3,27] [46] 0 0 (by decide)),Z1853,Z1853⟩,⟨Z2681,(zp false [17,18,53] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨Z594,(R (R (R (zp true [59,62] [32] 0 1 (by decide)) u63 63) u124 124) u127 127),Z594,Z594⟩,⟨Z1315,(R (R (zp true [19,28,62] [] 0 0 (by decide)) u63 63) u127 127),Z1315,Z1315⟩,⟨Z2044,(zp false [23,33] [40] 1 0 (by decide)),Z2044,Z2044⟩,⟨Z2962,(zp false [18,23,51] [] 0 0 (by decide)),Z2962,Z2962⟩⟩⟩,⟨⟨⟨Z35,(zb 18 1 (by decide)),(zp false [23,30,54] [] 0 0 (by decide)),Z35⟩,⟨Z980,(R (zp true [7,37,47] [] 0 0 (by decide)) u102 102),Z980,Z980⟩,⟨Z1473,(R (zp true [25,26,47] [] 0 0 (by decide)) u90 90),Z1473,Z1473⟩,⟨bk43.2.1.2.2.2.2,(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.2 70),(zb 42 3 (by decide)),(zp false [27,57,63] [] 0 0 (by decide)),(R u70 bk65.2.2.1.2.1.2 70)⟩,⟨Z1071,(R (zp true [11,28,59] [] 0 0 (by decide)) u124 124),Z1071,Z1071⟩,⟨Z1640,(R (R (R (zp true [28,37,62] [] 0 0 (by decide)) u63 63) u102 102) u127 127),Z1640,Z1640⟩,⟨Z2522,(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),Z2522,Z2522⟩⟩,⟨⟨Z389,(zp true [11,47] [32] 0 1 (by decide)),Z389,Z389⟩,⟨Z1196,(zp true [14,28,35] [] 0 0 (by decide)),Z1196,Z1196⟩,⟨Z1878,(zp false [9,20] [40] 1 0 (by decide)),Z1878,Z1878⟩,⟨(R u126 Z2769 126),(zp false [17,23,30] [] 0 0 (by decide)),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(zp true [7,14,26] [] 0 0 (by decide)),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1362,(R (zp true [19,47,59] [] 0 0 (by decide)) u124 124),Z1362,Z1362⟩,⟨(R u56 Z2061 56),(zp false [27,51] [46] 0 1 (by decide)),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨Z3073,(R (zp false [18,29,57] [] 0 0 (by decide)) u94 94),Z3073,Z3073⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 23 2 (by decide)),(zp false [24,27,51] [] 0 0 (by decide)),bk65.1.2.1.1.2.1⟩,⟨Z998,(zp true [11,14,31] [] 0 0 (by decide)),Z998,Z998⟩,⟨Z1518,(R (R (R (zp true [25,35,62] [] 0 0 (by decide)) u63 63) u90 90) u127 127),Z1518,Z1518⟩,⟨(R u45 Z2312 45),(zp false [3,27,51] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z304,(zb 51 0 (by decide)),(R (zp false [29,39,63] [] 0 0 (by decide)) u94 94),Z304⟩,⟨(R u70 Z1133 70),(zp true [11,41,47] [] 0 0 (by decide)),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (R (zp true [31,47,62] [] 0 0 (by decide)) u63 63) u127 127),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.2.2.1.2.2,(zp false [9,20,33] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨Z475,(zp true [22,31] [32] 0 1 (by decide)),Z475,Z475⟩,⟨Z1232,(R (R (zp true [14,35,62] [] 0 0 (by decide)) u63 63) u127 127),Z1232,Z1232⟩,⟨bk109.1.1.2.2.2.2,(zp false [17,63] [46] 0 1 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R u56 Z2843 56),(zp false [17,27,51] [] 0 0 (by decide)),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R Z774 u80 80),(R (zp true [7,19,59] [] 0 0 (by decide)) u124 124),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1398,(R (R (zp true [21,26,59] [] 0 0 (by decide)) u22 22) u124 124),Z1398,Z1398⟩,⟨(R Z2100 u120 120),(zp false [33,63] [46] 0 1 (by decide)),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u126 (R (R Z3208 u94 94) u110 110) 126),(zp false [20,24,53] [] 0 0 (by decide)),(R u126 (R (R Z3208 u94 94) u110 110) 126),(R u126 (R (R Z3208 u94 94) u110 110) 126)⟩⟩⟩,⟨⟨⟨Z141,(zb 29 4 (by decide)),(zp false [24,30,63] [] 0 0 (by decide)),Z141⟩,⟨Z1019,(R (zp true [11,21,28] [] 0 0 (by decide)) u22 22),Z1019,Z1019⟩,⟨Z1586,(zp true [26,28,41] [] 0 0 (by decide)),Z1586,Z1586⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [3,30,54] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩⟩,⟨⟨Z335,(m.conC 2 (by decide)),(zp false [30,39,63] [] 0 0 (by decide)),Z335⟩,⟨Z1159,(R (zp true [14,21,31] [] 0 0 (by decide)) u22 22),Z1159,Z1159⟩,⟨(R Z1782 u102 102),(R (R (R (R (zp true [37,59,62] [] 0 0 (by decide)) u63 63) u102 102) u124 124) u127 127),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [9,29,39] [] 0 0 (by decide)) u94 94),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [35,37] [32] 0 1 (by decide)) u102 102),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1278,(zp true [19,22,31] [] 0 0 (by decide)),Z1278,Z1278⟩,⟨Z2006,(zp false [20,30] [40] 1 0 (by decide)),Z2006,Z2006⟩,⟨(R u56 Z2859 56),(zp false [17,30,53] [] 0 0 (by decide)),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [7,25,28] [] 0 0 (by decide)) u90 90),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1419,(R (R (R (zp true [21,38,62] [] 0 0 (by decide)) u22 22) u63 63) u127 127),Z1419,Z1419⟩,⟨Z2197,(zp false [3,6,54] [] 0 0 (by decide)),Z2197,Z2197⟩,⟨Z3328,(zp false [20,51,57] [] 0 0 (by decide)),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 11 4 (by decide)),(zp false [23,27,57] [] 0 0 (by decide)),(R u1 Z18 1)⟩,⟨Z957,(R (R (zp true [7,28,62] [] 0 0 (by decide)) u63 63) u127 127),Z957,Z957⟩,⟨Z1447,(R (R (zp true [22,35,62] [] 0 0 (by decide)) u63 63) u127 127),Z1447,Z1447⟩,⟨bk107.2.1.1.2.1.1,(zp false [3,18,30] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩⟩,⟨⟨Z184,(zb 37 0 (by decide)),(zp false [27,39,51] [] 0 0 (by decide)),Z184⟩,⟨Z1039,(zp true [11,26,31] [] 0 0 (by decide)),Z1039,Z1039⟩,⟨(R Z1624 u127 127),(R (zp true [28,31,37] [] 0 0 (by decide)) u102 102),(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨(R u49 Z2505 49),(zp false [6,23,54] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u16 Z362 16),(R (zp true [7,37] [32] 0 1 (by decide)) u102 102),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1184,(R (zp true [14,25,47] [] 0 0 (by decide)) u90 90),Z1184,Z1184⟩,⟨Z1862,(zp false [3,39] [46] 0 1 (by decide)),Z1862,Z1862⟩,⟨bk49.2.1.2.2.1,(zp false [17,20,24] [] 0 0 (by decide)),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨Z611,(R (zp true [7,11,25] [] 0 0 (by decide)) u90 90),Z611,Z611⟩,⟨Z1319,(zp true [19,31,41] [] 0 0 (by decide)),Z1319,Z1319⟩,⟨Z2049,(zp false [23,53] [40] 1 0 (by decide)),Z2049,Z2049⟩,⟨(R u126 Z2978 126),(zp false [18,24,39] [] 0 0 (by decide)),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 18 5 (by decide)),(zp false [23,33,63] [] 0 0 (by decide)),bk1.1.2.2.1.2.2⟩,⟨(R Z985 u81 81),(R (R (zp true [7,38,62] [] 0 0 (by decide)) u63 63) u127 127),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1503,(R (zp true [25,28,35] [] 0 0 (by decide)) u90 90),Z1503,Z1503⟩,⟨bk43.2.2.1.1.1,(zp false [3,23,54] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 44 3 (by decide)),(R (zp false [29,30,54] [] 0 0 (by decide)) u94 94),bk65.2.2.1.2.2.2⟩,⟨Z1082,(zp true [11,31,47] [] 0 0 (by decide)),Z1082,Z1082⟩,⟨Z1647,(R (zp true [28,47,59] [] 0 0 (by decide)) u124 124),Z1647,Z1647⟩,⟨bk49.1.2.1.2.1,(zp false [6,30,54] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨Z398,(zp true [14,31] [32] 0 1 (by decide)),Z398,Z398⟩,⟨Z1200,(R (zp true [14,28,59] [] 0 0 (by decide)) u124 124),Z1200,Z1200⟩,⟨Z1882,(zp false [17,18] [46] 0 1 (by decide)),Z1882,Z1882⟩,⟨(R u56 Z2790 56),(zp false [17,24,27] [] 0 0 (by decide)),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (zp true [7,14,37] [] 0 0 (by decide)) u102 102),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1382,(R (zp true [21,22,28] [] 0 0 (by decide)) u22 22),Z1382,Z1382⟩,⟨(R u56 Z2065 56),(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨Z3077,(zp false [18,39,51] [] 0 0 (by decide)),Z3077,Z3077⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 25 1 (by decide)),(R (zp false [24,29,30] [] 0 0 (by decide)) u94 94),bk1.2.1.1.2.1.2⟩,⟨Z1002,(zp true [11,14,41] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨(R (R (R Z1543 u14 14) u22 22) u62 62),(R (R (R (R (zp true [25,37,62] [] 0 0 (by decide)) u63 63) u90 90) u102 102) u127 127),(R (R (R Z1543 u14 14) u22 22) u62 62),(R (R (R Z1543 u14 14) u22 22) u62 62)⟩,⟨bk109.1.2.1.2.2.2,(zp false [3,27,63] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩⟩,⟨⟨Z310,(zb 53 0 (by decide)),(R (zp false [29,51,63] [] 0 0 (by decide)) u94 94),Z310⟩,⟨(R Z1143 u94 94),(R (R (zp true [11,47,62] [] 0 0 (by decide)) u63 63) u127 127),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1742,(R (R (zp true [35,37,59] [] 0 0 (by decide)) u102 102) u124 124),Z1742,Z1742⟩,⟨Z2575,(zp false [9,23,51] [] 0 0 (by decide)),Z2575,Z2575⟩⟩,⟨⟨(R u78 Z486 78),(R (zp true [25,35] [32] 0 1 (by decide)) u90 90),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1239,(zp true [14,41,47] [] 0 0 (by decide)),Z1239,Z1239⟩,⟨Z1944,(zp false [18,27] [46] 0 1 (by decide)),Z1944,Z1944⟩,⟨(R u56 Z2847 56),(zp false [17,27,63] [] 0 0 (by decide)),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u16 Z783 16),(R (zp true [7,21,38] [] 0 0 (by decide)) u22 22),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1404,(R (R (R (zp true [21,28,62] [] 0 0 (by decide)) u22 22) u63 63) u127 127),Z1404,Z1404⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [39,63] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨(R u56 Z3281 56),(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩⟩,⟨⟨⟨Z160,(zb 30 3 (by decide)),(zp false [24,51,57] [] 0 0 (by decide)),Z160⟩,⟨Z1023,(R (zp true [11,21,41] [] 0 0 (by decide)) u22 22),Z1023,Z1023⟩,⟨(R Z1597 u63 63),(R (zp true [26,31,59] [] 0 0 (by decide)) u124 124),(R Z1597 u63 63),(R Z1597 u63 63)⟩,⟨Z2435,(zp false [3,33,63] [] 0 0 (by decide)),Z2435,Z2435⟩⟩,⟨⟨Z342,(m.conC 8 (by decide)),(zp false [30,51,63] [] 0 0 (by decide)),Z342⟩,⟨Z1163,(R (zp true [14,21,41] [] 0 0 (by decide)) u22 22),Z1163,Z1163⟩,⟨bk107.1.1.2.1.2.2,(R (zp true [41,47,59] [] 0 0 (by decide)) u124 124),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨(R u56 Z2646 56),(R (zp false [9,29,63] [] 0 0 (by decide)) u94 94),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (zp true [37,38] [32] 0 1 (by decide)) u102 102),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R (R Z1301 u81 81) u90 90),(R (zp true [19,25,26] [] 0 0 (by decide)) u90 90),(R (R Z1301 u81 81) u90 90),(R (R Z1301 u81 81) u90 90)⟩,⟨Z2021,(zp false [20,53] [40] 1 0 (by decide)),Z2021,Z2021⟩,⟨(R u56 Z2866 56),(zp false [17,39,57] [] 0 0 (by decide)),(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨Z883,(R (zp true [7,25,41] [] 0 0 (by decide)) u90 90),Z883,Z883⟩,⟨Z1423,(R (R (R (zp true [21,47,62] [] 0 0 (by decide)) u22 22) u63 63) u127 127),Z1423,Z1423⟩,⟨(R Z2204 u110 110),(zp false [3,17,18] [] 0 0 (by decide)),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z3351,(zp false [20,57,63] [] 0 0 (by decide)),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 15 4 (by decide)),(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),bk65.1.1.1.1.2.2⟩,⟨Z962,(R (zp true [7,31,59] [] 0 0 (by decide)) u124 124),Z962,Z962⟩,⟨(R (R Z1463 u90 90) u124 124),(R (R (zp true [22,41,62] [] 0 0 (by decide)) u63 63) u127 127),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨bk107.2.1.1.2.1.2,(zp false [3,18,63] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩⟩,⟨⟨Z188,(zb 38 2 (by decide)),(zp false [27,51,53] [] 0 0 (by decide)),Z188⟩,⟨Z1057,(zp true [11,26,47] [] 0 0 (by decide)),Z1057,Z1057⟩,⟨(R u16 Z1628 16),(R (R (zp true [28,31,62] [] 0 0 (by decide)) u63 63) u127 127),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨bk113.1.1.1.1.2.2,(zp false [6,24,39] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨Z372,(R (zp true [7,59] [32] 0 1 (by decide)) u124 124),Z372,Z372⟩,⟨Z1188,(zp true [14,26,31] [] 0 0 (by decide)),Z1188,Z1188⟩,⟨Z1867,(zp false [6,18] [46] 0 1 (by decide)),Z1867,Z1867⟩,⟨bk113.2.2.1.1.1,(zp false [17,20,39] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z615,(R (zp true [7,11,37] [] 0 0 (by decide)) u102 102),Z615,Z615⟩,⟨Z1323,(R (zp true [19,35,37] [] 0 0 (by decide)) u102 102),Z1323,Z1323⟩,⟨Z2053,(zp false [23,63] [46] 0 1 (by decide)),Z2053,Z2053⟩,⟨bk43.2.2.2.1.2.1,(zp false [18,27,39] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 20 1 (by decide)),(zp false [23,51,57] [] 0 0 (by decide)),bk65.1.2.1.2.2.1⟩,⟨Z990,(R (zp true [7,47,59] [] 0 0 (by decide)) u124 124),Z990,Z990⟩,⟨Z1507,(R (R (zp true [25,31,37] [] 0 0 (by decide)) u90 90) u102 102),Z1507,Z1507⟩,⟨bk107.2.1.2.2.2.1,(zp false [3,24,30] [] 0 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩⟩,⟨⟨(R u70 Z276 70),(zb 47 2 (by decide)),(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),(R u70 Z276 70)⟩,⟨(R Z1091 u81 81),(zp true [11,35,41] [] 0 0 (by decide)),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1669,(R (R (zp true [31,35,62] [] 0 0 (by decide)) u63 63) u127 127),Z1669,Z1669⟩,⟨bk49.1.2.2.2.2.1,(zp false [9,17,27] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨Z429,(R (R (zp true [14,62] [32] 0 1 (by decide)) u63 63) u127 127),Z429,Z429⟩,⟨(R u56 Z1210 56),(zp true [14,31,38] [] 0 0 (by decide)),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1886,(zp false [17,24] [40] 1 0 (by decide)),Z1886,Z1886⟩,⟨Z2832,(zp false [17,24,39] [] 0 0 (by decide)),Z2832,Z2832⟩⟩,⟨⟨Z724,(R (R (zp true [7,14,62] [] 0 0 (by decide)) u63 63) u127 127),Z724,Z724⟩,⟨Z1389,(R (R (zp true [21,25,28] [] 0 0 (by decide)) u22 22) u90 90),Z1389,Z1389⟩,⟨(R u56 Z2069 56),(R (zp false [29,63] [40] 1 0 (by decide)) u94 94),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u126 bk109.2.2.1.2.2.2 126),(zp false [18,53,57] [] 0 0 (by decide)),(R u126 bk109.2.2.1.2.2.2 126),(R u126 bk109.2.2.1.2.2.2 126)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 26 5 (by decide)),(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),bk65.2.1.2.1.1⟩,⟨Z1006,(R (zp true [11,19,25] [] 0 0 (by decide)) u90 90),Z1006,Z1006⟩,⟨Z1573,(R (zp true [25,41,47] [] 0 0 (by decide)) u90 90),Z1573,Z1573⟩,⟨bk109.1.2.1.1.2,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩⟩,⟨⟨Z321,(zb 55 1 (by decide)),(R (zp false [29,54,57] [] 0 0 (by decide)) u94 94),Z321⟩,⟨Z1151,(zp true [14,19,35] [] 0 0 (by decide)),Z1151,Z1151⟩,⟨Z1755,(R (R (zp true [35,47,62] [] 0 0 (by decide)) u63 63) u127 127),Z1755,Z1755⟩,⟨bk49.2.1.1.1.2.1,(zp false [9,24,39] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z500,(zp true [26,41] [32] 0 1 (by decide)),Z500,Z500⟩,⟨(R Z1250 u120 120),(R (R (zp true [14,47,62] [] 0 0 (by decide)) u63 63) u127 127),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z1960,(zp false [18,39] [46] 0 1 (by decide)),Z1960,Z1960⟩,⟨(R u56 Z2851 56),(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨(R u16 Z787 16),(R (zp true [7,22,25] [] 0 0 (by decide)) u90 90),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1410,(R (R (zp true [21,35,59] [] 0 0 (by decide)) u22 22) u124 124),Z1410,Z1410⟩,⟨Z2155,(zp false [51,63] [40] 0 0 (by decide)),Z2155,Z2155⟩,⟨(R (R Z3287 u62 62) u63 63),(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),(R (R Z3287 u62 62) u63 63),(R (R Z3287 u62 62) u63 63)⟩⟩⟩,⟨⟨⟨Z164,(zb 31 5 (by decide)),(zp false [24,57,63] [] 0 0 (by decide)),Z164⟩,⟨Z1027,(zp true [11,22,38] [] 0 0 (by decide)),Z1027,Z1027⟩,⟨Z1603,(R (zp true [26,35,59] [] 0 0 (by decide)) u124 124),Z1603,Z1603⟩,⟨Z2456,(zp false [3,39,57] [] 0 0 (by decide)),Z2456,Z2456⟩⟩,⟨⟨Z346,(m.conC 0 (by decide)),(zp false [30,54,63] [] 0 0 (by decide)),Z346⟩,⟨Z1167,(zp true [14,22,26] [] 0 0 (by decide)),Z1167,Z1167⟩,⟨bk107.1.1.2.2.2.1,(zp false [3,17] [40] 1 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨Z2664,(zp false [9,51,63] [] 0 0 (by decide)),Z2664,Z2664⟩⟩,⟨⟨Z559,(R (R (R (zp true [37,62] [32] 0 1 (by decide)) u63 63) u102 102) u127 127),Z559,Z559⟩,⟨(R Z1306 u81 81),(R (R (zp true [19,25,37] [] 0 0 (by decide)) u90 90) u102 102),(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨Z2028,(zp false [20,63] [46] 0 1 (by decide)),Z2028,Z2028⟩,⟨bk113.2.2.2.2.1.1,(zp false [17,53,57] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨Z907,(zp true [7,26,35] [] 0 0 (by decide)),Z907,Z907⟩,⟨Z1427,(R (zp true [22,25,31] [] 0 0 (by decide)) u90 90),Z1427,Z1427⟩,⟨bk43.1.2.1.2.2.2,(zp false [3,17,27] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z3359,(zp false [23,24,33] [] 0 0 (by decide)),Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 7 1 (by decide)),(R (zp false [23,27,29] [] 0 0 (by decide)) u94 94),bk1.1.1.1.2.1⟩,⟨(R (R Z931 u81 81) u90 90),(R (R (zp true [7,26,62] [] 0 0 (by decide)) u63 63) u127 127),(R (R Z931 u81 81) u90 90),(R (R Z931 u81 81) u90 90)⟩,⟨Z1432,(R (R (zp true [22,26,62] [] 0 0 (by decide)) u63 63) u127 127),Z1432,Z1432⟩,⟨bk107.1.2.2.2.1.2,(zp false [3,17,54] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩⟩,⟨⟨Z173,(zb 33 4 (by decide)),(R (zp false [27,29,54] [] 0 0 (by decide)) u94 94),Z173⟩,⟨Z1032,(R (zp true [11,25,31] [] 0 0 (by decide)) u90 90),Z1032,Z1032⟩,⟨Z1612,(R (R (zp true [26,38,62] [] 0 0 (by decide)) u63 63) u127 127),Z1612,Z1612⟩,⟨(R Z2486 u80 80),(zp false [6,17,24] [] 0 0 (by decide)),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z351,(zp true [7,11] [32] 0 1 (by decide)),(zp false [39,51,54] [] 0 0 (by decide)),Z351⟩,⟨Z1177,(R (zp true [14,25,26] [] 0 0 (by decide)) u90 90),Z1177,Z1177⟩,⟨Z1847,(zp false [3,23] [46] 0 1 (by decide)),Z1847,Z1847⟩,⟨(R Z2678 u124 124),(zp false [17,18,30] [] 0 0 (by decide)),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u16 Z582 16),(R (R (zp true [41,62] [32] 0 1 (by decide)) u63 63) u127 127),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1312,(R (R (zp true [19,26,62] [] 0 0 (by decide)) u63 63) u127 127),Z1312,Z1312⟩,⟨Z2038,(R (zp false [23,29] [46] 0 1 (by decide)) u94 94),Z2038,Z2038⟩,⟨Z2946,(zp false [18,23,24] [] 0 0 (by decide)),Z2946,Z2946⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 17 4 (by decide)),(R (zp false [23,29,63] [] 0 0 (by decide)) u94 94),bk65.1.1.2.2.1.2⟩,⟨Z971,(R (zp true [7,35,59] [] 0 0 (by decide)) u124 124),Z971,Z971⟩,⟨Z1468,(R (zp true [25,26,35] [] 0 0 (by decide)) u90 90),Z1468,Z1468⟩,⟨bk43.2.1.2.2.1.1,(zp false [3,20,51] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩⟩,⟨⟨Z193,(zb 41 3 (by decide)),(zp false [27,53,57] [] 0 0 (by decide)),Z193⟩,⟨(R Z1067 u22 22),(R (zp true [11,28,37] [] 0 0 (by decide)) u102 102),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R u16 Z1637 16),(R (zp true [28,37,41] [] 0 0 (by decide)) u102 102),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨bk113.1.1.2.2.2.2,(zp false [6,27,57] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨(R u70 Z383 70),(zp true [11,35] [32] 0 0 (by decide)),(R u70 Z383 70),(R u70 Z383 70)⟩,⟨Z1193,(R (zp true [14,26,59] [] 0 0 (by decide)) u124 124),Z1193,Z1193⟩,⟨Z1875,(zp false [6,54] [46] 0 1 (by decide)),Z1875,Z1875⟩,⟨bk113.2.1.2.2.2.1,(zp false [17,23,24] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(zp true [7,14,19] [] 0 0 (by decide)),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1331,(R (R (R (zp true [19,37,62] [] 0 0 (by decide)) u63 63) u102 102) u127 127),Z1331,Z1331⟩,⟨Z2058,(zp false [24,63] [40] 0 0 (by decide)),Z2058,Z2058⟩,⟨Z3065,(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),Z3065,Z3065⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.1 70),(zb 22 5 (by decide)),(zp false [24,27,30] [] 0 0 (by decide)),(R u70 bk65.1.2.2.1.1 70)⟩,⟨Z995,(zp true [11,14,22] [] 0 0 (by decide)),Z995,Z995⟩,⟨(R Z1515 u94 94),(R (R (R (zp true [25,31,62] [] 0 0 (by decide)) u63 63) u90 90) u127 127),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨bk45.1.2.2.2.1,(zp false [3,27,30] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(zb 48 2 (by decide)),(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),(R u78 (R u70 Z290 70) 78)⟩,⟨(R u70 Z1127 70),(R (R (zp true [11,37,59] [] 0 0 (by decide)) u102 102) u124 124),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R (R Z1677 u80 80) u94 94),(R (zp true [31,41,59] [] 0 0 (by decide)) u124 124),(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨bk113.1.2.1.2.2.1,(zp false [9,17,57] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨Z455,(R (R (zp true [21,59] [32] 0 1 (by decide)) u22 22) u124 124),Z455,Z455⟩,⟨(R Z1222 u22 22),(R (zp true [14,35,37] [] 0 0 (by decide)) u102 102),(R Z1222 u22 22),(R Z1222 u22 22)⟩,⟨bk45.1.1.2.2.1,(zp false [17,30] [46] 0 1 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R (R Z2838 u120 120) u127 127),(R (zp false [17,27,29] [] 0 0 (by decide)) u94 94),(R (R Z2838 u120 120) u127 127),(R (R Z2838 u120 120) u127 127)⟩⟩,⟨⟨Z767,(zp true [7,19,35] [] 0 0 (by decide)),Z767,Z767⟩,⟨Z1394,(R (R (R (R (zp true [21,25,62] [] 0 0 (by decide)) u22 22) u63 63) u90 90) u127 127),Z1394,Z1394⟩,⟨(R (R Z2096 u102 102) u120 120),(zp false [30,53] [40] 1 0 (by decide)),(R (R Z2096 u102 102) u120 120),(R (R Z2096 u102 102) u120 120)⟩,⟨(R u126 Z3189 126),(zp false [20,24,27] [] 0 0 (by decide)),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 29 1 (by decide)),(zp false [24,30,53] [] 0 0 (by decide)),bk65.2.1.1.1.2.1⟩,⟨Z1016,(R (zp true [11,19,59] [] 0 0 (by decide)) u124 124),Z1016,Z1016⟩,⟨Z1580,(R (R (R (R (zp true [25,59,62] [] 0 0 (by decide)) u63 63) u90 90) u124 124) u127 127),Z1580,Z1580⟩,⟨bk45.2.1.2.2.1,(zp false [3,30,39] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩⟩,⟨⟨Z331,(zb 57 1 (by decide)),(zp false [30,33,53] [] 0 0 (by decide)),Z331⟩,⟨Z1156,(R (zp true [14,21,22] [] 0 0 (by decide)) u22 22),Z1156,Z1156⟩,⟨(R Z1779 u102 102),(R (R (R (zp true [37,41,62] [] 0 0 (by decide)) u63 63) u102 102) u127 127),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨bk113.2.1.1.2.2.1,(zp false [9,27,63] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [31,47] [32] 0 1 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1258,(R (R (zp true [19,21,59] [] 0 0 (by decide)) u22 22) u124 124),Z1258,Z1258⟩,⟨(R Z1968 u6 6),(zp false [20,24] [40] 1 0 (by decide)),(R Z1968 u6 6),(R Z1968 u6 6)⟩,⟨(R u56 Z2856 56),(zp false [17,30,33] [] 0 0 (by decide)),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u16 (R Z800 u14 14) 16),(zp true [7,22,47] [] 0 0 (by decide)),(R u16 (R Z800 u14 14) 16),(R u16 (R Z800 u14 14) 16)⟩,⟨Z1415,(R (R (R (zp true [21,37,59] [] 0 0 (by decide)) u22 22) u102 102) u124 124),Z1415,Z1415⟩,⟨Z2179,(zp false [3,6,27] [] 0 0 (by decide)),Z2179,Z2179⟩,⟨Z3322,(zp false [20,30,53] [] 0 0 (by decide)),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.1,(zb 9 3 (by decide)),(zp false [23,27,51] [] 0 0 (by decide)),bk1.1.1.2.1.1⟩,⟨Z936,(zp true [7,28,41] [] 0 0 (by decide)),Z936,Z936⟩,⟨Z1439,(zp true [22,31,47] [] 0 0 (by decide)),Z1439,Z1439⟩,⟨bk107.1.2.2.1.2.2,(zp false [3,18,23] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩⟩,⟨⟨Z177,(zb 35 1 (by decide)),(zp false [27,30,39] [] 0 0 (by decide)),Z177⟩,⟨Z1036,(R (zp true [11,25,47] [] 0 0 (by decide)) u90 90),Z1036,Z1036⟩,⟨(R Z1621 u127 127),(R (zp true [26,47,59] [] 0 0 (by decide)) u124 124),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨bk49.1.1.2.1.2.2,(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩⟩,⟨⟨Z359,(R (zp true [7,25] [32] 0 1 (by decide)) u90 90),(zp false [39,54,63] [] 0 0 (by decide)),Z359⟩,⟨Z1181,(R (R (zp true [14,25,37] [] 0 0 (by decide)) u90 90) u102 102),Z1181,Z1181⟩,⟨Z1856,(zp false [3,27] [46] 0 1 (by decide)),Z1856,Z1856⟩,⟨bk49.2.2.1.1.2.2,(zp false [17,18,54] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z599,(zp true [7,11,14] [] 0 0 (by decide)),Z599,Z599⟩,⟨Z1316,(zp true [19,31,35] [] 0 0 (by decide)),Z1316,Z1316⟩,⟨Z2046,(zp false [23,33] [46] 0 1 (by decide)),Z2046,Z2046⟩,⟨(R Z2968 u62 62),(zp false [18,24,27] [] 0 0 (by decide)),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 18 2 (by decide)),(zp false [23,30,57] [] 0 0 (by decide)),bk1.1.2.1.2.2.1⟩,⟨Z982,(R (R (zp true [7,37,59] [] 0 0 (by decide)) u102 102) u124 124),Z982,Z982⟩,⟨Z1474,(R (R (zp true [25,26,59] [] 0 0 (by decide)) u90 90) u124 124),Z1474,Z1474⟩,⟨bk43.2.1.2.2.1.2,(zp false [3,23,30] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.1 70),(zb 42 4 (by decide)),(R (zp false [29,30,39] [] 0 0 (by decide)) u94 94),(R u70 bk65.2.2.1.1.2.1 70)⟩,⟨Z1072,(R (R (zp true [11,28,62] [] 0 0 (by decide)) u63 63) u127 127),Z1072,Z1072⟩,⟨(R u16 Z1641 16),(zp true [28,41,47] [] 0 0 (by decide)),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨(R u70 Z391 70),(R (zp true [11,59] [32] 0 1 (by decide)) u124 124),(R u70 Z391 70),(R u70 Z391 70)⟩,⟨Z1197,(R (zp true [14,28,37] [] 0 0 (by decide)) u102 102),Z1197,Z1197⟩,⟨Z1879,(zp false [9,24] [40] 1 0 (by decide)),Z1879,Z1879⟩,⟨(R u126 Z2778 126),(zp false [17,23,51] [] 0 0 (by decide)),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨bk109.1.1.1.2.1,(zp true [7,14,28] [] 0 0 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1365,(R (R (zp true [19,47,62] [] 0 0 (by decide)) u63 63) u127 127),Z1365,Z1365⟩,⟨Z2062,(R (zp false [29,30] [46] 0 1 (by decide)) u94 94),Z2062,Z2062⟩,⟨Z3074,(R (zp false [18,29,63] [] 0 0 (by decide)) u94 94),Z3074,Z3074⟩⟩⟩,⟨⟨⟨Z88,(zb 24 0 (by decide)),(zp false [24,27,53] [] 0 0 (by decide)),Z88⟩,⟨Z999,(zp true [11,14,35] [] 0 0 (by decide)),Z999,Z999⟩,⟨Z1520,(R (R (zp true [25,37,38] [] 0 0 (by decide)) u90 90) u102 102),Z1520,Z1520⟩,⟨bk109.2.1.1.2.1,(zp false [3,27,53] [] 0 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩⟩,⟨⟨Z305,(zb 51 1 (by decide)),(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),Z305⟩,⟨Z1134,(R (zp true [11,41,59] [] 0 0 (by decide)) u124 124),Z1134,Z1134⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (R (R (zp true [31,59,62] [] 0 0 (by decide)) u63 63) u124 124) u127 127),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.2.1.1.1.1,(zp false [9,23,24] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨(R Z480 u14 14),(R (R (zp true [22,62] [32] 0 1 (by decide)) u63 63) u127 127),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1233,(R (R (zp true [14,37,59] [] 0 0 (by decide)) u102 102) u124 124),Z1233,Z1233⟩,⟨bk109.1.1.2.2.2.1,(zp false [18,20] [40] 1 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R u56 Z2844 56),(zp false [17,27,53] [] 0 0 (by decide)),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R Z775 u80 80),(R (R (zp true [7,19,62] [] 0 0 (by decide)) u63 63) u127 127),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1399,(R (R (R (zp true [21,26,62] [] 0 0 (by decide)) u22 22) u63 63) u127 127),Z1399,Z1399⟩,⟨(R (R Z2101 u102 102) u120 120),(zp false [39,54] [40] 1 0 (by decide)),(R (R Z2101 u102 102) u120 120),(R (R Z2101 u102 102) u120 120)⟩,⟨(R u126 (R (R Z3209 u94 94) u110 110) 126),(zp false [20,27,30] [] 0 0 (by decide)),(R u126 (R (R Z3209 u94 94) u110 110) 126),(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩⟩⟩,⟨⟨⟨Z157,(zb 30 0 (by decide)),(zp false [24,33,54] [] 0 0 (by decide)),Z157⟩,⟨Z1020,(R (zp true [11,21,31] [] 0 0 (by decide)) u22 22),Z1020,Z1020⟩,⟨Z1589,(R (zp true [26,28,59] [] 0 0 (by decide)) u124 124),Z1589,Z1589⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [3,30,57] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩⟩,⟨⟨Z336,(zb 59 0 (by decide)),(zp false [30,51,53] [] 0 0 (by decide)),Z336⟩,⟨Z1160,(R (zp true [14,21,35] [] 0 0 (by decide)) u22 22),Z1160,Z1160⟩,⟨Z1784,(R (R (zp true [38,41,62] [] 0 0 (by decide)) u63 63) u127 127),Z1784,Z1784⟩,⟨Z2626,(R (zp false [9,29,51] [] 0 0 (by decide)) u94 94),Z2626,Z2626⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [35,38] [32] 0 1 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1279,(zp true [19,22,47] [] 0 0 (by decide)),Z1279,Z1279⟩,⟨Z2017,(zp false [20,33] [40] 1 0 (by decide)),Z2017,Z2017⟩,⟨(R u56 Z2860 56),(zp false [17,30,54] [] 0 0 (by decide)),(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [7,25,31] [] 0 0 (by decide)) u90 90),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1420,(R (zp true [21,41,47] [] 0 0 (by decide)) u22 22),Z1420,Z1420⟩,⟨Z2201,(zp false [3,6,63] [] 0 0 (by decide)),Z2201,Z2201⟩,⟨Z3335,(zp false [20,51,63] [] 0 0 (by decide)),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 11 5 (by decide)),(zp false [23,27,63] [] 0 0 (by decide)),bk65.1.1.1.1.2.1⟩,⟨Z958,(R (zp true [7,31,37] [] 0 0 (by decide)) u102 102),Z958,Z958⟩,⟨Z1456,(R (zp true [22,37,47] [] 0 0 (by decide)) u102 102),Z1456,Z1456⟩,⟨bk107.2.1.1.1.2.1,(zp false [3,18,39] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩⟩,⟨⟨Z185,(zb 37 1 (by decide)),(zp false [27,39,53] [] 0 0 (by decide)),Z185⟩,⟨Z1040,(zp true [11,26,35] [] 0 0 (by decide)),Z1040,Z1040⟩,⟨Z1625,(zp true [28,31,41] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨bk113.1.1.1.2.1,(zp false [6,23,63] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨Z363,(zp true [7,38] [32] 0 1 (by decide)),Z363,Z363⟩,⟨Z1185,(R (R (zp true [14,25,59] [] 0 0 (by decide)) u90 90) u124 124),Z1185,Z1185⟩,⟨Z1863,(zp false [3,51] [40] 1 0 (by decide)),Z1863,Z1863⟩,⟨bk113.2.2.1.2.1,(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨(R Z612 u80 80),(zp true [7,11,28] [] 0 0 (by decide)),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1320,(zp true [19,31,47] [] 0 0 (by decide)),Z1320,Z1320⟩,⟨Z2050,(zp false [23,54] [40] 1 0 (by decide)),Z2050,Z2050⟩,⟨(R u126 Z2989 126),(zp false [18,24,57] [] 0 0 (by decide)),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 19 3 (by decide)),(zp false [23,39,51] [] 0 0 (by decide)),bk1.1.2.2.2.1.1⟩,⟨(R Z986 u81 81),(zp true [7,41,47] [] 0 0 (by decide)),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1504,(R (zp true [25,28,47] [] 0 0 (by decide)) u90 90),Z1504,Z1504⟩,⟨bk107.2.1.2.1.2.2,(zp false [3,23,63] [] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩⟩,⟨⟨bk65.2.2.2.1.1,(m.conC 4 (by decide)),(R (zp false [29,30,57] [] 0 0 (by decide)) u94 94),bk65.2.2.2.1.1⟩,⟨Z1083,(R (zp true [11,31,59] [] 0 0 (by decide)) u124 124),Z1083,Z1083⟩,⟨Z1656,(R (R (zp true [28,47,62] [] 0 0 (by decide)) u63 63) u127 127),Z1656,Z1656⟩,⟨bk49.1.2.2.1.2.2,(zp false [6,51,54] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨(R Z404 u80 80),(zp true [14,47] [16] 0 0 (by decide)),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1201,(R (R (zp true [14,28,62] [] 0 0 (by decide)) u63 63) u127 127),Z1201,Z1201⟩,⟨Z1883,(zp false [17,20] [40] 1 0 (by decide)),Z1883,Z1883⟩,⟨(R u56 Z2793 56),(R (zp false [17,24,29] [] 0 0 (by decide)) u94 94),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [7,14,41] [] 0 0 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1383,(R (zp true [21,22,47] [] 0 0 (by decide)) u22 22),Z1383,Z1383⟩,⟨(R u56 Z2066 56),(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨Z3078,(zp false [18,39,63] [] 0 0 (by decide)),Z3078,Z3078⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 26 0 (by decide)),(R (zp false [24,29,33] [] 0 0 (by decide)) u94 94),bk1.2.1.1.1.2.2⟩,⟨Z1003,(zp true [11,14,47] [] 0 0 (by decide)),Z1003,Z1003⟩,⟨(R (R (R Z1544 u14 14) u22 22) u62 62),(R (zp true [25,38,47] [] 0 0 (by decide)) u90 90),(R (R (R Z1544 u14 14) u22 22) u62 62),(R (R (R Z1544 u14 14) u22 22) u62 62)⟩,⟨bk109.1.2.2.1.1,(R (zp false [3,29,30] [] 0 0 (by decide)) u94 94),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩⟩,⟨⟨Z315,(zb 53 2 (by decide)),(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),Z315⟩,⟨Z1148,(R (R (R (zp true [11,59,62] [] 0 0 (by decide)) u63 63) u124 124) u127 127),Z1148,Z1148⟩,⟨Z1748,(R (R (R (zp true [35,37,62] [] 0 0 (by decide)) u63 63) u102 102) u127 127),Z1748,Z1748⟩,⟨bk49.2.1.2.1.2.1,(zp false [9,24,27] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨(R u78 Z492 78),(R (zp true [25,47] [32] 0 1 (by decide)) u90 90),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1241,(R (zp true [14,41,59] [] 0 0 (by decide)) u124 124),Z1241,Z1241⟩,⟨Z1949,(R (zp false [18,29] [46] 0 1 (by decide)) u94 94),Z1949,Z1949⟩,⟨(R u56 Z2848 56),(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),(R u56 Z2848 56),(R u56 Z2848 56)⟩⟩,⟨⟨(R u16 Z784 16),(R (zp true [7,21,47] [] 0 0 (by decide)) u22 22),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1407,(R (R (R (zp true [21,31,62] [] 0 0 (by decide)) u22 22) u63 63) u127 127),Z1407,Z1407⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [51,53] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨(R u56 Z3282 56),(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩⟩,⟨⟨⟨Z161,(m.conC 5 (by decide)),(zp false [24,51,63] [] 0 0 (by decide)),Z161⟩,⟨Z1024,(R (R (zp true [11,21,59] [] 0 0 (by decide)) u22 22) u124 124),Z1024,Z1024⟩,⟨Z1599,(R (R (zp true [26,31,62] [] 0 0 (by decide)) u63 63) u127 127),Z1599,Z1599⟩,⟨(R u16 Z2451 16),(zp false [3,39,51] [] 0 0 (by decide)),(R u16 Z2451 16),(R u16 Z2451 16)⟩⟩,⟨⟨Z343,(zb 59 3 (by decide)),(zp false [30,53,54] [] 0 0 (by decide)),Z343⟩,⟨Z1164,(R (R (zp true [14,21,59] [] 0 0 (by decide)) u22 22) u124 124),Z1164,Z1164⟩,⟨bk107.1.1.2.2.1.2,(R (R (zp true [41,47,62] [] 0 0 (by decide)) u63 63) u127 127),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨(R u56 Z2647 56),(zp false [9,30,51] [] 0 0 (by decide)),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [37,41] [32] 0 1 (by decide)) u102 102),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R (R Z1302 u81 81) u90 90),(R (zp true [19,25,28] [] 0 0 (by decide)) u90 90),(R (R Z1302 u81 81) u90 90),(R (R Z1302 u81 81) u90 90)⟩,⟨Z2023,(zp false [20,54] [40] 1 0 (by decide)),Z2023,Z2023⟩,⟨Z2893,(zp false [17,51,54] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨(R Z904 u22 22),(R (zp true [7,25,47] [] 0 0 (by decide)) u90 90),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1424,(R (R (R (R (zp true [21,59,62] [] 0 0 (by decide)) u22 22) u63 63) u124 124) u127 127),Z1424,Z1424⟩,⟨(R Z2206 u110 110),(zp false [3,17,20] [] 0 0 (by decide)),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z3352,(zp false [23,24,27] [] 0 0 (by decide)),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 17 0 (by decide)),(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),bk65.1.1.2.1.2.1⟩,⟨Z967,(R (R (zp true [7,31,62] [] 0 0 (by decide)) u63 63) u127 127),Z967,Z967⟩,⟨(R Z1464 u124 124),(R (zp true [22,47,59] [] 0 0 (by decide)) u124 124),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u107 Z2241 107),(zp false [3,20,27] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨Z189,(zb 38 4 (by decide)),(zp false [27,51,54] [] 0 0 (by decide)),Z189⟩,⟨Z1062,(R (zp true [11,26,59] [] 0 0 (by decide)) u124 124),Z1062,Z1062⟩,⟨Z1630,(zp true [28,35,41] [] 0 0 (by decide)),Z1630,Z1630⟩,⟨bk113.1.1.2.1.2.2,(zp false [6,24,57] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨(R u16 Z373 16),(R (R (zp true [7,62] [32] 0 1 (by decide)) u63 63) u127 127),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1189,(zp true [14,26,35] [] 0 0 (by decide)),Z1189,Z1189⟩,⟨Z1869,(zp false [6,20] [40] 1 0 (by decide)),Z1869,Z1869⟩,⟨bk113.2.2.2.1.1,(zp false [17,20,51] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨(R Z616 u80 80),(zp true [7,11,41] [] 0 0 (by decide)),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1324,(zp true [19,35,41] [] 0 0 (by decide)),Z1324,Z1324⟩,⟨Z2054,(zp false [24,27] [40] 1 0 (by decide)),Z2054,Z2054⟩,⟨bk107.2.2.1.2.2.2,(zp false [18,27,51] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 20 2 (by decide)),(zp false [23,51,63] [] 0 0 (by decide)),bk65.1.2.1.1.2.2⟩,⟨Z991,(R (R (zp true [7,47,62] [] 0 0 (by decide)) u63 63) u127 127),Z991,Z991⟩,⟨Z1509,(R (zp true [25,31,38] [] 0 0 (by decide)) u90 90),Z1509,Z1509⟩,⟨bk107.2.1.2.2.1.2,(zp false [3,24,39] [] 0 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(zb 47 3 (by decide)),(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),(R u78 (R u70 Z281 70) 78)⟩,⟨(R Z1093 u81 81),(zp true [11,35,47] [] 0 0 (by decide)),(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R (R Z1672 u80 80) u94 94),(R (zp true [31,37,47] [] 0 0 (by decide)) u102 102),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [19,47] [32] 0 1 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R u56 Z1211 56),(zp true [14,31,41] [] 0 0 (by decide)),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z1887,(zp false [17,27] [46] 0 1 (by decide)),Z1887,Z1887⟩,⟨(R (R Z2834 u120 120) u127 127),(zp false [17,24,51] [] 0 0 (by decide)),(R (R Z2834 u120 120) u127 127),(R (R Z2834 u120 120) u127 127)⟩⟩,⟨⟨(R u16 Z729 16),(zp true [7,19,22] [] 0 0 (by decide)),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1390,(R (R (zp true [21,25,31] [] 0 0 (by decide)) u22 22) u90 90),Z1390,Z1390⟩,⟨Z2080,(R (zp false [29,63] [46] 0 0 (by decide)) u94 94),Z2080,Z2080⟩,⟨bk109.2.2.1.2.2.1,(zp false [20,23,27] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 27 0 (by decide)),(R (zp false [24,29,54] [] 0 0 (by decide)) u94 94),bk65.2.1.2.1.2.1⟩,⟨Z1007,(zp true [11,19,26] [] 0 0 (by decide)),Z1007,Z1007⟩,⟨Z1574,(R (R (zp true [25,41,59] [] 0 0 (by decide)) u90 90) u124 124),Z1574,Z1574⟩,⟨bk109.2.1.2.1.1,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩⟩,⟨⟨Z323,(zb 55 2 (by decide)),(R (zp false [29,54,63] [] 0 0 (by decide)) u94 94),Z323⟩,⟨Z1152,(zp true [14,19,41] [] 0 0 (by decide)),Z1152,Z1152⟩,⟨Z1771,(R (R (R (zp true [35,59,62] [] 0 0 (by decide)) u63 63) u124 124) u127 127),Z1771,Z1771⟩,⟨bk113.2.1.2.1.2.2,(zp false [9,24,57] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨(R u78 Z503 78),(zp true [26,47] [32] 0 1 (by decide)),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R Z1251 u120 120),(R (R (R (zp true [14,59,62] [] 0 0 (by decide)) u63 63) u124 124) u127 127),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z1964,(zp false [18,51] [46] 0 1 (by decide)),Z1964,Z1964⟩,⟨(R u56 Z2852 56),(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u16 Z794 16),(zp true [7,22,31] [] 0 0 (by decide)),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1411,(R (R (R (zp true [21,35,62] [] 0 0 (by decide)) u22 22) u63 63) u127 127),Z1411,Z1411⟩,⟨Z2175,(zp false [51,63] [40] 1 0 (by decide)),Z2175,Z2175⟩,⟨(R u126 Z3306 126),(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨Z165,(m.conC 11 (by decide)),(R (zp false [27,29,30] [] 0 0 (by decide)) u94 94),Z165⟩,⟨Z1028,(zp true [11,22,47] [] 0 0 (by decide)),Z1028,Z1028⟩,⟨Z1604,(R (R (zp true [26,35,62] [] 0 0 (by decide)) u63 63) u127 127),Z1604,Z1604⟩,⟨Z2478,(zp false [3,39,63] [] 0 0 (by decide)),Z2478,Z2478⟩⟩,⟨⟨Z347,(m.conC 1 (by decide)),(zp false [33,39,63] [] 0 0 (by decide)),Z347⟩,⟨Z1168,(zp true [14,22,28] [] 0 0 (by decide)),Z1168,Z1168⟩,⟨bk107.1.2.1.1.1,(zp false [3,17] [46] 0 1 (by decide)),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨Z2670,(zp false [17,18,20] [] 0 0 (by decide)),Z2670,Z2670⟩⟩,⟨⟨Z565,(zp true [38,47] [32] 0 1 (by decide)),Z565,Z565⟩,⟨Z1308,(R (zp true [19,25,41] [] 0 0 (by decide)) u90 90),Z1308,Z1308⟩,⟨Z2029,(zp false [23,24] [40] 0 0 (by decide)),Z2029,Z2029⟩,⟨bk113.2.2.2.1.2.1,(zp false [17,54,57] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R Z908 u22 22),(R (zp true [7,26,37] [] 0 0 (by decide)) u102 102),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1428,(R (zp true [22,25,41] [] 0 0 (by decide)) u90 90),Z1428,Z1428⟩,⟨bk43.1.2.1.2.2.1,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨Z3382,(zp false [23,24,39] [] 0 0 (by decide)),Z3382,Z3382⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 7 3 (by decide)),(zp false [23,27,30] [] 0 0 (by decide)),bk1.1.1.1.2.2.1⟩,⟨(R Z932 u81 81),(zp true [7,28,31] [] 0 0 (by decide)),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1433,(zp true [22,28,31] [] 0 0 (by decide)),Z1433,Z1433⟩,⟨bk107.2.1.1.1.1,(zp false [3,17,57] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩⟩,⟨⟨Z174,(zb 33 5 (by decide)),(R (zp false [27,29,57] [] 0 0 (by decide)) u94 94),Z174⟩,⟨Z1033,(R (zp true [11,25,35] [] 0 0 (by decide)) u90 90),Z1033,Z1033⟩,⟨Z1615,(zp true [26,41,47] [] 0 0 (by decide)),Z1615,Z1615⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨Z352,(zp true [7,14] [32] 0 1 (by decide)),(zp false [39,51,57] [] 0 0 (by decide)),Z352⟩,⟨Z1178,(R (zp true [14,25,28] [] 0 0 (by decide)) u90 90),Z1178,Z1178⟩,⟨Z1849,(zp false [3,27] [40] 0 0 (by decide)),Z1849,Z1849⟩,⟨(R (R Z2679 u120 120) u124 124),(zp false [17,18,39] [] 0 0 (by decide)),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z589,(R (zp true [47,59] [32] 0 1 (by decide)) u124 124),Z589,Z589⟩,⟨Z1313,(zp true [19,28,35] [] 0 0 (by decide)),Z1313,Z1313⟩,⟨Z2041,(zp false [23,30] [40] 1 0 (by decide)),Z2041,Z2041⟩,⟨Z2950,(zp false [18,23,27] [] 0 0 (by decide)),Z2950,Z2950⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 17 5 (by decide)),(zp false [23,30,51] [] 0 0 (by decide)),bk65.1.2.1.1.1⟩,⟨Z972,(R (R (zp true [7,35,62] [] 0 0 (by decide)) u63 63) u127 127),Z972,Z972⟩,⟨Z1471,(R (R (zp true [25,26,37] [] 0 0 (by decide)) u90 90) u102 102),Z1471,Z1471⟩,⟨bk43.2.1.2.1.1,(zp false [3,23,24] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩⟩,⟨⟨Z194,(zb 41 5 (by decide)),(zp false [27,53,63] [] 0 0 (by decide)),Z194⟩,⟨Z1068,(zp true [11,28,41] [] 0 0 (by decide)),Z1068,Z1068⟩,⟨Z1638,(R (zp true [28,37,47] [] 0 0 (by decide)) u102 102),Z1638,Z1638⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [6,29,30] [] 0 0 (by decide)) u94 94),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨Z385,(zp true [11,35] [32] 0 1 (by decide)),Z385,Z385⟩,⟨Z1194,(R (R (zp true [14,26,62] [] 0 0 (by decide)) u63 63) u127 127),Z1194,Z1194⟩,⟨Z1876,(zp false [6,63] [46] 0 1 (by decide)),Z1876,Z1876⟩,⟨Z2734,(zp false [17,23,27] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (zp true [7,14,21] [] 0 0 (by decide)) u22 22),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1360,(R (R (zp true [19,38,62] [] 0 0 (by decide)) u63 63) u127 127),Z1360,Z1360⟩,⟨(R u56 Z2059 56),(R (zp false [27,29] [46] 0 1 (by decide)) u94 94),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨Z3067,(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),Z3067,Z3067⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 23 0 (by decide)),(zp false [24,27,33] [] 0 0 (by decide)),bk65.1.2.2.1.2.2⟩,⟨Z996,(R (zp true [11,14,25] [] 0 0 (by decide)) u90 90),Z996,Z996⟩,⟨(R Z1516 u94 94),(R (zp true [25,35,47] [] 0 0 (by decide)) u90 90),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨bk45.2.1.1.1.2.2,(zp false [3,27,33] [] 0 0 (by decide)),bk45.2.1.1.1.2.2,bk45.2.1.1.1.2.2⟩⟩,⟨⟨(R (R u70 Z296 70) u102 102),(zb 48 4 (by decide)),(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),(R (R u70 Z296 70) u102 102)⟩,⟨Z1128,(R (R (R (zp true [11,37,62] [] 0 0 (by decide)) u63 63) u102 102) u127 127),Z1128,Z1128⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (R (zp true [31,41,62] [] 0 0 (by decide)) u63 63) u127 127),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.2.2.2.2.1,(zp false [9,18,23] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨Z459,(R (R (R (zp true [21,62] [32] 0 1 (by decide)) u22 22) u63 63) u127 127),Z459,Z459⟩,⟨Z1228,(zp true [14,35,41] [] 0 0 (by decide)),Z1228,Z1228⟩,⟨bk45.1.1.2.2.2.2,(zp false [17,51] [40] 1 0 (by decide)),bk45.1.1.2.2.2.2,bk45.1.1.2.2.2.2⟩,⟨(R u56 Z2841 56),(zp false [17,27,30] [] 0 0 (by decide)),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R Z772 u80 80),(R (zp true [7,19,37] [] 0 0 (by decide)) u102 102),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1395,(R (zp true [21,26,28] [] 0 0 (by decide)) u22 22),Z1395,Z1395⟩,⟨(R (R Z2098 u102 102) u120 120),(zp false [30,54] [40] 1 0 (by decide)),(R (R Z2098 u102 102) u120 120),(R (R Z2098 u102 102) u120 120)⟩,⟨(R u126 Z3195 126),(R (zp false [20,24,29] [] 0 0 (by decide)) u94 94),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 29 2 (by decide)),(zp false [24,30,54] [] 0 0 (by decide)),bk65.2.1.1.1.2.2⟩,⟨Z1017,(R (R (zp true [11,19,62] [] 0 0 (by decide)) u63 63) u127 127),Z1017,Z1017⟩,⟨Z1583,(zp true [26,28,31] [] 0 0 (by decide)),Z1583,Z1583⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [3,30,51] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩⟩,⟨⟨Z332,(zb 57 3 (by decide)),(zp false [30,33,54] [] 0 0 (by decide)),Z332⟩,⟨Z1157,(R (R (zp true [14,21,25] [] 0 0 (by decide)) u22 22) u90 90),Z1157,Z1157⟩,⟨(R Z1780 u102 102),(R (R (zp true [37,47,59] [] 0 0 (by decide)) u102 102) u124 124),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [9,29,30] [] 0 0 (by decide)) u94 94),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [31,59] [32] 0 1 (by decide)) u124 124),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1260,(R (R (R (zp true [19,21,62] [] 0 0 (by decide)) u22 22) u63 63) u127 127),Z1260,Z1260⟩,⟨(R Z1969 u6 6),(zp false [20,27] [40] 1 0 (by decide)),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R u56 Z2857 56),(zp false [17,30,39] [] 0 0 (by decide)),(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩,⟨⟨(R u16 (R Z801 u14 14) 16),(R (R (zp true [7,22,62] [] 0 0 (by decide)) u63 63) u127 127),(R u16 (R Z801 u14 14) 16),(R u16 (R Z801 u14 14) 16)⟩,⟨Z1416,(R (R (R (R (zp true [21,37,62] [] 0 0 (by decide)) u22 22) u63 63) u102 102) u127 127),Z1416,Z1416⟩,⟨Z2195,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),Z2195,Z2195⟩,⟨Z3325,(zp false [20,33,57] [] 0 0 (by decide)),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 9 4 (by decide)),(zp false [23,27,53] [] 0 0 (by decide)),bk1.1.1.2.2.2.1⟩,⟨Z941,(zp true [7,28,47] [] 0 0 (by decide)),Z941,Z941⟩,⟨Z1444,(R (zp true [22,31,59] [] 0 0 (by decide)) u124 124),Z1444,Z1444⟩,⟨bk107.1.2.2.1.1,(zp false [3,18,27] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩⟩,⟨⟨Z178,(zb 35 2 (by decide)),(zp false [27,30,51] [] 0 0 (by decide)),Z178⟩,⟨Z1037,(R (R (zp true [11,25,59] [] 0 0 (by decide)) u90 90) u124 124),Z1037,Z1037⟩,⟨(R Z1622 u127 127),(R (R (zp true [26,47,62] [] 0 0 (by decide)) u63 63) u127 127),(R Z1622 u127 127),(R Z1622 u127 127)⟩,⟨bk49.1.1.2.1.1,(zp false [6,23,24] [] 0 0 (by decide)),bk49.1.1.2.1.1,bk49.1.1.2.1.1⟩⟩,⟨⟨Z360,(zp true [7,31] [32] 0 1 (by decide)),(zp false [39,57,63] [] 0 0 (by decide)),Z360⟩,⟨Z1182,(R (zp true [14,25,38] [] 0 0 (by decide)) u90 90),Z1182,Z1182⟩,⟨Z1858,(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),Z1858,Z1858⟩,⟨bk49.2.1.2.2.2.2,(zp false [17,18,63] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z605,(zp true [7,11,19] [] 0 0 (by decide)),Z605,Z605⟩,⟨Z1317,(R (zp true [19,31,37] [] 0 0 (by decide)) u102 102),Z1317,Z1317⟩,⟨Z2047,(zp false [23,51] [40] 1 0 (by decide)),Z2047,Z2047⟩,⟨(R Z2971 u62 62),(R (zp false [18,24,29] [] 0 0 (by decide)) u94 94),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 18 3 (by decide)),(zp false [23,30,63] [] 0 0 (by decide)),bk1.1.2.1.1.2.2⟩,⟨(R Z983 u81 81),(R (R (R (zp true [7,37,62] [] 0 0 (by decide)) u63 63) u102 102) u127 127),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1475,(R (R (R (zp true [25,26,62] [] 0 0 (by decide)) u63 63) u90 90) u127 127),Z1475,Z1475⟩,⟨bk43.2.1.1.2.2.2,(zp false [3,23,39] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.2 70),(zb 42 5 (by decide)),(R (zp false [29,30,51] [] 0 0 (by decide)) u94 94),(R u70 bk65.2.2.1.1.2.2 70)⟩,⟨Z1076,(zp true [11,31,35] [] 0 0 (by decide)),Z1076,Z1076⟩,⟨(R u16 Z1642 16),(R (zp true [28,41,59] [] 0 0 (by decide)) u124 124),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨bk49.1.2.2.1.1,(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨(R u70 Z392 70),(R (R (zp true [11,62] [32] 0 1 (by decide)) u63 63) u127 127),(R u70 Z392 70),(R u70 Z392 70)⟩,⟨Z1198,(zp true [14,28,41] [] 0 0 (by decide)),Z1198,Z1198⟩,⟨Z1880,(zp false [9,24] [46] 0 0 (by decide)),Z1880,Z1880⟩,⟨(R (R Z2783 u102 102) u120 120),(zp false [17,23,57] [] 0 0 (by decide)),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [7,14,31] [] 0 0 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1371,(R (R (R (zp true [19,59,62] [] 0 0 (by decide)) u63 63) u124 124) u127 127),Z1371,Z1371⟩,⟨(R u56 Z2063 56),(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨Z3075,(zp false [18,30,51] [] 0 0 (by decide)),Z3075,Z3075⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 24 1 (by decide)),(zp false [24,27,54] [] 0 0 (by decide)),bk1.2.1.2.1.2.2⟩,⟨Z1000,(R (zp true [11,14,37] [] 0 0 (by decide)) u102 102),Z1000,Z1000⟩,⟨(R (R Z1540 u14 14) u22 22),(R (R (zp true [25,37,47] [] 0 0 (by decide)) u90 90) u102 102),(R (R Z1540 u14 14) u22 22),(R (R Z1540 u14 14) u22 22)⟩,⟨bk109.2.1.1.2.2.2,(zp false [3,27,54] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩⟩,⟨⟨Z308,(zb 51 4 (by decide)),(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),Z308⟩,⟨(R u70 Z1137 70),(R (R (zp true [11,41,62] [] 0 0 (by decide)) u63 63) u127 127),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [35,37,38] [] 0 0 (by decide)) u102 102),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨(R Z484 u14 14),(R (zp true [25,26] [32] 0 1 (by decide)) u90 90),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1235,(R (R (R (zp true [14,37,62] [] 0 0 (by decide)) u63 63) u102 102) u127 127),Z1235,Z1235⟩,⟨bk109.1.2.1.1.1,(zp false [18,23] [40] 1 0 (by decide)),bk109.1.2.1.1.1,bk109.1.2.1.1.1⟩,⟨(R u56 Z2845 56),(zp false [17,27,54] [] 0 0 (by decide)),(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨Z776,(R (zp true [7,21,35] [] 0 0 (by decide)) u22 22),Z776,Z776⟩,⟨Z1400,(R (zp true [21,28,31] [] 0 0 (by decide)) u22 22),Z1400,Z1400⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [39,57] [46] 0 1 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(zp false [20,27,53] [] 0 0 (by decide)),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩⟩,⟨⟨⟨Z158,(zb 30 1 (by decide)),(zp false [24,39,57] [] 0 0 (by decide)),Z158⟩,⟨Z1021,(R (R (zp true [11,21,37] [] 0 0 (by decide)) u22 22) u102 102),Z1021,Z1021⟩,⟨Z1593,(R (R (zp true [26,28,62] [] 0 0 (by decide)) u63 63) u127 127),Z1593,Z1593⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [3,33,39] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩⟩,⟨⟨Z340,(zb 59 1 (by decide)),(zp false [30,51,54] [] 0 0 (by decide)),Z340⟩,⟨Z1161,(R (R (zp true [14,21,37] [] 0 0 (by decide)) u22 22) u102 102),Z1161,Z1161⟩,⟨bk43.1.1.2.1.2.2,(R (R (zp true [38,47,62] [] 0 0 (by decide)) u63 63) u127 127),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨Z2628,(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),Z2628,Z2628⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [35,47] [32] 0 1 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1293,(R (zp true [19,22,59] [] 0 0 (by decide)) u124 124),Z1293,Z1293⟩,⟨Z2018,(zp false [20,39] [40] 1 0 (by decide)),Z2018,Z2018⟩,⟨(R u56 Z2864 56),(zp false [17,30,57] [] 0 0 (by decide)),(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [7,25,35] [] 0 0 (by decide)) u90 90),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1421,(R (R (R (zp true [21,41,62] [] 0 0 (by decide)) u22 22) u63 63) u127 127),Z1421,Z1421⟩,⟨(R Z2202 u110 110),(zp false [3,9,27] [] 0 0 (by decide)),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z3337,(zp false [20,53,57] [] 0 0 (by decide)),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 14 4 (by decide)),(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),bk65.1.1.1.2.1⟩,⟨Z959,(zp true [7,31,38] [] 0 0 (by decide)),Z959,Z959⟩,⟨(R (R Z1461 u90 90) u124 124),(R (R (zp true [22,37,59] [] 0 0 (by decide)) u102 102) u124 124),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨bk107.1.2.1.2.2.2,(zp false [3,18,51] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩⟩,⟨⟨Z186,(zb 37 3 (by decide)),(zp false [27,39,57] [] 0 0 (by decide)),Z186⟩,⟨Z1041,(R (zp true [11,26,37] [] 0 0 (by decide)) u102 102),Z1041,Z1041⟩,⟨Z1626,(zp true [28,31,47] [] 0 0 (by decide)),Z1626,Z1626⟩,⟨bk113.1.1.1.2.2.1,(zp false [6,24,27] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨(R u16 Z370 16),(zp true [7,41] [32] 0 1 (by decide)),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1186,(R (R (R (zp true [14,25,62] [] 0 0 (by decide)) u63 63) u90 90) u127 127),Z1186,Z1186⟩,⟨Z1864,(zp false [3,51] [46] 0 1 (by decide)),Z1864,Z1864⟩,⟨bk113.2.2.1.1.2.2,(zp false [17,20,30] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨(R Z613 u80 80),(zp true [7,11,31] [] 0 0 (by decide)),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1321,(R (zp true [19,31,59] [] 0 0 (by decide)) u124 124),Z1321,Z1321⟩,⟨Z2051,(zp false [23,54] [46] 0 1 (by decide)),Z2051,Z2051⟩,⟨(R (R Z2996 u90 90) u124 124),(R (zp false [18,27,29] [] 0 0 (by decide)) u94 94),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 19 5 (by decide)),(zp false [23,39,57] [] 0 0 (by decide)),bk1.1.2.1.1.2.1⟩,⟨(R Z988 u81 81),(R (zp true [7,41,59] [] 0 0 (by decide)) u124 124),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1505,(R (R (R (zp true [25,28,62] [] 0 0 (by decide)) u63 63) u90 90) u127 127),Z1505,Z1505⟩,⟨bk107.2.1.2.1.2.1,(zp false [3,24,27] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 47 0 (by decide)),(R (zp false [29,30,63] [] 0 0 (by decide)) u94 94),bk65.2.2.1.1.1⟩,⟨(R Z1089 u81 81),(R (R (zp true [11,31,62] [] 0 0 (by decide)) u63 63) u127 127),(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1658,(R (R (R (zp true [28,59,62] [] 0 0 (by decide)) u63 63) u124 124) u127 127),Z1658,Z1658⟩,⟨bk49.1.2.2.1.2.1,(zp false [6,51,57] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨Z406,(zp true [14,47] [32] 0 0 (by decide)),Z406,Z406⟩,⟨Z1206,(zp true [14,31,35] [] 0 0 (by decide)),Z1206,Z1206⟩,⟨Z1884,(zp false [17,23] [40] 1 0 (by decide)),Z1884,Z1884⟩,⟨(R u56 Z2797 56),(zp false [17,24,30] [] 0 0 (by decide)),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(zp true [7,14,47] [] 0 0 (by decide)),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1387,(R (R (R (zp true [21,22,62] [] 0 0 (by decide)) u22 22) u63 63) u127 127),Z1387,Z1387⟩,⟨Z2067,(R (zp false [29,54] [40] 1 0 (by decide)) u94 94),Z2067,Z2067⟩,⟨(R u126 bk109.2.2.2.1.2.1 126),(zp false [18,51,54] [] 0 0 (by decide)),(R u126 bk109.2.2.2.1.2.1 126),(R u126 bk109.2.2.2.1.2.1 126)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 26 1 (by decide)),(R (zp false [24,29,39] [] 0 0 (by decide)) u94 94),bk65.2.1.2.1.2.2⟩,⟨Z1004,(R (zp true [11,14,59] [] 0 0 (by decide)) u124 124),Z1004,Z1004⟩,⟨(R (R (R Z1545 u14 14) u22 22) u62 62),(R (R (zp true [25,38,59] [] 0 0 (by decide)) u90 90) u124 124),(R (R (R Z1545 u14 14) u22 22) u62 62),(R (R (R Z1545 u14 14) u22 22) u62 62)⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩⟩,⟨⟨Z318,(zb 53 5 (by decide)),(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),Z318⟩,⟨Z1149,(R (zp true [14,19,25] [] 0 0 (by decide)) u90 90),Z1149,Z1149⟩,⟨Z1749,(zp true [35,41,47] [] 0 0 (by decide)),Z1749,Z1749⟩,⟨bk49.2.1.2.1.1,(R (zp false [9,24,29] [] 0 0 (by decide)) u94 94),bk49.2.1.2.1.1,bk49.2.1.2.1.1⟩⟩,⟨⟨(R u78 Z496 78),(R (R (zp true [25,59] [32] 0 1 (by decide)) u90 90) u124 124),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1244,(R (R (zp true [14,41,62] [] 0 0 (by decide)) u63 63) u127 127),Z1244,Z1244⟩,⟨Z1954,(zp false [18,30] [40] 1 0 (by decide)),Z1954,Z1954⟩,⟨(R u56 Z2849 56),(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),(R u56 Z2849 56),(R u56 Z2849 56)⟩⟩,⟨⟨(R u16 Z785 16),(R (R (zp true [7,21,59] [] 0 0 (by decide)) u22 22) u124 124),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1408,(R (zp true [21,35,38] [] 0 0 (by decide)) u22 22),Z1408,Z1408⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [51,54] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z3283,(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),Z3283,Z3283⟩⟩⟩,⟨⟨⟨Z162,(zb 31 0 (by decide)),(zp false [24,53,57] [] 0 0 (by decide)),Z162⟩,⟨Z1025,(R (R (R (zp true [11,21,62] [] 0 0 (by decide)) u22 22) u63 63) u127 127),Z1025,Z1025⟩,⟨Z1600,(R (zp true [26,35,37] [] 0 0 (by decide)) u102 102),Z1600,Z1600⟩,⟨(R u16 Z2454 16),(zp false [3,39,53] [] 0 0 (by decide)),(R u16 Z2454 16),(R u16 Z2454 16)⟩⟩,⟨⟨Z344,(zb 59 4 (by decide)),(zp false [30,53,57] [] 0 0 (by decide)),Z344⟩,⟨Z1165,(R (R (R (zp true [14,21,62] [] 0 0 (by decide)) u22 22) u63 63) u127 127),Z1165,Z1165⟩,⟨bk107.1.1.2.2.1.1,(R (R (R (zp true [41,59,62] [] 0 0 (by decide)) u63 63) u124 124) u127 127),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨Z2648,(zp false [9,33,51] [] 0 0 (by decide)),Z2648,Z2648⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [37,47] [32] 0 1 (by decide)) u102 102),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R (R Z1304 u81 81) u90 90),(R (zp true [19,25,31] [] 0 0 (by decide)) u90 90),(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨Z2025,(zp false [20,57] [40] 1 0 (by decide)),Z2025,Z2025⟩,⟨bk49.2.2.2.1.1,(zp false [17,51,57] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R Z905 u22 22),(R (R (zp true [7,25,59] [] 0 0 (by decide)) u90 90) u124 124),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1425,(R (zp true [22,25,26] [] 0 0 (by decide)) u90 90),Z1425,Z1425⟩,⟨bk43.1.2.2.2.2.2,(zp false [3,17,23] [] 0 0 (by decide)),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,⟨Z3353,(R (zp false [23,24,29] [] 0 0 (by decide)) u94 94),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 17 1 (by decide)),(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),bk65.1.1.2.1.2.2⟩,⟨Z968,(R (zp true [7,35,37] [] 0 0 (by decide)) u102 102),Z968,Z968⟩,⟨(R (R Z1465 u90 90) u124 124),(R (R (zp true [22,47,62] [] 0 0 (by decide)) u63 63) u127 127),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨Z2242,(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),Z2242,Z2242⟩⟩,⟨⟨Z190,(zb 38 5 (by decide)),(zp false [27,51,57] [] 0 0 (by decide)),Z190⟩,⟨(R Z1063 u22 22),(R (R (zp true [11,26,62] [] 0 0 (by decide)) u63 63) u127 127),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨(R u16 Z1631 16),(R (zp true [28,35,59] [] 0 0 (by decide)) u124 124),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨bk113.1.1.2.2.1,(zp false [6,27,30] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨(R Z376 u6 6),(zp true [11,14] [32] 0 1 (by decide)),(R Z376 u6 6),(R Z376 u6 6)⟩,⟨Z1190,(R (zp true [14,26,37] [] 0 0 (by decide)) u102 102),Z1190,Z1190⟩,⟨Z1870,(zp false [6,23] [46] 0 1 (by decide)),Z1870,Z1870⟩,⟨bk113.2.2.1.2.2.2,(zp false [17,20,54] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R Z617 u80 80),(zp true [7,11,47] [] 0 0 (by decide)),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1325,(zp true [19,35,47] [] 0 0 (by decide)),Z1325,Z1325⟩,⟨(R u56 Z2055 56),(zp false [24,27] [46] 0 1 (by decide)),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨bk107.2.2.1.2.2.1,(zp false [18,27,53] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 20 3 (by decide)),(zp false [23,54,63] [] 0 0 (by decide)),bk65.1.2.1.2.1.1⟩,⟨Z992,(R (R (R (zp true [7,59,62] [] 0 0 (by decide)) u63 63) u124 124) u127 127),Z992,Z992⟩,⟨Z1510,(R (zp true [25,31,41] [] 0 0 (by decide)) u90 90),Z1510,Z1510⟩,⟨bk107.2.1.1.2.2.1,(zp false [3,24,51] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),(zb 47 4 (by decide)),(R (zp false [29,33,57] [] 0 0 (by decide)) u94 94),(R u78 (R u70 Z284 70) 78)⟩,⟨(R Z1094 u81 81),(R (zp true [11,35,59] [] 0 0 (by decide)) u124 124),(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨(R Z1673 u94 94),(R (R (zp true [31,37,59] [] 0 0 (by decide)) u102 102) u124 124),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨bk113.1.2.2.1.1,(zp false [9,17,30] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (R (zp true [19,62] [32] 0 1 (by decide)) u63 63) u127 127),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R u56 Z1219 56),(zp true [14,31,47] [] 0 0 (by decide)),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z1888,(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),Z1888,Z1888⟩,⟨(R (R Z2835 u120 120) u127 127),(zp false [17,24,54] [] 0 0 (by decide)),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨(R u16 Z732 16),(R (zp true [7,19,25] [] 0 0 (by decide)) u90 90),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1391,(R (R (zp true [21,25,41] [] 0 0 (by decide)) u22 22) u90 90),Z1391,Z1391⟩,⟨Z2082,(R (zp false [29,63] [46] 0 1 (by decide)) u94 94),Z2082,Z2082⟩,⟨bk109.2.2.1.2.1,(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 27 1 (by decide)),(R (zp false [24,29,57] [] 0 0 (by decide)) u94 94),bk65.2.1.1.2.1.1⟩,⟨Z1008,(zp true [11,19,31] [] 0 0 (by decide)),Z1008,Z1008⟩,⟨Z1575,(R (R (R (zp true [25,41,62] [] 0 0 (by decide)) u63 63) u90 90) u127 127),Z1575,Z1575⟩,⟨(R (R u109 Z2328 109) u110 110),(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩⟩,⟨⟨Z326,(zb 55 3 (by decide)),(R (zp false [29,57,63] [] 0 0 (by decide)) u94 94),Z326⟩,⟨Z1153,(zp true [14,19,47] [] 0 0 (by decide)),Z1153,Z1153⟩,⟨Z1772,(R (zp true [37,38,47] [] 0 0 (by decide)) u102 102),Z1772,Z1772⟩,⟨bk113.2.1.2.2.1,(R (zp false [9,27,29] [] 0 0 (by decide)) u94 94),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨(R Z509 u90 90),(zp true [31,35] [32] 0 1 (by decide)),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R Z1252 u120 120),(R (R (zp true [19,21,25] [] 0 0 (by decide)) u22 22) u90 90),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R Z1965 u6 6),(zp false [18,54] [46] 0 1 (by decide)),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u56 Z2853 56),(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u16 Z795 16),(zp true [7,22,35] [] 0 0 (by decide)),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1412,(R (R (zp true [21,37,38] [] 0 0 (by decide)) u22 22) u102 102),Z1412,Z1412⟩,⟨Z2176,(zp false [51,63] [46] 0 1 (by decide)),Z2176,Z2176⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨Z166,(zb 33 0 (by decide)),(R (zp false [27,29,39] [] 0 0 (by decide)) u94 94),Z166⟩,⟨Z1029,(R (R (zp true [11,22,62] [] 0 0 (by decide)) u63 63) u127 127),Z1029,Z1029⟩,⟨Z1606,(R (zp true [26,37,47] [] 0 0 (by decide)) u102 102),Z1606,Z1606⟩,⟨(R (R Z2483 u80 80) u110 110),(zp false [3,51,54] [] 0 0 (by decide)),(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩⟩,⟨⟨Z348,(m.conC 7 (by decide)),(zp false [33,51,57] [] 0 0 (by decide)),Z348⟩,⟨Z1173,(zp true [14,22,31] [] 0 0 (by decide)),Z1173,Z1173⟩,⟨Z1837,(zp false [3,18] [46] 0 1 (by decide)),Z1837,Z1837⟩,⟨(R (R Z2675 u120 120) u124 124),(zp false [17,18,23] [] 0 0 (by decide)),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u16 Z576 16),(zp true [41,47] [32] 0 1 (by decide)),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1309,(R (zp true [19,25,47] [] 0 0 (by decide)) u90 90),Z1309,Z1309⟩,⟨Z2032,(zp false [23,24] [40] 1 0 (by decide)),Z2032,Z2032⟩,⟨bk113.2.2.2.2.1.2,(zp false [17,57,63] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨Z921,(zp true [7,26,41] [] 0 0 (by decide)),Z921,Z921⟩,⟨Z1429,(R (R (R (zp true [22,25,62] [] 0 0 (by decide)) u63 63) u90 90) u127 127),Z1429,Z1429⟩,⟨(R u43 Z2225 43),(zp false [3,17,30] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3384,(zp false [23,24,51] [] 0 0 (by decide)),Z3384,Z3384⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 7 4 (by decide)),(zp false [23,27,33] [] 0 0 (by decide)),bk1.1.1.2.1.2.1⟩,⟨(R (R Z933 u81 81) u90 90),(zp true [7,28,35] [] 0 0 (by decide)),(R (R Z933 u81 81) u90 90),(R (R Z933 u81 81) u90 90)⟩,⟨Z1434,(R (R (zp true [22,28,62] [] 0 0 (by decide)) u63 63) u127 127),Z1434,Z1434⟩,⟨bk107.1.2.2.2.1.1,(zp false [3,17,63] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩⟩,⟨⟨Z175,(zb 34 0 (by decide)),(R (zp false [27,29,63] [] 0 0 (by decide)) u94 94),Z175⟩,⟨Z1034,(R (R (zp true [11,25,37] [] 0 0 (by decide)) u90 90) u102 102),Z1034,Z1034⟩,⟨Z1619,(R (zp true [26,41,59] [] 0 0 (by decide)) u124 124),Z1619,Z1619⟩,⟨bk49.1.1.1.2.1,(zp false [6,17,54] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩⟩,⟨⟨Z353,(zp true [7,19] [32] 0 1 (by decide)),(zp false [39,53,57] [] 0 0 (by decide)),Z353⟩,⟨Z1179,(R (zp true [14,25,31] [] 0 0 (by decide)) u90 90),Z1179,Z1179⟩,⟨Z1850,(zp false [3,27] [40] 1 0 (by decide)),Z1850,Z1850⟩,⟨(R (R Z2680 u120 120) u124 124),(zp false [17,18,51] [] 0 0 (by decide)),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z593,(R (R (zp true [47,62] [32] 0 1 (by decide)) u63 63) u127 127),Z593,Z593⟩,⟨Z1314,(zp true [19,28,47] [] 0 0 (by decide)),Z1314,Z1314⟩,⟨Z2043,(zp false [23,30] [46] 0 1 (by decide)),Z2043,Z2043⟩,⟨Z2961,(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),Z2961,Z2961⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(zb 18 0 (by decide)),(zp false [23,30,53] [] 0 0 (by decide)),(R (R u65 Z34 65) u81 81)⟩,⟨Z979,(R (zp true [7,37,38] [] 0 0 (by decide)) u102 102),Z979,Z979⟩,⟨Z1472,(R (zp true [25,26,41] [] 0 0 (by decide)) u90 90),Z1472,Z1472⟩,⟨bk43.2.1.2.2.2.1,(zp false [3,23,27] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 42 0 (by decide)),(zp false [27,54,63] [] 0 0 (by decide)),bk1.2.2.1.2.2.2⟩,⟨Z1070,(zp true [11,28,47] [] 0 0 (by decide)),Z1070,Z1070⟩,⟨(R u16 Z1639 16),(R (R (zp true [28,37,59] [] 0 0 (by decide)) u102 102) u124 124),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u113 (R Z2521 u81 81) 113),(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩⟩,⟨⟨Z386,(R (zp true [11,37] [32] 0 1 (by decide)) u102 102),Z386,Z386⟩,⟨Z1195,(zp true [14,28,31] [] 0 0 (by decide)),Z1195,Z1195⟩,⟨Z1877,(zp false [9,17] [40] 1 0 (by decide)),Z1877,Z1877⟩,⟨(R (R Z2759 u22 22) u62 62),(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),(R (R Z2759 u22 22) u62 62),(R (R Z2759 u22 22) u62 62)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (zp true [7,14,25] [] 0 0 (by decide)) u90 90),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1361,(R (R (zp true [19,41,62] [] 0 0 (by decide)) u63 63) u127 127),Z1361,Z1361⟩,⟨Z2060,(zp false [27,30] [40] 1 0 (by decide)),Z2060,Z2060⟩,⟨Z3070,(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),Z3070,Z3070⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 23 1 (by decide)),(zp false [24,27,39] [] 0 0 (by decide)),bk65.1.2.2.2.1.1⟩,⟨Z997,(zp true [11,14,28] [] 0 0 (by decide)),Z997,Z997⟩,⟨(R Z1517 u94 94),(R (R (zp true [25,35,59] [] 0 0 (by decide)) u90 90) u124 124),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨bk45.1.2.2.1.1,(zp false [3,27,39] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩⟩,⟨⟨Z300,(zb 48 5 (by decide)),(R (zp false [29,39,57] [] 0 0 (by decide)) u94 94),Z300⟩,⟨(R u70 Z1131 70),(R (R (zp true [11,38,62] [] 0 0 (by decide)) u63 63) u127 127),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(R (zp true [31,47,59] [] 0 0 (by decide)) u124 124),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨bk113.1.2.2.2.1,(zp false [9,18,30] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨Z469,(R (zp true [22,25] [32] 0 1 (by decide)) u90 90),Z469,Z469⟩,⟨Z1229,(R (zp true [14,35,59] [] 0 0 (by decide)) u124 124),Z1229,Z1229⟩,⟨bk45.1.1.2.2.2.1,(zp false [17,51] [46] 0 1 (by decide)),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,⟨(R u56 Z2842 56),(zp false [17,27,39] [] 0 0 (by decide)),(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨(R Z773 u80 80),(zp true [7,19,47] [] 0 0 (by decide)),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1397,(R (R (zp true [21,26,37] [] 0 0 (by decide)) u22 22) u102 102),Z1397,Z1397⟩,⟨(R (R Z2099 u102 102) u120 120),(zp false [30,54] [46] 0 1 (by decide)),(R (R Z2099 u102 102) u120 120),(R (R Z2099 u102 102) u120 120)⟩,⟨(R u126 (R (R Z3207 u94 94) u110 110) 126),(zp false [20,24,39] [] 0 0 (by decide)),(R u126 (R (R Z3207 u94 94) u110 110) 126),(R u126 (R (R Z3207 u94 94) u110 110) 126)⟩⟩⟩,⟨⟨⟨Z139,(zb 29 3 (by decide)),(zp false [24,30,57] [] 0 0 (by decide)),Z139⟩,⟨Z1018,(R (zp true [11,21,22] [] 0 0 (by decide)) u22 22),Z1018,Z1018⟩,⟨Z1584,(R (zp true [26,28,37] [] 0 0 (by decide)) u102 102),Z1584,Z1584⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [3,30,53] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩⟩,⟨⟨Z334,(zb 57 4 (by decide)),(zp false [30,39,51] [] 0 0 (by decide)),Z334⟩,⟨Z1158,(R (zp true [14,21,26] [] 0 0 (by decide)) u22 22),Z1158,Z1158⟩,⟨Z1781,(R (R (R (zp true [37,47,62] [] 0 0 (by decide)) u63 63) u102 102) u127 127),Z1781,Z1781⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [9,29,33] [] 0 0 (by decide)) u94 94),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (R (zp true [31,62] [32] 0 1 (by decide)) u63 63) u127 127),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1275,(R (zp true [19,22,25] [] 0 0 (by decide)) u90 90),Z1275,Z1275⟩,⟨Z1996,(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),Z1996,Z1996⟩,⟨(R u56 Z2858 56),(zp false [17,30,51] [] 0 0 (by decide)),(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩,⟨⟨(R u16 (R Z803 u14 14) 16),(R (zp true [7,25,26] [] 0 0 (by decide)) u90 90),(R u16 (R Z803 u14 14) 16),(R u16 (R Z803 u14 14) 16)⟩,⟨Z1417,(R (zp true [21,38,47] [] 0 0 (by decide)) u22 22),Z1417,Z1417⟩,⟨Z2196,(zp false [3,6,39] [] 0 0 (by decide)),Z2196,Z2196⟩,⟨Z3326,(zp false [20,39,63] [] 0 0 (by decide)),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.1.2,(zb 11 0 (by decide)),(zp false [23,27,54] [] 0 0 (by decide)),bk1.1.1.2.2.1.2⟩,⟨Z953,(R (zp true [7,28,59] [] 0 0 (by decide)) u124 124),Z953,Z953⟩,⟨Z1445,(R (R (zp true [22,31,62] [] 0 0 (by decide)) u63 63) u127 127),Z1445,Z1445⟩,⟨bk107.2.1.1.1.2.2,(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩⟩,⟨⟨Z182,(zb 35 3 (by decide)),(zp false [27,33,63] [] 0 0 (by decide)),Z182⟩,⟨Z1038,(R (R (R (zp true [11,25,62] [] 0 0 (by decide)) u63 63) u90 90) u127 127),Z1038,Z1038⟩,⟨(R Z1623 u127 127),(R (R (R (zp true [26,59,62] [] 0 0 (by decide)) u63 63) u124 124) u127 127),(R Z1623 u127 127),(R Z1623 u127 127)⟩,⟨bk49.1.1.2.2.2.2,(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩⟩,⟨⟨(R u16 Z361 16),(zp true [7,35] [32] 0 1 (by decide)),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1183,(R (zp true [14,25,41] [] 0 0 (by decide)) u90 90),Z1183,Z1183⟩,⟨Z1859,(zp false [3,39] [40] 1 0 (by decide)),Z1859,Z1859⟩,⟨bk49.2.2.1.2.1,(zp false [17,20,23] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z607,(R (zp true [7,11,21] [] 0 0 (by decide)) u22 22),Z607,Z607⟩,⟨Z1318,(zp true [19,31,38] [] 0 0 (by decide)),Z1318,Z1318⟩,⟨Z2048,(zp false [23,51] [46] 0 1 (by decide)),Z2048,Z2048⟩,⟨(R Z2972 u62 62),(zp false [18,24,30] [] 0 0 (by decide)),(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 18 4 (by decide)),(zp false [23,33,39] [] 0 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨(R Z984 u81 81),(zp true [7,38,47] [] 0 0 (by decide)),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1477,(R (zp true [25,28,31] [] 0 0 (by decide)) u90 90),Z1477,Z1477⟩,⟨bk43.2.1.1.2.2.1,(zp false [3,23,51] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.1 70),(zb 44 0 (by decide)),(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),(R u70 bk65.2.2.1.2.1.1 70)⟩,⟨Z1077,(R (zp true [11,31,37] [] 0 0 (by decide)) u102 102),Z1077,Z1077⟩,⟨(R u16 Z1644 16),(R (R (zp true [28,41,62] [] 0 0 (by decide)) u63 63) u127 127),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [6,29,63] [] 0 0 (by decide)) u94 94),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨(R u70 Z395 70),(R (zp true [14,25] [32] 0 1 (by decide)) u90 90),(R u70 Z395 70),(R u70 Z395 70)⟩,⟨Z1199,(zp true [14,28,47] [] 0 0 (by decide)),Z1199,Z1199⟩,⟨Z1881,(R (zp false [9,29] [40] 1 0 (by decide)) u94 94),Z1881,Z1881⟩,⟨Z2787,(zp false [17,23,63] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨bk109.1.1.1.1.1,(zp true [7,14,35] [] 0 0 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1381,(R (R (zp true [21,22,25] [] 0 0 (by decide)) u22 22) u90 90),Z1381,Z1381⟩,⟨Z2064,(R (zp false [29,51] [46] 0 1 (by decide)) u94 94),Z2064,Z2064⟩,⟨Z3076,(zp false [18,30,57] [] 0 0 (by decide)),Z3076,Z3076⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 24 2 (by decide)),(zp false [24,27,57] [] 0 0 (by decide)),bk1.2.1.2.1.1⟩,⟨Z1001,(zp true [11,14,38] [] 0 0 (by decide)),Z1001,Z1001⟩,⟨(R (R Z1541 u22 22) u62 62),(R (R (R (zp true [25,37,59] [] 0 0 (by decide)) u90 90) u102 102) u124 124),(R (R Z1541 u22 22) u62 62),(R (R Z1541 u22 22) u62 62)⟩,⟨bk109.2.1.1.1.2,(zp false [3,27,57] [] 0 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩⟩,⟨⟨Z309,(zb 51 5 (by decide)),(R (zp false [29,51,57] [] 0 0 (by decide)) u94 94),Z309⟩,⟨(R u70 Z1140 70),(R (zp true [11,47,59] [] 0 0 (by decide)) u124 124),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1731,(R (zp true [35,37,47] [] 0 0 (by decide)) u102 102),Z1731,Z1731⟩,⟨bk113.1.2.1.2.1,(zp false [9,23,30] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨(R Z485 u14 14),(R (zp true [25,31] [32] 0 1 (by decide)) u90 90),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1238,(zp true [14,38,47] [] 0 0 (by decide)),Z1238,Z1238⟩,⟨(R Z1939 u102 102),(zp false [18,23] [46] 0 1 (by decide)),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u56 Z2846 56),(zp false [17,27,57] [] 0 0 (by decide)),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u16 Z782 16),(R (R (zp true [7,21,37] [] 0 0 (by decide)) u22 22) u102 102),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1401,(R (R (zp true [21,28,59] [] 0 0 (by decide)) u22 22) u124 124),Z1401,Z1401⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(zp false [39,63] [40] 1 0 (by decide)),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,⟨Z3264,(zp false [20,27,54] [] 0 0 (by decide)),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z159,(zb 30 2 (by decide)),(zp false [24,39,63] [] 0 0 (by decide)),Z159⟩,⟨Z1022,(R (zp true [11,21,38] [] 0 0 (by decide)) u22 22),Z1022,Z1022⟩,⟨(R Z1594 u63 63),(zp true [26,31,47] [] 0 0 (by decide)),(R Z1594 u63 63),(R Z1594 u63 63)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [3,33,51] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩⟩,⟨⟨Z341,(zb 59 2 (by decide)),(zp false [30,51,57] [] 0 0 (by decide)),Z341⟩,⟨Z1162,(R (zp true [14,21,38] [] 0 0 (by decide)) u22 22),Z1162,Z1162⟩,⟨Z1807,(R (R (R (zp true [38,59,62] [] 0 0 (by decide)) u63 63) u124 124) u127 127),Z1807,Z1807⟩,⟨(R u56 Z2645 56),(R (zp false [9,29,57] [] 0 0 (by decide)) u94 94),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (R (zp true [35,62] [32] 0 1 (by decide)) u63 63) u127 127),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1296,(R (R (zp true [19,22,62] [] 0 0 (by decide)) u63 63) u127 127),Z1296,Z1296⟩,⟨Z2020,(zp false [20,51] [40] 1 0 (by decide)),Z2020,Z2020⟩,⟨(R u56 Z2865 56),(zp false [17,39,51] [] 0 0 (by decide)),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (R (zp true [7,25,37] [] 0 0 (by decide)) u90 90) u102 102),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1422,(R (R (zp true [21,47,59] [] 0 0 (by decide)) u22 22) u124 124),Z1422,Z1422⟩,⟨(R Z2203 u110 110),(zp false [3,9,39] [] 0 0 (by decide)),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z3339,(zp false [20,54,63] [] 0 0 (by decide)),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 15 3 (by decide)),(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),bk65.1.1.1.2.2.1⟩,⟨Z960,(zp true [7,31,47] [] 0 0 (by decide)),Z960,Z960⟩,⟨(R (R Z1462 u90 90) u124 124),(R (R (R (zp true [22,37,62] [] 0 0 (by decide)) u63 63) u102 102) u127 127),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨bk107.1.2.1.2.2.1,(zp false [3,18,54] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩⟩,⟨⟨Z187,(zb 38 0 (by decide)),(zp false [27,39,63] [] 0 0 (by decide)),Z187⟩,⟨Z1042,(zp true [11,26,41] [] 0 0 (by decide)),Z1042,Z1042⟩,⟨Z1627,(R (zp true [28,31,59] [] 0 0 (by decide)) u124 124),Z1627,Z1627⟩,⟨bk113.1.1.1.2.2.2,(zp false [6,24,30] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨(R u16 Z371 16),(zp true [7,47] [32] 0 1 (by decide)),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1187,(zp true [14,26,28] [] 0 0 (by decide)),Z1187,Z1187⟩,⟨Z1866,(zp false [3,63] [46] 0 1 (by decide)),Z1866,Z1866⟩,⟨bk113.2.2.1.1.2.1,(zp false [17,20,33] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨(R Z614 u80 80),(zp true [7,11,35] [] 0 0 (by decide)),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1322,(R (R (zp true [19,31,62] [] 0 0 (by decide)) u63 63) u127 127),Z1322,Z1322⟩,⟨(R u56 Z2052 56),(zp false [23,57] [40] 1 0 (by decide)),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨Z2999,(zp false [18,27,30] [] 0 0 (by decide)),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.1.2 70),(zb 20 0 (by decide)),(zp false [23,39,63] [] 0 0 (by decide)),(R u70 bk65.1.2.1.2.1.2 70)⟩,⟨Z989,(R (R (zp true [7,41,62] [] 0 0 (by decide)) u63 63) u127 127),Z989,Z989⟩,⟨Z1506,(R (zp true [25,31,35] [] 0 0 (by decide)) u90 90),Z1506,Z1506⟩,⟨bk107.2.1.2.1.1,(R (zp false [3,24,29] [] 0 0 (by decide)) u94 94),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),(zb 47 1 (by decide)),(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),(R u78 (R u70 Z275 70) 78)⟩,⟨(R Z1090 u81 81),(R (zp true [11,35,37] [] 0 0 (by decide)) u102 102),(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1660,(R (zp true [31,35,59] [] 0 0 (by decide)) u124 124),Z1660,Z1660⟩,⟨bk49.1.2.2.2.2.2,(zp false [9,17,24] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [14,47] [32] 0 1 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R u56 Z1208 56),(R (zp true [14,31,37] [] 0 0 (by decide)) u102 102),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z1885,(zp false [17,23] [46] 0 1 (by decide)),Z1885,Z1885⟩,⟨Z2829,(zp false [17,24,33] [] 0 0 (by decide)),Z2829,Z2829⟩⟩,⟨⟨(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(R (zp true [7,14,59] [] 0 0 (by decide)) u124 124),(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110)⟩,⟨Z1388,(R (R (zp true [21,25,26] [] 0 0 (by decide)) u22 22) u90 90),Z1388,Z1388⟩,⟨(R u56 Z2068 56),(R (zp false [29,63] [40] 0 0 (by decide)) u94 94),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u126 bk109.2.2.2.1.1 126),(zp false [18,51,63] [] 0 0 (by decide)),(R u126 bk109.2.2.2.1.1 126),(R u126 bk109.2.2.2.1.1 126)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 26 4 (by decide)),(R (zp false [24,29,51] [] 0 0 (by decide)) u94 94),bk65.2.1.1.2.2.2⟩,⟨Z1005,(R (R (zp true [11,14,62] [] 0 0 (by decide)) u63 63) u127 127),Z1005,Z1005⟩,⟨Z1572,(R (R (R (zp true [25,38,62] [] 0 0 (by decide)) u63 63) u90 90) u127 127),Z1572,Z1572⟩,⟨bk109.1.2.1.2.1,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩⟩,⟨⟨Z320,(m.conC 3 (by decide)),(R (zp false [29,53,63] [] 0 0 (by decide)) u94 94),Z320⟩,⟨Z1150,(zp true [14,19,31] [] 0 0 (by decide)),Z1150,Z1150⟩,⟨Z1754,(R (R (zp true [35,41,62] [] 0 0 (by decide)) u63 63) u127 127),Z1754,Z1754⟩,⟨bk49.2.1.1.2.2.2,(zp false [9,24,33] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨(R u78 Z498 78),(R (R (R (zp true [25,62] [32] 0 1 (by decide)) u63 63) u90 90) u127 127),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R Z1249 u120 120),(R (zp true [14,47,59] [] 0 0 (by decide)) u124 124),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z1955,(zp false [18,30] [46] 0 1 (by decide)),Z1955,Z1955⟩,⟨(R u56 Z2850 56),(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u16 Z786 16),(R (R (R (zp true [7,21,62] [] 0 0 (by decide)) u22 22) u63 63) u127 127),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1409,(R (zp true [21,35,47] [] 0 0 (by decide)) u22 22),Z1409,Z1409⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [51,57] [40] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨(R u56 Z3284 56),(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩⟩,⟨⟨⟨Z163,(zb 31 2 (by decide)),(zp false [24,54,57] [] 0 0 (by decide)),Z163⟩,⟨Z1026,(zp true [11,22,31] [] 0 0 (by decide)),Z1026,Z1026⟩,⟨Z1601,(zp true [26,35,47] [] 0 0 (by decide)),Z1601,Z1601⟩,⟨(R u16 Z2455 16),(zp false [3,39,54] [] 0 0 (by decide)),(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨Z345,(zb 59 5 (by decide)),(zp false [30,54,57] [] 0 0 (by decide)),Z345⟩,⟨Z1166,(R (zp true [14,22,25] [] 0 0 (by decide)) u90 90),Z1166,Z1166⟩,⟨bk107.1.1.2.2.2.2,(R (R (R (zp true [47,59,62] [] 0 0 (by decide)) u63 63) u124 124) u127 127),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨Z2652,(zp false [9,51,57] [] 0 0 (by decide)),Z2652,Z2652⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (R (zp true [37,59] [32] 0 1 (by decide)) u102 102) u124 124),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R (R Z1305 u81 81) u90 90),(R (zp true [19,25,35] [] 0 0 (by decide)) u90 90),(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,⟨Z2026,(zp false [20,63] [40] 1 0 (by decide)),Z2026,Z2026⟩,⟨bk113.2.2.2.1.2.2,(zp false [17,51,63] [] 0 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨(R Z906 u22 22),(R (R (R (zp true [7,25,62] [] 0 0 (by decide)) u63 63) u90 90) u127 127),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1426,(R (zp true [22,25,28] [] 0 0 (by decide)) u90 90),Z1426,Z1426⟩,⟨bk43.2.1.1.1.1,(zp false [3,17,24] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z3357,(zp false [23,24,30] [] 0 0 (by decide)),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 17 2 (by decide)),(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),bk65.1.1.2.1.1⟩,⟨Z969,(zp true [7,35,38] [] 0 0 (by decide)),Z969,Z969⟩,⟨Z1466,(R (R (R (zp true [22,59,62] [] 0 0 (by decide)) u63 63) u124 124) u127 127),Z1466,Z1466⟩,⟨bk43.2.1.2.1.2.2,(zp false [3,20,30] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩⟩,⟨⟨Z191,(zb 41 0 (by decide)),(zp false [27,51,63] [] 0 0 (by decide)),Z191⟩,⟨(R Z1064 u22 22),(zp true [11,28,31] [] 0 0 (by decide)),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨(R u16 Z1633 16),(R (R (zp true [28,35,62] [] 0 0 (by decide)) u63 63) u127 127),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨bk113.1.1.2.1.2.1,(zp false [6,27,39] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨(R u70 Z380 70),(zp true [11,31] [32] 0 1 (by decide)),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1191,(zp true [14,26,41] [] 0 0 (by decide)),Z1191,Z1191⟩,⟨Z1873,(R (zp false [6,29] [40] 1 0 (by decide)) u94 94),Z1873,Z1873⟩,⟨bk113.2.2.1.2.2.1,(zp false [17,20,57] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z618,(R (zp true [7,11,59] [] 0 0 (by decide)) u124 124),Z618,Z618⟩,⟨Z1326,(R (R (zp true [19,35,62] [] 0 0 (by decide)) u63 63) u127 127),Z1326,Z1326⟩,⟨Z2056,(R (zp false [24,29] [40] 1 0 (by decide)) u94 94),Z2056,Z2056⟩,⟨(R (R Z3047 u124 124) u127 127),(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.2.1 70),(zb 20 4 (by decide)),(zp false [23,57,63] [] 0 0 (by decide)),(R u70 bk65.1.2.2.1.2.1 70)⟩,⟨Z993,(zp true [11,14,19] [] 0 0 (by decide)),Z993,Z993⟩,⟨(R Z1513 u94 94),(R (zp true [25,31,47] [] 0 0 (by decide)) u90 90),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R Z2294 u124 124),(zp false [3,24,57] [] 0 0 (by decide)),(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨(R u70 Z285 70),(m.conC 10 (by decide)),(R (zp false [29,33,63] [] 0 0 (by decide)) u94 94),(R u70 Z285 70)⟩,⟨(R u70 Z1124 70),(R (R (zp true [11,35,62] [] 0 0 (by decide)) u63 63) u127 127),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨(R (R Z1674 u80 80) u94 94),(R (R (R (zp true [31,37,62] [] 0 0 (by decide)) u63 63) u102 102) u127 127),(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨bk113.1.2.2.1.2.1,(zp false [9,17,39] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (zp true [21,35] [32] 0 1 (by decide)) u22 22),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R u56 Z1220 56),(R (zp true [14,31,59] [] 0 0 (by decide)) u124 124),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z1889,(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),Z1889,Z1889⟩,⟨(R Z2836 u120 120),(zp false [17,24,57] [] 0 0 (by decide)),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨Z750,(zp true [7,19,28] [] 0 0 (by decide)),Z750,Z750⟩,⟨Z1392,(R (R (zp true [21,25,47] [] 0 0 (by decide)) u22 22) u90 90),Z1392,Z1392⟩,⟨Z2084,(zp false [30,51] [40] 1 0 (by decide)),Z2084,Z2084⟩,⟨(R u126 Z3185 126),(zp false [20,23,30] [] 0 0 (by decide)),(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 27 3 (by decide)),(R (zp false [24,29,63] [] 0 0 (by decide)) u94 94),bk65.2.1.1.2.1.2⟩,⟨Z1009,(zp true [11,19,35] [] 0 0 (by decide)),Z1009,Z1009⟩,⟨Z1577,(R (R (zp true [25,47,59] [] 0 0 (by decide)) u90 90) u124 124),Z1577,Z1577⟩,⟨bk45.2.2.1.1.2.1,(R (zp false [3,29,57] [] 0 0 (by decide)) u94 94),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩⟩,⟨⟨Z328,(m.conC 9 (by decide)),(zp false [30,33,39] [] 0 0 (by decide)),Z328⟩,⟨Z1154,(R (zp true [14,19,59] [] 0 0 (by decide)) u124 124),Z1154,Z1154⟩,⟨Z1773,(R (R (R (zp true [37,38,62] [] 0 0 (by decide)) u63 63) u102 102) u127 127),Z1773,Z1773⟩,⟨bk113.2.1.2.1.2.1,(zp false [9,27,30] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z512,(R (zp true [31,37] [32] 0 1 (by decide)) u102 102),Z512,Z512⟩,⟨(R Z1253 u120 120),(R (zp true [19,21,28] [] 0 0 (by decide)) u22 22),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R Z1966 u6 6),(zp false [18,63] [46] 0 1 (by decide)),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R u56 Z2854 56),(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),(R u56 Z2854 56),(R u56 Z2854 56)⟩⟩,⟨⟨(R u16 Z796 16),(R (zp true [7,22,37] [] 0 0 (by decide)) u102 102),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1413,(R (R (zp true [21,37,41] [] 0 0 (by decide)) u22 22) u102 102),Z1413,Z1413⟩,⟨Z2177,(zp false [53,54] [40] 1 0 (by decide)),Z2177,Z2177⟩,⟨Z3318,(R (zp false [20,29,63] [] 0 0 (by decide)) u94 94),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z167,(zb 33 1 (by decide)),(R (zp false [27,29,51] [] 0 0 (by decide)) u94 94),Z167⟩,⟨Z1030,(R (zp true [11,25,26] [] 0 0 (by decide)) u90 90),Z1030,Z1030⟩,⟨Z1609,(R (R (zp true [26,37,59] [] 0 0 (by decide)) u102 102) u124 124),Z1609,Z1609⟩,⟨(R (R Z2484 u80 80) u110 110),(zp false [3,51,63] [] 0 0 (by decide)),(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩⟩,⟨⟨Z349,(m.conC 6 (by decide)),(zp false [33,51,63] [] 0 0 (by decide)),Z349⟩,⟨Z1175,(zp true [14,22,47] [] 0 0 (by decide)),Z1175,Z1175⟩,⟨Z1840,(zp false [3,20] [40] 1 0 (by decide)),Z1840,Z1840⟩,⟨(R (R Z2676 u120 120) u124 124),(zp false [17,18,27] [] 0 0 (by decide)),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R u16 Z577 16),(R (R (zp true [41,62] [16] 0 0 (by decide)) u63 63) u127 127),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1310,(R (R (zp true [19,25,59] [] 0 0 (by decide)) u90 90) u124 124),Z1310,Z1310⟩,⟨Z2034,(zp false [23,27] [46] 0 1 (by decide)),Z2034,Z2034⟩,⟨bk113.2.2.2.2.2.2,(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨Z922,(zp true [7,26,47] [] 0 0 (by decide)),Z922,Z922⟩,⟨Z1430,(zp true [22,26,28] [] 0 0 (by decide)),Z1430,Z1430⟩,⟨bk107.1.2.2.2.2.1,(zp false [3,17,39] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z3385,(zp false [23,24,57] [] 0 0 (by decide)),Z3385,Z3385⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
