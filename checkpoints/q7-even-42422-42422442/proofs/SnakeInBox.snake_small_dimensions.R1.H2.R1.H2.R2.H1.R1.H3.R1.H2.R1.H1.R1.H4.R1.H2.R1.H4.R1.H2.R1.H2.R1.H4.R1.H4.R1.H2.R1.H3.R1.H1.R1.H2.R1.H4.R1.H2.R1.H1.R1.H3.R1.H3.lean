import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s35665 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326211) (lf 1153035864822644772) (lf 57349)) (node (lf 1384489) (lf 131954482479180) (lf 1384489) (lf 1384489)) (node (lf 1581121) (lf 9150449853951027707962) (lf 1581121) (lf 1581121)) (node (lf 942187) (lf 6789032397843495747592) (lf 942187) (lf 942187))) (node (node (lf 110511187370119) (lf 3408193) (lf 8560226092389193351210) (lf 110511187370119)) (node (lf 4094042149) (lf 7822320290746845429784) (lf 4094042149) (lf 4094042149)) (node (lf 119311039013061) (lf 9150666037728258162766) (lf 119311039013061) (lf 119311039013061)) (node (lf 136905372803303) (lf 8781532959386884407304) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 12013707411) (lf 3506545) (lf 1098982770468175932) (lf 12013707411)) (node (lf 16308986035) (lf 927828389892030494) (lf 16308986035) (lf 16308986035)) (node (lf 6510223437) (lf 950352989795991572) (lf 6510223437) (lf 6510223437)) (node (lf 62129856946281) (lf 9002803818478277361676) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10671579283) (lf 102259078152238) (lf 10671579283) (lf 10671579283)) (node (lf 136901614297257) (lf 864793387331960878) (lf 136901614297257) (lf 136901614297257)) (node (lf 8120967257) (lf 1044957720908464176) (lf 8120967257) (lf 8120967257)) (node (lf 974951) (lf 1098956382189092878) (lf 974951) (lf 974951)))) (node (node (node (lf 7158066364012550996100) (lf 3277077) (lf 855775192826740774) (lf 7158066364012550996100)) (node (lf 31339370061833) (lf 7084261376612771282968) (lf 31339370061833) (lf 31339370061833)) (node (lf 17248559289) (lf 9150666026733141884986) (lf 17248559289) (lf 17248559289)) (node (lf 1876069) (lf 6272631650169745866760) (lf 1876069) (lf 1876069))) (node (node (lf 10403029131) (lf 3457357) (lf 882802288551755824) (lf 10403029131)) (node (lf 26941189316623) (lf 756691601904173086) (lf 26941189316623) (lf 26941189316623)) (node (lf 13893197963) (lf 1004417075240370184) (lf 13893197963) (lf 13893197963)) (node (lf 9150666052579048063144) (lf 8707502790911056789516) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 14295408773) (lf 3506557) (lf 1099008059235991612) (lf 14295408773)) (node (lf 134152767963284) (lf 927833887449923624) (lf 134152767963284) (lf 134152767963284)) (node (lf 1728707) (lf 1044957720103157796) (lf 1728707) (lf 1728707)) (node (lf 132507192074417) (lf 1062926485121630220) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1288063580369010702) (lf 900827140072210486) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 11584834534455804051498) (lf 927851479636181038) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 761931) (lf 140751649833016) (lf 761931) (lf 761931)) (node (lf 13872496543862660726840) (lf 792714902304587796) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 10000375941) (lf 3195173) (lf 7231916403891613597738) (lf 10000375941)) (node (lf 128104984289445) (lf 819738698689396760) (lf 128104984289445) (lf 128104984289445)) (node (lf 117111478853765) (lf 8265096213702441074752) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676933) (lf 7010528434717234380808) (lf 15906676933) (lf 15906676933))) (node (node (lf 5301854223) (lf 3490135) (lf 1153035865627951152) (lf 5301854223)) (node (lf 4362477615) (lf 1008893184392413214) (lf 4362477615) (lf 4362477615)) (node (lf 61028197556295) (lf 950360685840629772) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846250155) (lf 8707601870102859120652) (lf 16846250155) (lf 16846250155))) (node (node (lf 6715326495144419672198) (lf 878304192119652376) (lf 8707908145663846449220) (lf 6715326495144419672198)) (node (lf 135802505339063) (lf 8855274917277769089064) (lf 135802505339063) (lf 135802505339063)) (node (lf 729171) (lf 950356289807319082) (lf 729171) (lf 729171)) (node (lf 8892402629997261095088) (lf 1153051256375050252) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1843393) (lf 1080966172666970147) (lf 1843393) (lf 1843393)) (node (lf 4362575931) (lf 1117024657037197358) (lf 4362575931) (lf 4362575931)) (node (lf 1728667) (lf 17181597756) (lf 1728667) (lf 1728667)) (node (lf 16846250171) (lf 6789167521225479897124) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 10134610055) (lf 3195187) (lf 855777391849996330) (lf 10134610055)) (node (lf 129205167022219) (lf 7084387477402337886232) (lf 129205167022219) (lf 129205167022219)) (node (lf 57729259987013) (lf 9150539933640156676168) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911015) (lf 828737102253850632) (lf 16040911015) (lf 16040911015))) (node (node (lf 3288457225) (lf 3309923) (lf 1044936275599523896) (lf 3288457225)) (node (lf 7583834161) (lf 8264979101420431556638) (lf 7583834161) (lf 7583834161)) (node (lf 8781650092566125265038) (lf 1004392886386851854) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7584211051) (lf 7231889365801174908940) (lf 7584211051) (lf 7584211051))) (node (node (lf 12416393365) (lf 900827138461597726) (lf 12416393365) (lf 12416393365)) (node (lf 66524279136297) (lf 1080956277062467624) (lf 66524279136297) (lf 66524279136297)) (node (lf 1728711) (lf 1071972721200316458) (lf 1728711) (lf 1728711)) (node (lf 7852564565) (lf 9002776797980024717326) (lf 7852564565) (lf 7852564565))) (node (node (lf 30239724216359) (lf 1080971125838446656) (lf 30239724216359) (lf 30239724216359)) (node (lf 4228341815) (lf 9150485880549023481910) (lf 4228341815) (lf 4228341815)) (node (lf 1827023) (lf 1062977070374420584) (lf 1827023) (lf 1827023)) (node (lf 141303419248833) (lf 828752495416639524) (lf 141303419248833) (lf 141303419248833))))) (node (node (node (node (lf 1138821) (lf 3178761) (lf 1153051257985663012) (lf 1138821)) (node (lf 57727112241189) (lf 1080977173353726030) (lf 57727112241189) (lf 57727112241189)) (node (lf 35738222010417) (lf 9150485882748046737466) (lf 35738222010417) (lf 35738222010417)) (node (lf 1925349) (lf 7674476113383164837896) (lf 1925349) (lf 1925349))) (node (node (lf 110512261111941) (lf 3547567) (lf 1153049059365027882) (lf 110512261111941)) (node (lf 7315365937) (lf 927825091357147160) (lf 7315365937) (lf 7315365937)) (node (lf 128106595131529) (lf 9150666047623862812768) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835915945) (lf 8781587002582412951560) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 46730922074117) (lf 3408249) (lf 1062957271447273532) (lf 46730922074117)) (node (lf 12416606357) (lf 1116979577060163614) (lf 12416606357) (lf 12416606357)) (node (lf 7583965257) (lf 950373880517230612) (lf 7583965257) (lf 7583965257)) (node (lf 62129856913457) (lf 8707664920497642422284) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12550627467) (lf 109955994992675) (lf 12550627467) (lf 12550627467)) (node (lf 12416524441) (lf 954865381221548078) (lf 12416524441) (lf 12416524441)) (node (lf 8120901657) (lf 1098994319367241776) (lf 8120901657) (lf 8120901657)) (node (lf 16712130743) (lf 1153029266276384782) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 2483101701) (lf 3375385) (lf 1062940778772791334) (lf 2483101701)) (node (lf 97318121824421) (lf 7822131139562495524888) (lf 97318121824421) (lf 97318121824421)) (node (lf 565315) (lf 8265042170506912530496) (lf 565315) (lf 565315)) (node (lf 7047258149) (lf 7231862342004387381256) (lf 7047258149) (lf 7047258149))) (node (node (lf 11476787339) (lf 3408207) (lf 1071953475719888944) (lf 11476787339)) (node (lf 61026184060943) (lf 7379454321087469649950) (lf 61026184060943) (lf 61026184060943)) (node (lf 59928820162629) (lf 140752454746120) (lf 59928820162629) (lf 59928820162629)) (node (lf 9150666052578913616040) (lf 6493920523659648335884) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 2080563219) (lf 3408255) (lf 7674728344649111994430) (lf 2080563219)) (node (lf 34638441930791) (lf 1116985074618056744) (lf 34638441930791) (lf 34638441930791)) (node (lf 64327135043605) (lf 140751649669156) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419347177) (lf 7674701295563557027852) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12819095703) (lf 1008906378532118582) (lf 12819095703) (lf 12819095703)) (node (lf 138001528610995) (lf 113254932774958) (lf 138001528610995) (lf 138001528610995)) (node (lf 614427) (lf 116011630624828) (lf 614427) (lf 614427)) (node (lf 141303956299961) (lf 1062930883168141332) (lf 141303956299961) (lf 141303956299961)))) (node (node (node (lf 13221666949) (lf 3162407) (lf 8781442906086034505770) (lf 13221666949)) (node (lf 101716705222793) (lf 83567984361496) (lf 101716705222793) (lf 101716705222793)) (node (lf 1026930679425286276) (lf 9150593972437638709312) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15369543845) (lf 8707628889501600137224) (lf 15369543845) (lf 15369543845))) (node (node (lf 81605370723245044522893318) (lf 3440987) (lf 9003074054247129382960) (lf 81605370723245044522893318)) (node (lf 4362477615) (lf 7084369466302363254814) (lf 4362477615) (lf 4362477615)) (node (lf 12322920481182758551566) (lf 1004407179904008204) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7584194661) (lf 6272640659568023879692) (lf 7584194661) (lf 7584194661))) (node (node (lf 31337759285257) (lf 927848735823216664) (lf 8781713142954398154832) (lf 31337759285257)) (node (lf 105015642742935) (lf 7600923341861002149928) (lf 105015642742935) (lf 105015642742935)) (node (lf 680007) (lf 1004403883382341674) (lf 680007) (lf 680007)) (node (lf 7852679219) (lf 666610814203101198) (lf 7852679219) (lf 7852679219))) (node (node (lf 352291) (lf 900825489529700416) (lf 352291) (lf 352291)) (node (lf 35738356244535) (lf 8264979114614571089974) (lf 35738356244535) (lf 35738356244535)) (node (lf 9224371956932425629850) (lf 1071979319612260414) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 208914994790492) (lf 7674611236765148987428) (lf 208914994790492) (lf 208914994790492)))) (node (node (node (lf 13356032135) (lf 3424567) (lf 1062942977796046890) (lf 13356032135)) (node (lf 1053944578863022218) (lf 8264979098121896673304) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 44535120437257) (lf 1008919572671742028) (lf 44535120437257) (lf 44535120437257)) (node (lf 1908841) (lf 1153022668803866632) (lf 1908841) (lf 1908841))) (node (node (lf 5435924489) (lf 3228009) (lf 1153025970560024632) (lf 5435924489)) (node (lf 16107700401) (lf 864777994974527518) (lf 16107700401) (lf 16107700401)) (node (lf 53331750412365) (lf 950356287928270862) (lf 53331750412365) (lf 53331750412365)) (node (lf 7449960527) (lf 8781415867995595816972) (lf 7449960527) (lf 7449960527))) (node (node (lf 14563877001) (lf 1008913529518686238) (lf 14563877001) (lf 14563877001)) (node (lf 66524816023577) (lf 8855392010868080934952) (lf 66524816023577) (lf 66524816023577)) (node (lf 2023647) (lf 140752455024682) (lf 2023647) (lf 2023647)) (node (lf 16443662549) (lf 7674638246268285353998) (lf 16443662549) (lf 16443662549))) (node (node (lf 88859811084653856798556166) (lf 927851479636181059) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 34638307647519) (lf 8265069186607118663734) (lf 34638307647519) (lf 34638307647519)) (node (lf 1585320401323098192) (lf 1071986467847127148) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 141303352131776) (lf 855774093315112996) (lf 141303352131776) (lf 141303352131776))))) (node (node (node (node (lf 1138823) (lf 3293455) (lf 1153014974235623462) (lf 1138823)) (node (lf 31338833174537) (lf 1117009268907638868) (lf 31338833174537) (lf 31338833174537)) (node (lf 1441187619047669808) (lf 8265069188806141919290) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1925351) (lf 6493893499862860808200) (lf 1925351) (lf 1925351))) (node (node (lf 900812293645844612) (lf 3293509) (lf 1153055656434892842) (lf 900812293645844612)) (node (lf 7315169293) (lf 1116976278525280280) (lf 7315169293) (lf 7315169293)) (node (lf 7969930299079227113608) (lf 950352988990685192) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132506789388457) (lf 1153051256106614792) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1243039678253408260) (lf 3506553) (lf 1062963868517138492) (lf 1243039678253408260)) (node (lf 16443138197) (lf 9150539910550412492830) (lf 16443138197) (lf 16443138197)) (node (lf 132506252353743) (lf 1004396186398179364) (lf 132506252353743) (lf 132506252353743)) (node (lf 13577312605488510992432) (lf 7231952416195958210572) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1220749) (lf 116561319460910) (lf 1220749) (lf 1220749)) (node (lf 136901614182553) (lf 900825483422728238) (lf 136901614182553) (lf 136901614182553)) (node (lf 14564368537) (lf 950373882530496562) (lf 14564368537) (lf 14564368537)) (node (lf 2039929) (lf 1153051256509267982) (lf 2039929) (lf 2039929)))) (node (node (node (lf 4630618117) (lf 3522841) (lf 8560226090190170095654) (lf 4630618117)) (node (lf 101716705222823) (lf 756688303369289752) (lf 101716705222823) (lf 101716705222823)) (node (lf 1613893) (lf 954868679756578880) (lf 1613893) (lf 1613893)) (node (lf 7852564549) (lf 6494001586253917896712) (lf 7852564549) (lf 7852564549))) (node (node (lf 7453250302387237781643) (lf 3539279) (lf 8707718983484380266544) (lf 7453250302387237781643)) (node (lf 34637770743823) (lf 9150341752166807830558) (lf 34637770743823) (lf 34637770743823)) (node (lf 100344827939109294114947140) (lf 1004392886252634124) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449960491) (lf 6125057699778824273932) (lf 7449960491) (lf 7449960491))) (node (node (lf 10671562903) (lf 3539327) (lf 8707908142365311565886) (lf 10671562903)) (node (lf 93696104730989123407855638) (lf 7822239234749645635624) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704738771141) (lf 1004399485067329574) (lf 134704738771141) (lf 134704738771141)) (node (lf 141303419347121) (lf 8707745985290935238668) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 8191210140077751713934) (lf 1116999922186387510) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 138001260109995) (lf 136347495530542) (lf 138001260109995) (lf 138001260109995)) (node (lf 1810635) (lf 127558314950716) (lf 1810635) (lf 1810635)) (node (lf 141303956054201) (lf 1153051256911921172) (lf 141303956054201) (lf 141303956054201)))) (node (node (node (lf 1006706695) (lf 3326247) (lf 7010564482205951082538) (lf 1006706695)) (node (lf 8560118009301034123428) (lf 1116976278525034520) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5302198343) (lf 1008916274136842312) (lf 5302198343) (lf 5302198343)) (node (lf 7047274535) (lf 7010555456314998652936) (lf 7047274535) (lf 7047274535))) (node (node (lf 927828394254614662) (lf 3440993) (lf 1062947375842558002) (lf 927828394254614662)) (node (lf 401449) (lf 8264961087021922041886) (lf 401449) (lf 401449)) (node (lf 114912858300559) (lf 1044957718492545036) (lf 114912858300559) (lf 114912858300559)) (node (lf 893005) (lf 8707610877302113878028) (lf 893005) (lf 893005))) (node (node (lf 10330573028832560988180) (lf 1116999920173121560) (lf 1153055658985029712) (lf 10330573028832560988180)) (node (lf 9076653869361651925142) (lf 9150449844055423057960) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 581655) (lf 1004407181917274154) (lf 581655) (lf 581655)) (node (lf 16443662515) (lf 747675607495917582) (lf 16443662515) (lf 16443662515))) (node (node (lf 1400995) (lf 105564055633984) (lf 1400995) (lf 1400995)) (node (lf 35738356211759) (lf 7600923349557583544374) (lf 35738356211759) (lf 35738356211759)) (node (lf 794717) (lf 1062965523690389572) (lf 794717) (lf 794717)) (node (lf 25636552814) (lf 1153014974101405732) (lf 25636552814) (lf 25636552814)))) (node (node (node (lf 2751537159) (lf 3277113) (lf 7231979454286396899370) (lf 2751537159)) (node (lf 3288686605) (lf 864774696439644184) (lf 3288686605) (lf 3288686605)) (node (lf 99135164195684672269221896) (lf 1080980466318344268) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 62129453998121) (lf 1062924286098374664) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1225023080049508360) (lf 3162479) (lf 8560226100085774745656) (lf 1225023080049508360)) (node (lf 11289668611578869858322) (lf 8855301933377975222302) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 5436465225) (lf 122605076447246) (lf 5436465225) (lf 5436465225)) (node (lf 132507192090831) (lf 6789194529629104635916) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1269787) (lf 900812289282998307) (lf 1269787) (lf 1269787)) (node (lf 11511308765289750265880) (lf 9150666016837537234984) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 2023575) (lf 116010288382000) (lf 2023575) (lf 2023575)) (node (lf 16443547861) (lf 1153018271159943182) (lf 16443547861) (lf 16443547861))) (node (node (lf 127005875314855) (lf 954873085252239432) (lf 127005875314855) (lf 127005875314855)) (node (lf 106115691405495) (lf 8855446061760190873654) (lf 106115691405495) (lf 106115691405495)) (node (lf 17248821469) (lf 140753327775852) (lf 17248821469) (lf 17248821469)) (node (lf 3187075) (lf 1071946878650122276) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204363) (lf 3490065) (lf 8560081975002093977638) (lf 1204363)) (node (lf 57727649128485) (lf 1117024659922944112) (lf 57727649128485) (lf 57727649128485)) (node (lf 12953575601) (lf 8855392020763685584954) (lf 12953575601) (lf 12953575601)) (node (lf 1925315) (lf 8559928836122088685576) (lf 1925315) (lf 1925315))) (node (node (lf 1138699) (lf 3457353) (lf 828759092486406192) (lf 1138699)) (node (lf 26941189349415) (lf 9150539907251877609496) (lf 26941189349415) (lf 26941189349415)) (node (lf 8560262142083443753096) (lf 116007604027400) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136905372803273) (lf 6272532573176966791180) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 14295441557) (lf 3391869) (lf 1071984262045827132) (lf 14295441557)) (node (lf 101167016476820) (lf 819747494782418984) (lf 101167016476820) (lf 101167016476820)) (node (lf 131956429430990) (lf 116009483075620) (lf 131956429430990) (lf 131956429430990)) (node (lf 141303419363565) (lf 855760899175579660) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 120956615032972) (lf 878304194132918326) (lf 120956615032972) (lf 120956615032972)) (node (lf 34638710399019) (lf 1008911876090232878) (lf 34638710399019) (lf 34638710399019)) (node (lf 16711885001) (lf 122607895019576) (lf 16711885001) (lf 16711885001)) (node (lf 66527500640313) (lf 765693304540315668) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 9463472261) (lf 3473695) (lf 6567833617236861780010) (lf 9463472261)) (node (lf 128105521160359) (lf 7600815246673852039192) (lf 128105521160359) (lf 128105521160359)) (node (lf 97926681079912863791333380) (lf 7822347334334842257472) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443580645) (lf 8560036922513145774088) (lf 16443580645) (lf 16443580645))) (node (node (lf 1171471) (lf 3473749) (lf 8560172052492199690288) (lf 1171471)) (node (lf 61027123585063) (lf 900806791724908574) (lf 61027123585063) (lf 61027123585063)) (node (lf 100344827939107644646129676) (lf 1004396184787566604) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15906726059) (lf 738667308729532428) (lf 15906726059) (lf 15906726059))) (node (node (lf 12282159251) (lf 878288798956634136) (lf 1153051259730493502) (lf 12282159251)) (node (lf 101717107957911) (lf 7084387486198430908456) (lf 101717107957911) (lf 101717107957911)) (node (lf 8117540287063797563540) (lf 1062965521677123622) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132506789224625) (lf 1153035863212032012) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12953313433) (lf 107214866579514) (lf 12953313433) (lf 12953313433)) (node (lf 1126004372998013082) (lf 1080980466318344238) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 2056415) (lf 130856044576828) (lf 2056415) (lf 2056415)) (node (lf 9187586568371679461560) (lf 7231871364596804927524) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 9597689991) (lf 3391789) (lf 828755793951522858) (lf 9597689991)) (node (lf 8560118009301034107016) (lf 819738700165857304) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 15503843527) (lf 8265069196502723313736) (lf 15503843527) (lf 15503843527)) (node (lf 16577798375) (lf 8707655911099364409352) (lf 16577798375) (lf 16577798375))) (node (node (lf 927828394254614662) (lf 3539297) (lf 1153051258925187122) (lf 927828394254614662)) (node (lf 925745) (lf 7379535385880762466334) (lf 925745) (lf 925745)) (node (lf 131405532717199) (lf 1098994316951322636) (lf 131405532717199) (lf 131405532717199)) (node (lf 16108069098) (lf 6567806579146423091212) (lf 16108069098) (lf 16108069098))) (node (node (lf 10268893321) (lf 878301993499017246) (lf 1153055660864077932) (lf 10268893321)) (node (lf 35737953558569) (lf 8265042157312772997160) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827033) (lf 1044951123436044330) (lf 1827033) (lf 1827033)) (node (lf 2007157) (lf 7010528438015769264142) (lf 2007157) (lf 2007157))) (node (node (lf 11342749829) (lf 954870336271843392) (lf 11342749829) (lf 11342749829)) (node (lf 4362592303) (lf 900819986133090358) (lf 4362592303) (lf 4362592303)) (node (lf 15101305045) (lf 1062972121565462608) (lf 15101305045) (lf 15101305045)) (node (lf 210014640652350) (lf 8560081973902582349860) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 4899282953) (lf 3506491) (lf 7674728333653995716650) (lf 4899282953)) (node (lf 7315218469) (lf 8855301930079440338968) (lf 7315218469) (lf 7315218469)) (node (lf 110514274869385) (lf 1117024657037197388) (lf 110514274869385) (lf 110514274869385)) (node (lf 108807456308923179341512744) (lf 7674701293364533772296) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1225023082331209736) (lf 3375473) (lf 1153055657374416952) (lf 1225023082331209736)) (node (lf 12550856883) (lf 7822320294045380313118) (lf 12550856883) (lf 12550856883)) (node (lf 53331750395977) (lf 1062972117136277518) (lf 53331750395977) (lf 53331750395977)) (node (lf 131957436268750) (lf 7674638245168773726220) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 1302683) (lf 1008898681950502947) (lf 1302683) (lf 1302683)) (node (lf 12416639129) (lf 100060658843694) (lf 12416639129) (lf 12416639129)) (node (lf 5973385289) (lf 950367285326413872) (lf 5973385289) (lf 5973385289)) (node (lf 991351) (lf 936826793187835918) (lf 991351) (lf 991351))) (node (node (lf 1035927981128999074) (lf 1117002671837872200) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 864796144299327646) (lf 7600923351756606799930) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 9445746397716005191888) (lf 5239505895649074839560) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3260675) (lf 7674728330355460833316) (lf 3260675) (lf 3260675)))))) (node (node (node (node (node (lf 155655) (lf 3350935) (lf 8707908128071660404772) (lf 155655)) (node (lf 26940786663461) (lf 136352529055820) (lf 26940786663461) (lf 26940786663461)) (node (lf 35738356260921) (lf 7600959380553625829434) (lf 35738356260921) (lf 35738356260921)) (node (lf 942147) (lf 630578718649188360) (lf 942147) (lf 942147))) (node (node (lf 110512261111943) (lf 3440961) (lf 8707800044979138199594) (lf 110512261111943)) (node (lf 3288637453) (lf 8265042148516679974936) (lf 3288637453) (lf 3288637453)) (node (lf 128107132035269) (lf 8855446078252865290324) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789404873) (lf 1153029265873731592) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7748434236364146507923) (lf 3178869) (lf 140750239547452) (lf 7748434236364146507923)) (node (lf 133603213631667) (lf 954849988058906654) (lf 133603213631667) (lf 133603213631667)) (node (lf 7583965261) (lf 950356288330924052) (lf 7583965261) (lf 7583965261)) (node (lf 62129856946257) (lf 1153018271025725452) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10671579275) (lf 107214866432046) (lf 10671579275) (lf 10671579275)) (node (lf 136901614297241) (lf 900822184887795758) (lf 136901614297241) (lf 136901614297241)) (node (lf 6510288921) (lf 1062965522348212272) (lf 6510288921) (lf 6510288921)) (node (lf 974903) (lf 140747018305550) (lf 974903) (lf 974903)))) (node (node (node (lf 1089541) (lf 3293461) (lf 882796790993616934) (lf 1089541)) (node (lf 57728186064937) (lf 7379409281792660979736) (lf 57728186064937) (lf 57728186064937)) (node (lf 17248559281) (lf 900825483691229248) (lf 17248559281) (lf 17248559281)) (node (lf 7315726437) (lf 6493992579054663139336) (lf 7315726437) (lf 7315726437))) (node (node (lf 11476770955) (lf 3490125) (lf 936845484885508144) (lf 11476770955)) (node (lf 61026184060967) (lf 6715371534432717832222) (lf 61026184060967) (lf 61026184060967)) (node (lf 1053955576127045770) (lf 1044957718224109576) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8855486620552901755048) (lf 8781289767206029213708) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1237015) (lf 3539325) (lf 140753326932028) (lf 1237015)) (node (lf 1499191) (lf 954855485616799784) (lf 1499191) (lf 1499191)) (node (lf 1990867) (lf 1062965521542905892) (lf 1990867) (lf 1990867)) (node (lf 141303419363537) (lf 1071933684510588940) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1288063580368977934) (lf 107214598144054) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 11584834534455804051482) (lf 1008916274136809518) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 761883) (lf 140752455139384) (lf 761883) (lf 761883)) (node (lf 13872496542763149099064) (lf 8707655917696434176020) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 11074117765) (lf 3260709) (lf 7674638261661448142890) (lf 11074117765)) (node (lf 101716168319113) (lf 837753097467314200) (lf 101716168319113) (lf 101716168319113)) (node (lf 125907571875973) (lf 8855392024062220468288) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906676901) (lf 7231889363602151653384) (lf 15906676901) (lf 15906676901))) (node (node (lf 5301985295) (lf 3539287) (lf 8707908134668730171440) (lf 5301985295)) (node (lf 401455) (lf 1080950779504082974) (lf 401455) (lf 401455)) (node (lf 61028197523471) (lf 1004403881369075724) (lf 61028197523471) (lf 61028197523471)) (node (lf 15772246187) (lf 8781388846397831544844) (lf 15772246187) (lf 15772246187))) (node (node (lf 1253401) (lf 878307490654584856) (lf 1153051260133146692) (lf 1253401)) (node (lf 101717107859607) (lf 9150422822457658785832) (lf 101717107859607) (lf 101717107859607)) (node (lf 729159) (lf 1004399485335765034) (lf 729159) (lf 729159)) (node (lf 9445818464107209818288) (lf 1153055654421626892) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 123158188507288) (lf 1080966172667043898) (lf 123158188507288) (lf 123158188507288)) (node (lf 499771) (lf 7084387493895012302902) (lf 499771) (lf 499771)) (node (lf 2056395) (lf 17181696060) (lf 2056395) (lf 2056395)) (node (lf 138004951548090) (lf 765702100633337892) (lf 138004951548090) (lf 138004951548090)))) (node (node (node (lf 11208351879) (lf 3277107) (lf 882798990016872490) (lf 11208351879)) (node (lf 102266058326154) (lf 7379535382582227583000) (lf 102266058326154) (lf 102266058326154)) (node (lf 57729796874311) (lf 8855446071655795523656) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577781927) (lf 7674674271766769500168) (lf 16577781927) (lf 16577781927))) (node (node (lf 5435940873) (lf 3342691) (lf 1062950674377441336) (lf 5435940873)) (node (lf 132504104607913) (lf 8855274911780210950174) (lf 132504104607913) (lf 132504104607913)) (node (lf 8781650092016033906830) (lf 1004393985898496014) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584211023) (lf 7674611223571009454092) (lf 7584211023) (lf 7584211023))) (node (node (lf 14563877013) (lf 107212987531294) (lf 14563877013) (lf 14563877013)) (node (lf 66524279136281) (lf 1116985074618302504) (lf 66524279136281) (lf 66524279136281)) (node (lf 2023635) (lf 1071979318270083114) (lf 2023635) (lf 2023635)) (node (lf 13724918087124272316500) (lf 792711603769704462) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 56628540203047) (lf 1116999922857476160) (lf 56628540203047) (lf 56628540203047)) (node (lf 34638576082975) (lf 954863182198439990) (lf 34638576082975) (lf 34638576082975)) (node (lf 1826975) (lf 1099005866588143720) (lf 1826975) (lf 1826975)) (node (lf 141303889133792) (lf 8560118002699601379364) (lf 141303889133792) (lf 141303889133792))))) (node (node (node (node (lf 1204357) (lf 3211529) (lf 1153055656032239652) (lf 1204357)) (node (lf 31339370061863) (lf 1117005970372755534) (lf 31339370061863) (lf 31339370061863)) (node (lf 11806208975238779568176) (lf 1008908577555447866) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990885) (lf 8707493781512778776584) (lf 1990885) (lf 1990885))) (node (node (lf 110512261243017) (lf 3178821) (lf 8781713122063677227050) (lf 110512261243017)) (node (lf 7315267597) (lf 954846689524023320) (lf 7315267597) (lf 7315267597)) (node (lf 119311039013001) (lf 1004379691844468744) (lf 119311039013001) (lf 119311039013001)) (node (lf 128108608430249) (lf 9002947931467330224136) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1243006692703223812) (lf 3424633) (lf 1071964470836232252) (lf 1243006692703223812)) (node (lf 16443187379) (lf 9150512888952648220702) (lf 16443187379) (lf 16443187379)) (node (lf 7584096337) (lf 1062965520469164052) (lf 7584096337) (lf 7584096337)) (node (lf 62129722695761) (lf 1153019370537369612) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1269909) (lf 109964249595950) (lf 1269909) (lf 1269909)) (node (lf 16711622825) (lf 1008908577555300398) (lf 16711622825) (lf 16711622825)) (node (lf 15101272277) (lf 140751649767472) (lf 15101272277) (lf 15101272277)) (node (lf 16577880247) (lf 8781587005880947834894) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 4630585349) (lf 3408153) (lf 1071947978161750054) (lf 4630585349)) (node (lf 101716168335525) (lf 8264852997332330070040) (lf 101716168335525) (lf 101716168335525)) (node (lf 1614019) (lf 8855337980866691924032) (lf 1614019) (lf 1614019)) (node (lf 7852630117) (lf 7674584199774221926408) (lf 7852630117) (lf 7852630117))) (node (node (lf 13624270987) (lf 3440975) (lf 1098975073886765104) (lf 13624270987)) (node (lf 34637770743847) (lf 7822176178857304195102) (lf 34637770743847) (lf 34637770743847)) (node (lf 44535388872717) (lf 950337596096102412) (lf 44535388872717) (lf 44535388872717)) (node (lf 1925227) (lf 666609714691473420) (lf 1925227) (lf 1925227))) (node (node (lf 3691241495) (lf 3441023) (lf 8560172060188781084734) (lf 3691241495)) (node (lf 34638307680295) (lf 6863008542915004121128) (lf 34638307680295) (lf 34638307680295)) (node (lf 102762974726248130400632900) (lf 140752454975524) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507057856721) (lf 8707718963693170966540) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12819095695) (lf 1008913531129298998) (lf 12819095695) (lf 12819095695)) (node (lf 105015911211163) (lf 116553870311470) (lf 105015911211163) (lf 105015911211163)) (node (lf 1558296054108602394) (lf 116012436029500) (lf 1558296054108602394) (lf 1558296054108602394)) (node (lf 141303956283625) (lf 140747420958740) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 13221798021) (lf 3211559) (lf 9002803834970951778346) (lf 13221798021)) (node (lf 128105521225897) (lf 954846689523777560) (lf 128105521225897) (lf 128105521225897)) (node (lf 8412670170696942895236) (lf 9150666030031676768320) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892455) (lf 1153014972222357512) (lf 1892455) (lf 1892455))) (node (node (lf 113810124955787) (lf 3318163) (lf 1153051258790969392) (lf 113810124955787)) (node (lf 62126769446959) (lf 7379517371482252951582) (lf 62126769446959) (lf 62126769446959)) (node (lf 12322920481182758518798) (lf 950367282910494732) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 7584194637) (lf 6494001588452941152268) (lf 7584194637) (lf 7584194637))) (node (node (lf 48932092846101) (lf 954870333587488792) (lf 9003074071839315427408) (lf 48932092846101)) (node (lf 135802505322663) (lf 7822284270745919422504) (lf 135802505322663) (lf 135802505322663)) (node (lf 974931) (lf 116009885728810) (lf 974931) (lf 974931)) (node (lf 7986896947) (lf 6272631653468280750094) (lf 7986896947) (lf 7986896947))) (node (node (lf 417827) (lf 900825483422752832) (lf 417827) (lf 417827)) (node (lf 35738356244527) (lf 9150422830154240180278) (lf 35738356244527) (lf 35738356244527)) (node (lf 1810525) (lf 140751649882174) (lf 1810525) (lf 1810525)) (node (lf 208914994790460) (lf 8560054952304818077732) (lf 208914994790460) (lf 208914994790460)))) (node (node (node (lf 7305658333200028598407) (lf 3522871) (lf 1071950177185005610) (lf 7305658333200028598407)) (node (lf 1053944578863022218) (lf 8855274908481676066840) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 57729259970569) (lf 1080977167783411788) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642341) (lf 882780298319200264) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5436219405) (lf 3260777) (lf 7674728341350577111096) (lf 5436219405)) (node (lf 131954281685160) (lf 7600923336363444011038) (lf 131954281685160) (lf 131954281685160)) (node (lf 62127843434573) (lf 1004399483456716814) (lf 62127843434573) (lf 62127843434573)) (node (lf 7449960495) (lf 9002776796880513089548) (lf 7449960495) (lf 7449960495))) (node (node (lf 14564139161) (lf 1080971123556745246) (lf 14564139161) (lf 14564139161)) (node (lf 66524279021593) (lf 9150539916047970631720) (lf 66524279021593) (lf 66524279021593)) (node (lf 1826967) (lf 950357389721616432) (lf 1826967) (lf 1826967)) (node (lf 136905641205973) (lf 8707655914397899292686) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 88859811120682653817520134) (lf 927851487487967304) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4228309039) (lf 8265096208204882935862) (lf 4228309039) (lf 4228309039)) (node (lf 193520556802136) (lf 1071986468652433516) (lf 193520556802136) (lf 193520556802136)) (node (lf 1157561459784024256) (lf 936838887815741476) (lf 1157561459784024256) (lf 1157561459784024256))))) (node (node (node (node (lf 1204359) (lf 3375377) (lf 6789194543922755797030) (lf 1204359)) (node (lf 57728185999399) (lf 1080987066810892384) (lf 57728185999399) (lf 57728185999399)) (node (lf 1441187618913452080) (lf 8855364999165921312826) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1990887) (lf 6789041405042750504968) (lf 1990887) (lf 1990887))) (node (node (lf 7379454317793297612932) (lf 3342661) (lf 801737494722134064) (lf 7379454317793297612932)) (node (lf 7315365901) (lf 9150512885654113337368) (lf 7315365901) (lf 7315365901)) (node (lf 8560226109437932765320) (lf 1004396184519131144) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136904835899593) (lf 1153055654153191432) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10268876947) (lf 3187075) (lf 1071971067906097212) (lf 10268876947)) (node (lf 12416491669) (lf 8855446048566051340318) (lf 12416491669) (lf 12416491669)) (node (lf 132506252353737) (lf 950356289404665892) (lf 132506252353737) (lf 132506252353737)) (node (lf 13577312605488510795824) (lf 7674674273965792755724) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1810581) (lf 123158389325870) (lf 1810581) (lf 1810581)) (node (lf 9150449853405433495704) (lf 105558217064494) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 15101272265) (lf 1062965522482430002) (lf 15101272265) (lf 15101272265)) (node (lf 66528440295481) (lf 9003083042754686468110) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 2483200005) (lf 3359007) (lf 8707800042780114944038) (lf 2483200005)) (node (lf 97318121824393) (lf 6715371531134182948888) (lf 97318121824393) (lf 97318121824393)) (node (lf 46734412161093) (lf 1008911876090331200) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564517) (lf 6789149491433807593480) (lf 7852564517) (lf 7852564517))) (node (node (lf 1155085) (lf 3375445) (lf 8781505959779352690736) (lf 1155085)) (node (lf 61027123585067) (lf 819741997224280094) (lf 61027123585067) (lf 61027123585067)) (node (lf 100344237589254090412032012) (lf 950350790235832332) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040960235) (lf 6272631652368769122316) (lf 16040960235) (lf 16040960235))) (node (node (lf 10268893319) (lf 13086605347) (lf 8781695118660283990078) (lf 10268893319)) (node (lf 93696104703966975552176150) (lf 8264961092519480180776) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 134705007206597) (lf 1004403883113906214) (lf 134705007206597) (lf 134705007206597)) (node (lf 132507057660081) (lf 1153029266142167052) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1302681) (lf 864793393975787578) (lf 1302681) (lf 1302681)) (node (lf 855786745484361882) (lf 1080977167783411758) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 2056413) (lf 129749620514876) (lf 2056413) (lf 2056413)) (node (lf 9445854497302812360920) (lf 6494001601647080685604) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 2617319431) (lf 3195179) (lf 8560090984400371990570) (lf 2617319431)) (node (lf 8560081976655523119240) (lf 6863008534118911098904) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 13893181639) (lf 1080973869248512072) (lf 13893181639) (lf 13893181639)) (node (lf 7449927719) (lf 7231916385199915925512) (lf 7449927719) (lf 7449927719))) (node (node (lf 113259295359110) (lf 3473761) (lf 140749434224690) (lf 113259295359110)) (node (lf 7583703081) (lf 8855256897381701435422) (lf 7583703081) (lf 7583703081)) (node (lf 114912858267791) (lf 1062965519932293132) (lf 114912858267791) (lf 114912858267791)) (node (lf 131957302051044) (lf 8781397853597086302220) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 10330573028832560988168) (lf 878294296917508126) (lf 1153051262549065832) (lf 10330573028832560988168)) (node (lf 9076626847213796245654) (lf 900812289551695912) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 974871) (lf 950367284923760682) (lf 974871) (lf 974871)) (node (lf 16577880243) (lf 8707610878401625505806) (lf 16577880243) (lf 16577880243))) (node (node (lf 1466531) (lf 105558217089088) (lf 1466531) (lf 1466531)) (node (lf 35738356211743) (lf 8265006136212335362102) (lf 35738356211743) (lf 35738356211743)) (node (lf 6241820749) (lf 140751649931332) (lf 6241820749) (lf 6241820749)) (node (lf 25636552766) (lf 6789194542823244169252) (lf 25636552766) (lf 25636552766)))) (node (node (node (lf 22541666164743) (lf 3309881) (lf 8560145027595900534826) (lf 22541666164743)) (node (lf 7315267627) (lf 7600923333064909127704) (lf 7315267627) (lf 7315267627)) (node (lf 99135754527527676485877768) (lf 1117009263874179148) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66527500509225) (lf 1071931485487333384) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 10035389090457404407816) (lf 3244399) (lf 8707800052675719594040) (lf 10035389090457404407816)) (node (lf 11289920815357227327522) (lf 9150449838557864919070) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 62128917192783) (lf 1004407180038225934) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192058063) (lf 792710504258076684) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 2080595987) (lf 900827139132686376) (lf 2080595987) (lf 2080595987)) (node (lf 11511308769138242289688) (lf 837769590141796398) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 9076798002143725928598) (lf 122607358148656) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1117027414004498644) (lf 1153019370671587342) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 127004935774343) (lf 1008916274136809507) (lf 127004935774343) (lf 127004935774343)) (node (lf 105015911309471) (lf 9150593966940080570422) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101272273) (lf 140753327874156) (lf 15101272273) (lf 15101272273)) (node (lf 3195139) (lf 1098968476816998436) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1335435) (lf 3522833) (lf 8707655927592038826022) (lf 1335435)) (node (lf 31338833158153) (lf 6198817661073102192664) (lf 31338833158153) (lf 31338833158153)) (node (lf 141300197744817) (lf 9150539925943575281722) (lf 141300197744817) (lf 141300197744817)) (node (lf 1925283) (lf 1152999579059339272) (lf 1925283) (lf 1925283))) (node (node (lf 2885787659) (lf 3375437) (lf 8560118009296671146032) (lf 2885787659)) (node (lf 26941189349391) (lf 8855446045267516456984) (lf 26941189349391) (lf 26941189349391)) (node (lf 1663051) (lf 122604673794056) (lf 1663051) (lf 1663051)) (node (lf 136905372803241) (lf 6493893502061884063756) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 117108257235077) (lf 3416479) (lf 1099005860212703292) (lf 117108257235077)) (node (lf 134152768077988) (lf 837761893560336424) (lf 134152768077988) (lf 134152768077988)) (node (lf 131956429430984) (lf 122606552842276) (lf 131956429430984) (lf 131956429430984)) (node (lf 132507192107217) (lf 882782497342455820) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1302559) (lf 878307492667850806) (lf 1302559) (lf 1302559)) (node (lf 34638710399003) (lf 1080969471201902638) (lf 34638710399003) (lf 34638710399003)) (node (lf 14564270233) (lf 1004407182856798264) (lf 14564270233) (lf 14564270233)) (node (lf 13872496543863466164312) (lf 7010528441314304147476) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 10000343173) (lf 3490079) (lf 6789194546121779052586) (lf 10000343173)) (node (lf 128104447402121) (lf 7822176175558769311768) (lf 128104447402121) (lf 128104447402121)) (node (lf 97926681115941660810297348) (lf 8265069192104676802624) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241477) (lf 6494019600652427411464) (lf 15638241477) (lf 15638241477))) (node (node (lf 2080497675) (lf 3490133) (lf 8707746005082144538672) (lf 2080497675)) (node (lf 61026049777679) (lf 86866519244830) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939109294114897932) (lf 950356287794053132) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16846282987) (lf 7010501415318493364236) (lf 16846282987) (lf 16846282987))) (node (node (lf 10671546503) (lf 878294296514854936) (lf 1153052359242137662) (lf 10671546503)) (node (lf 135802102669491) (lf 7600896320263237877800) (lf 135802102669491) (lf 135802102669491)) (node (lf 9003002018649834406036) (lf 1071979318001647654) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 141303419117745) (lf 8707908114877520871436) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 15100797081) (lf 927848738104918074) (lf 15100797081) (lf 15100797081)) (node (lf 1126002723126591642) (lf 1117009263874179118) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1826971) (lf 130856849883196) (lf 1826971) (lf 1826971)) (node (lf 9445854497302006923448) (lf 7674593222366639472676) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 10134560903) (lf 3457325) (lf 7010591503803715354666) (lf 10134560903)) (node (lf 1400875) (lf 8264961083723387158552) (lf 1400875) (lf 1400875)) (node (lf 13893165191) (lf 8855365006862502707272) (lf 13893165191) (lf 13893165191)) (node (lf 15638257863) (lf 9002803816279254106120) (lf 15638257863) (lf 15638257863))) (node (node (lf 1006739465) (lf 3162467) (lf 855785088431390776) (lf 1006739465)) (node (lf 4362477609) (lf 837756397210255390) (lf 4362477609) (lf 4362477609)) (node (lf 8781650092566125297862) (lf 140751649472524) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15906717924) (lf 6789167508031340363788) (lf 15906717924) (lf 15906717924))) (node (node (lf 12416393367) (lf 878304192522305566) (lf 1153055660998295662) (lf 12416393367)) (node (lf 35737953558553) (lf 9150485872852442087464) (lf 35737953558553) (lf 35737953558553)) (node (lf 1777863) (lf 1044957720505810986) (lf 1777863) (lf 1777863)) (node (lf 8121131123) (lf 7231889366900686536718) (lf 8121131123) (lf 8121131123))) (node (node (lf 15369314469) (lf 1008911880586788928) (lf 15369314469) (lf 15369314469)) (node (lf 4362592287) (lf 7600959378354602573878) (lf 4362592287) (lf 4362592287)) (node (lf 1843421) (lf 1098994321514725456) (lf 1843421) (lf 1843421)) (node (lf 141303956250849) (lf 8707655926492527198244) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 40134926082057) (lf 3522875) (lf 8560172049193664806954) (lf 40134926082057)) (node (lf 4093992973) (lf 9150449835259330035736) (lf 4093992973) (lf 4093992973)) (node (lf 128107132035271) (lf 8265096221399022469198) (lf 128107132035271) (lf 128107132035271)) (node (lf 108807751456828358694338600) (lf 8560145008904202862600) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1204243) (lf 3408241) (lf 936853181466918972) (lf 1204243)) (node (lf 12282388627) (lf 8265042151815214858270) (lf 12282388627) (lf 12282388627)) (node (lf 62127843418185) (lf 1071979316391034894) (lf 62127843418185) (lf 62127843418185)) (node (lf 131957436235982) (lf 8560081960708442816524) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1269907) (lf 1008898681950724136) (lf 1269907) (lf 1269907)) (node (lf 16711622839) (lf 954863182198259758) (lf 16711622839) (lf 16711622839)) (node (lf 8120901717) (lf 950373882396278832) (lf 8120901717) (lf 8120901717)) (node (lf 8121147495) (lf 1044913185855340558) (lf 8121147495) (lf 8121147495))) (node (node (lf 1035920284480454790) (lf 113262784528460) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 105565935583390) (lf 7822284280641524072506) (lf 105565935583390) (lf 105565935583390)) (node (lf 843877) (lf 6051162634893771505672) (lf 843877) (lf 843877)) (node (lf 3285391) (lf 8560172045895129923620) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 1153049058962374692) (lf 77978150488493595035746308)) (node (lf 31338833174565) (lf 954876383787122766) (lf 31338833174565) (lf 31338833174565)) (node (lf 35738356260913) (lf 8265042167208377647162) (lf 35738356260913) (lf 35738356260913)) (node (lf 106994141370981130044981282) (lf 7010393326728413020168) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 92919001325701) (lf 3506497) (lf 1153035865225297962) (lf 92919001325701)) (node (lf 7315267621) (lf 8855337958876459368472) (lf 7315267621) (lf 7315267621)) (node (lf 114912455598217) (lf 9150593983432754987092) (lf 114912455598217) (lf 114912455598217)) (node (lf 132506789404841) (lf 8560226073697495678984) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1220629) (lf 3252619) (lf 936856480001851452) (lf 1220629)) (node (lf 8929061901273685835922) (lf 1008893184392658974) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 62128917192777) (lf 116008409333780) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856946225) (lf 801717703512834060) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 12550660251) (lf 105564055535662) (lf 12550660251) (lf 12550660251)) (node (lf 12953526441) (lf 102259682132014) (lf 12953526441) (lf 12953526441)) (node (lf 8120901705) (lf 1062972119417978928) (lf 8120901705) (lf 8120901705)) (node (lf 16712130803) (lf 8781505941087655018510) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 872488965) (lf 3326229) (lf 936839987327369254) (lf 872488965)) (node (lf 57727649128457) (lf 711652309108768792) (lf 57727649128457) (lf 57727649128457)) (node (lf 1153027620231119024) (lf 7600959383852160712768) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7852597349) (lf 6789140484234552836104) (lf 7852597349) (lf 7852597349))) (node (node (lf 13624254603) (lf 3539277) (lf 1044931877553012784) (lf 13624254603)) (node (lf 34637904994319) (lf 6862945487022662680606) (lf 34637904994319) (lf 34637904994319)) (node (lf 59928820162635) (lf 1062965519663857672) (lf 59928820162635) (lf 59928820162635)) (node (lf 9150634525732254580904) (lf 1152999579327774732) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 2080579607) (lf 3359103) (lf 140753461166140) (lf 2080579607)) (node (lf 34638441930803) (lf 1008898681950552104) (lf 34638441930803) (lf 34638441930803)) (node (lf 1728659) (lf 1062972118612672548) (lf 1728659) (lf 1728659)) (node (lf 141303419363505) (lf 1098955282677465100) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10551816850382935736334) (lf 927848737836482614) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 11584834534455803985946) (lf 1080973869248479278) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 680011) (lf 116011227922492) (lf 680011) (lf 680011)) (node (lf 141303956300021) (lf 1153022669609173012) (lf 141303956300021) (lf 141303956300021)))) (node (node (node (lf 13221601413) (lf 3309861) (lf 8560081977201117233194) (lf 13221601413)) (node (lf 128105521160357) (lf 864774695634190360) (lf 128105521160357) (lf 128105521160357)) (node (lf 1026937276696404162) (lf 9150539929242110165056) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16443547845) (lf 7674611221371986198536) (lf 16443547845) (lf 16443547845))) (node (node (lf 25840603750407) (lf 3359067) (lf 1153049059767681072) (lf 25840603750407)) (node (lf 35737416622121) (lf 1116979577059917854) (lf 35737416622121) (lf 35737416622121)) (node (lf 12322920481182758551622) (lf 116007872462860) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1941613) (lf 9002749775282748817420) (lf 1941613) (lf 1941613))) (node (node (lf 31337759301653) (lf 900827138058944536) (lf 8707908152260916215888) (lf 31337759301653)) (node (lf 135802102669479) (lf 7379562412976084877352) (lf 135802102669479) (lf 135802102669479)) (node (lf 974937) (lf 950357389318963242) (lf 974937) (lf 974937)) (node (lf 9445818464106941382832) (lf 6272559595874242691086) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 303139) (lf 1116999922454822970) (lf 303139) (lf 303139)) (node (lf 532541) (lf 837769591349788726) (lf 532541) (lf 532541)) (node (lf 1663131) (lf 1044957721847988286) (lf 1663131) (lf 1663131)) (node (lf 7852630077) (lf 7010528450110397169700) (lf 7852630077) (lf 7852630077)))) (node (node (node (lf 13355835527) (lf 3326259) (lf 936842186350624810) (lf 13355835527)) (node (lf 128655344099490) (lf 837753098675372056) (lf 128655344099490) (lf 128655344099490)) (node (lf 57729259986953) (lf 9150593976835685220424) (lf 57729259986953) (lf 57729259986953)) (node (lf 15503777959) (lf 8560117987306438590472) (lf 15503777959) (lf 15503777959))) (node (node (lf 5436219407) (lf 3178857) (lf 140749836877880) (lf 5436219407)) (node (lf 12886352040) (lf 9150422816960100646942) (lf 12886352040) (lf 12886352040)) (node (lf 1712209) (lf 950352989393338382) (lf 1712209) (lf 1712209)) (node (lf 7584210991) (lf 8560054939110678544396) (lf 7584210991) (lf 7584210991))) (node (node (lf 101715094446217) (lf 927848736225869854) (lf 101715094446217) (lf 101715094446217)) (node (lf 35737953443865) (lf 8855364989270316662824) (lf 35737953443865) (lf 35737953443865)) (node (lf 1728663) (lf 1098994318964588586) (lf 1728663) (lf 1728663)) (node (lf 136905641320661) (lf 7010555459613533536270) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 88858040197222780681601030) (lf 109956263641123) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4228341807) (lf 1008906378532192310) (lf 4228341807) (lf 4228341807)) (node (lf 1843297) (lf 140753059340392) (lf 1843297) (lf 1843297)) (node (lf 141303889133760) (lf 8707691955289546227748) (lf 141303889133760) (lf 141303889133760))))) (node (node (node (node (lf 1335429) (lf 3293449) (lf 765703200144965670) (lf 1335429)) (node (lf 26940786663433) (lf 1008922877850550356) (lf 26940786663433) (lf 26940786663433)) (node (lf 1441187619047702584) (lf 1080966172667117626) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876163) (lf 9002641686692668473352) (lf 1876163) (lf 1876163))) (node (node (lf 756688309476966532) (lf 3195205) (lf 9003074050948594499626) (lf 756688309476966532)) (node (lf 4093943821) (lf 1008889885857775640) (lf 4093943821) (lf 4093943821)) (node (lf 128107132035209) (lf 1004380791356112904) (lf 128107132035209) (lf 128107132035209)) (node (lf 136905372803301) (lf 1153035862943596552) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10182981044251920580612) (lf 3449251) (lf 140750642249788) (lf 10182981044251920580612)) (node (lf 12013838485) (lf 8265096195010743402526) (lf 12013838485) (lf 12013838485)) (node (lf 123709085573321) (lf 140751649538068) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129722695729) (lf 828739301277106188) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1269901) (lf 13086851118) (lf 1269901) (lf 1269901)) (node (lf 16711622809) (lf 1080966172666970158) (lf 16711622809) (lf 16711622809)) (node (lf 14564368585) (lf 140752455073840) (lf 14564368585) (lf 14564368585)) (node (lf 16577781943) (lf 1153049057485979662) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1409392645) (lf 3424537) (lf 140748628918310) (lf 1409392645)) (node (lf 92919941079177) (lf 8855148807692109463576) (lf 92919941079177) (lf 92919941079177)) (node (lf 1630403) (lf 9150485886046581620800) (lf 1630403) (lf 1630403)) (node (lf 7315693637) (lf 8560027915313891016712) (lf 7315693637) (lf 7315693637))) (node (node (lf 11476885643) (lf 3457359) (lf 140749300006960) (lf 11476885643)) (node (lf 25841409253391) (lf 8264898036627138740254) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928820162573) (lf 1004380791624548364) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449976939) (lf 8707529812508821061644) (lf 7449976939) (lf 7449976939))) (node (node (lf 84022336846697872777953286) (lf 3473791) (lf 8560226103384309628990) (lf 84022336846697872777953286)) (node (lf 93694038668630720082395158) (lf 7084369471799921393704) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 102762089264516544363790356) (lf 950352991003951142) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507057856689) (lf 8781505939988143390732) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 105014032031887) (lf 1080963977066709046) (lf 105014032031887) (lf 105014032031887)) (node (lf 138001528610987) (lf 123151745384494) (lf 138001528610987) (lf 138001528610987)) (node (lf 1827037) (lf 122609505796156) (lf 1827037) (lf 1827037)) (node (lf 141303956283577) (lf 8707800032884510294036) (lf 141303956283577) (lf 141303956283577)))) (node (node (node (lf 7231862348606289805445) (lf 3260711) (lf 1153018273038991402) (lf 7231862348606289805445)) (node (lf 128104984289417) (lf 1008889885857529880) (lf 128104984289417) (lf 128104984289417)) (node (lf 1026937276495052932) (lf 927851479636213832) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7449944167) (lf 6789194527430081380360) (lf 7449944167) (lf 7449944167))) (node (node (lf 113810124955783) (lf 3375457) (lf 1153052358302613552) (lf 113810124955783)) (node (lf 7583703087) (lf 819741998700740638) (lf 7583703087) (lf 7583703087)) (node (lf 12322920480632667160590) (lf 950373879980359692) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 925805) (lf 747674507984289804) (lf 925805) (lf 925805))) (node (node (lf 10330428896601853558792) (lf 1008913529116033048) (lf 1153051260938453072) (lf 10330428896601853558792)) (node (lf 7010591510958326464662) (lf 8265006128515753967656) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 679959) (lf 122606955495466) (lf 679959) (lf 679959)) (node (lf 16577896691) (lf 738668408241160206) (lf 16577896691) (lf 16577896691))) (node (node (lf 1351843) (lf 900827140743299136) (lf 1351843) (lf 1351843)) (node (lf 35738356244511) (lf 7379562420672666271798) (lf 35738356244511) (lf 35738356244511)) (node (lf 6510321749) (lf 140752455188542) (lf 6510321749) (lf 6510321749)) (node (lf 208914994659388) (lf 8707628904894762926116) (lf 208914994659388) (lf 208914994659388)))) (node (node (node (lf 1122313) (lf 3178809) (lf 1098971775351881770) (lf 1122313)) (node (lf 3288686629) (lf 9150422813661565763608) (lf 3288686629) (lf 3288686629)) (node (lf 57729796874249) (lf 1117005965339246668) (lf 57729796874249) (lf 57729796874249)) (node (lf 66528037642313) (lf 936823494652952584) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 5436219401) (lf 3309929) (lf 8707746009480191049784) (lf 5436219401)) (node (lf 131954281685160) (lf 7822284265248361283614) (lf 131954281685160) (lf 131954281685160)) (node (lf 5436465229) (lf 1004403881503293454) (lf 5436465229) (lf 5436465229)) (node (lf 7449731119) (lf 1153014972490792972) (lf 7449731119) (lf 7449731119))) (node (node (lf 119309428007049) (lf 1116999920575774750) (lf 119309428007049) (lf 119309428007049)) (node (lf 11511056563710617518104) (lf 8855446054063609479208) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 2023623) (lf 950360688256548912) (lf 2023623) (lf 2023623)) (node (lf 16712114405) (lf 8781442890692871716878) (lf 16712114405) (lf 16712114405))) (node (node (lf 88859811120685952352403462) (lf 954873077803057187) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4228309023) (lf 8855392018564662329398) (lf 4228309023) (lf 4228309023)) (node (lf 193520556802128) (lf 1099008065611399276) (lf 193520556802128) (lf 193520556802128)) (node (lf 1157561459784024256) (lf 1044925280483246116) (lf 1157561459784024256) (lf 1157561459784024256))))) (node (node (node (node (lf 1335431) (lf 3408145) (lf 792724797909237798) (lf 1335431)) (node (lf 57727112241161) (lf 1080987068958376032) (lf 57727112241161) (lf 57727112241161)) (node (lf 106115691389105) (lf 9150512904345811009594) (lf 106115691389105) (lf 106115691389105)) (node (lf 1892547) (lf 639585917903945736) (lf 1892547) (lf 1892547))) (node (node (lf 900812294652502150) (lf 3408201) (lf 8707664940288851722288) (lf 900812294652502150)) (node (lf 11068532865974057385996) (lf 8265096191712208519192) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 8560262138234951729288) (lf 950356287525617672) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136904835899561) (lf 6051171644292049518604) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1220755) (lf 3219847) (lf 140751447654460) (lf 1220755)) (node (lf 16443187365) (lf 9150593953745941037086) (lf 16443187365) (lf 16443187365)) (node (lf 123159329751240) (lf 1004399484933111844) (lf 123159329751240) (lf 123159329751240)) (node (lf 13577312605488242360368) (lf 8707691942095406694412) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1810573) (lf 131954482479150) (lf 1810573) (lf 1810573)) (node (lf 1531963) (lf 927847081589604398) (lf 1531963) (lf 1531963)) (node (lf 16711950553) (lf 140751649783858) (lf 16711950553) (lf 16711950553)) (node (lf 66528306077753) (lf 1153052356020912142) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 4630683653) (lf 3408159) (lf 8781713119864653971494) (lf 4630683653)) (node (lf 128104984289447) (lf 7084306412609045069848) (lf 128104984289447) (lf 128104984289447)) (node (lf 55531042086981) (lf 1080969471202000960) (lf 55531042086981) (lf 55531042086981)) (node (lf 6778560549) (lf 747672308961034248) (lf 6778560549) (lf 6778560549))) (node (node (lf 630797) (lf 3391829) (lf 1153025970023153712) (lf 630797)) (node (lf 61026049810447) (lf 837756396002197534) (lf 61026049810447) (lf 61026049810447)) (node (lf 100344827885064449117683724) (lf 1004393985764278284) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16846266603) (lf 6493992581253686394892) (lf 16846266603) (lf 16846266603))) (node (node (lf 12282175639) (lf 107214597963811) (lf 1153049060707205182) (lf 12282175639)) (node (lf 93696104730989123407757334) (lf 8855256902879259574312) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134704470204565) (lf 116009617293350) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303419314385) (lf 8707800028486463782924) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1581215) (lf 878307492936286266) (lf 1581215) (lf 1581215)) (node (lf 1126004372998078634) (lf 1117005965339246638) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1810587) (lf 129756532932668) (lf 1810587) (lf 1810587)) (node (lf 9445854497302812360888) (lf 6789149506826970382372) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 2617368583) (lf 3244331) (lf 8707664936990316838954) (lf 2617368583)) (node (lf 8560118005452542083208) (lf 7084369463003828371480) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 15503794375) (lf 1117002666804346952) (lf 15503794375) (lf 15503794375)) (node (lf 6912794663) (lf 7674638242969750470664) (lf 6912794663) (lf 6912794663))) (node (node (lf 113260302033034) (lf 3490145) (lf 8707718984583891894322) (lf 113260302033034)) (node (lf 532529) (lf 9150404802561591132190) (lf 532529) (lf 532529)) (node (lf 131405666967695) (lf 1062972117002059788) (lf 131405666967695) (lf 131405666967695)) (node (lf 131957302051044) (lf 1153012773467504652) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 10330573028832560971784) (lf 107212987285534) (lf 1153052362060709992) (lf 10330573028832560971784)) (node (lf 9076653869361651826838) (lf 7600959370658021179432) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12618104419557378146326) (lf 950373881993625642) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 16846315699) (lf 6494019603950962294798) (lf 16846315699) (lf 16846315699))) (node (node (lf 1351717) (lf 107215269232704) (lf 1351717) (lf 1351717)) (node (lf 4362592311) (lf 8855301946572114755638) (lf 4362592311) (lf 4362592311)) (node (lf 761941) (lf 1062963868517163088) (lf 761941) (lf 761941)) (node (lf 25636487230) (lf 792723698397610020) (lf 25636487230) (lf 25636487230)))) (node (node (node (lf 2751668233) (lf 3359035) (lf 8707718980185845383210) (lf 2751668233)) (node (lf 4093992997) (lf 7822284261949826400280) (lf 4093992997) (lf 4093992997)) (node (lf 99135754527527676485861384) (lf 1080987063388209228) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 108807751488355205487820872) (lf 140746615652360) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 1225023082331226124) (lf 3285391) (lf 1153035866164822072) (lf 1225023082331226124)) (node (lf 11289920813158002606098) (lf 900806791993557022) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 6510223439) (lf 1044957718626762766) (lf 6510223439) (lf 6510223439)) (node (lf 1080995317913796814) (lf 7010555458514021908492) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 2080595979) (lf 107213658619944) (lf 2080595979) (lf 2080595979)) (node (lf 12953526455) (lf 864791188308672558) (lf 12953526455) (lf 12953526455)) (node (lf 1777753) (lf 950363986791481392) (lf 1777753) (lf 1777753)) (node (lf 2023543) (lf 855761998687207438) (lf 2023543) (lf 2023543))) (node (node (lf 127005875298439) (lf 1008916274136809539) (lf 127005875298439) (lf 127005875298439)) (node (lf 864796144299327646) (lf 7379562422871689527354) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 17248821465) (lf 140753864646772) (lf 17248821465) (lf 17248821465)) (node (lf 3219847) (lf 140748494700580) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1597579) (lf 3178773) (lf 828753594928267302) (lf 1597579)) (node (lf 57728185999397) (lf 711652307095502872) (lf 57728185999397) (lf 57728185999397)) (node (lf 17248559295) (lf 8855446063959214129210) (lf 17248559295) (lf 17248559295)) (node (lf 1990851) (lf 7674512142180183867400) (lf 1990851) (lf 1990851))) (node (node (lf 2885804043) (lf 3391821) (lf 8707691961886615994416) (lf 2885804043)) (node (lf 61026184060971) (lf 9150593950447406153752) (lf 61026184060971) (lf 61026184060971)) (node (lf 5302231115) (lf 950363984107126792) (lf 5302231115) (lf 5302231115)) (node (lf 132506789159081) (lf 639588116927201292) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1220741) (lf 3441021) (lf 140753058463804) (lf 1220741)) (node (lf 134152768077972) (lf 864783491727212584) (lf 134152768077972) (lf 134152768077972)) (node (lf 696403) (lf 1004407181514620964) (lf 696403) (lf 696403)) (node (lf 132507192107185) (lf 936825693676208140) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1288046537603203086) (lf 900819985864507427) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 33539064487979) (lf 1116998268757737518) (lf 33539064487979) (lf 33539064487979)) (node (lf 16711884953) (lf 1044957721445335096) (lf 16711884953) (lf 16711884953)) (node (lf 13872496543863466164280) (lf 8707628896098669903892) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 11074084997) (lf 3522847) (lf 792726996932493354) (lf 11074084997)) (node (lf 101716705222821) (lf 8264898033328603856920) (lf 101716705222821) (lf 101716705222821)) (node (lf 97926681115943859833552900) (lf 8855365002464456196160) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241445) (lf 6789167505832317108232) (lf 15638241445) (lf 15638241445))) (node (node (lf 2080497671) (lf 3359063) (lf 8560226095687728234544) (lf 2080497671)) (node (lf 61027123585039) (lf 927828389891784734) (lf 61027123585039) (lf 61027123585039)) (node (lf 1695823) (lf 1004399483322499084) (lf 1695823) (lf 1695823)) (node (lf 16040943819) (lf 7674584201973245181964) (lf 16040943819) (lf 16040943819))) (node (node (lf 12282224791) (lf 107212584632344) (lf 8707800059272789360708) (lf 12282224791)) (node (lf 105015777091751) (lf 7822257249148155150376) (lf 105015777091751) (lf 105015777091751)) (node (lf 9002984002601856041108) (lf 140751649685542) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9445818464107210014928) (lf 1153049057351761932) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1581209) (lf 954870335869190202) (lf 1581209) (lf 1581209)) (node (lf 9224227823600260169882) (lf 1080987063388209198) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1728715) (lf 134154579509308) (lf 1728715) (lf 1728715)) (node (lf 9445854496202495295672) (lf 8560036937906308562980) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 11208302727) (lf 3506477) (lf 8707691958588081111082) (lf 11208302727)) (node (lf 3959808043) (lf 8855256894083166552088) (lf 3959808043) (lf 3959808043)) (node (lf 8486430125394151096454) (lf 9150512912042392404040) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257831) (lf 1153018270757289992) (lf 15638257831) (lf 15638257831))) (node (node (lf 3288457229) (lf 3195235) (lf 882806686598266936) (lf 3288457229)) (node (lf 62126769446953) (lf 7600896314765679738910) (lf 62126769446953) (lf 62126769446953)) (node (lf 8191291231262545068174) (lf 140752454778892) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16108069092) (lf 765688906493804556) (lf 16108069092) (lf 16108069092))) (node (node (lf 101715094462601) (lf 864780749256523806) (lf 101715094462601) (lf 101715094462601)) (node (lf 66524816023607) (lf 954855485617045544) (lf 66524816023607) (lf 66524816023607)) (node (lf 2023641) (lf 1062965521945559082) (lf 2023641) (lf 2023641)) (node (lf 7852679253) (lf 7674611224670521081870) (lf 7852679253) (lf 7852679253))) (node (node (lf 1026913085091496068) (lf 1008913531800387648) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 34638576148527) (lf 7822320307239519846454) (lf 34638576148527) (lf 34638576148527)) (node (lf 1810645) (lf 140751650029648) (lf 1810645) (lf 1810645)) (node (lf 141303956250817) (lf 9002803831672416895012) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 79791760605869319544422404) (lf 3350935) (lf 8781532978078582079530) (lf 79791760605869319544422404)) (node (lf 7315365931) (lf 900803493458673688) (lf 7315365931) (lf 7315365931)) (node (lf 114912455614601) (lf 8855446074954330406990) (lf 114912455614601) (lf 114912455614601)) (node (lf 108807751488355205487591464) (lf 7674728314962298044424) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 3422724115) (lf 3457393) (lf 1044939574134423612) (lf 3422724115)) (node (lf 16308953267) (lf 8855337962174994251806) (lf 16308953267) (lf 16308953267)) (node (lf 5436448841) (lf 140751649488910) (lf 5436448841) (lf 5436448841)) (node (lf 131407344877774) (lf 8707655913298387664908) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1269899) (lf 1008913530189774888) (lf 1269899) (lf 1269899)) (node (lf 136902151184567) (lf 1008906378532012078) (lf 136902151184567) (lf 136902151184567)) (node (lf 5973385241) (lf 1004417077924724784) (lf 5973385241) (lf 5973385241)) (node (lf 8121147447) (lf 1062927584633257998) (lf 8121147447) (lf 8121147447))) (node (node (lf 8486322021408760414342) (lf 123158389325900) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 105565935550622) (lf 8265006138411358617658) (lf 105565935550622) (lf 105565935550622)) (node (lf 942181) (lf 6272523563778688778248) (lf 942181) (lf 942181)) (node (lf 3293443) (lf 8560226089090658467876) (lf 3293443) (lf 3293443)))))) (node (node (node (node (node (lf 1106053) (lf 3547567) (lf 8781713118765142343716) (lf 1106053)) (node (lf 22542605918217) (lf 1008919579315667022) (lf 22542605918217) (lf 22542605918217)) (node (lf 35738356228145) (lf 8855337977568157040698) (lf 35738356228145) (lf 35738356228145)) (node (lf 1892581) (lf 7231754255613330292744) (lf 1892581) (lf 1892581))) (node (node (lf 110511187370117) (lf 3522881) (lf 8707908131370195288106) (lf 110511187370117)) (node (lf 4094042125) (lf 9150485864056349065240) (lf 4094042125) (lf 4094042125)) (node (lf 119310502109321) (lf 9150666041026793046100) (lf 119310502109321) (lf 119310502109321)) (node (lf 136904835915977) (lf 8707800026287440527368) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 46730922074131) (lf 3375481) (lf 1044942872669356092) (lf 46730922074131)) (node (lf 12416606373) (lf 1080950779504328734) (lf 12416606373) (lf 12416606373)) (node (lf 6510223433) (lf 1004407180440879124) (lf 6510223433) (lf 6510223433)) (node (lf 62129856913489) (lf 7010564465713276665868) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12550627475) (lf 107215269134382) (lf 12550627475) (lf 12550627475)) (node (lf 16711688377) (lf 927843783054671918) (lf 16711688377) (lf 16711688377)) (node (lf 5973286937) (lf 1071972721602969648) (lf 5973286937) (lf 5973286937)) (node (lf 16712130791) (lf 1153025967741452302) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1409359877) (lf 3277079) (lf 1044926379994873894) (lf 1409359877)) (node (lf 57728185999369) (lf 7600770210677578252312) (lf 57728185999369) (lf 57728185999369)) (node (lf 1597507) (lf 7822320312737077985344) (lf 1597507) (lf 1597507)) (node (lf 7047258181) (lf 738665109706276872) (lf 7047258181) (lf 7047258181))) (node (node (lf 10403045515) (lf 3359055) (lf 1062946276330930224) (lf 10403045515)) (node (lf 61027123601455) (lf 7084306415907579953182) (lf 61027123601455) (lf 61027123601455)) (node (lf 59928551710789) (lf 140751649439752) (lf 59928551710789) (lf 59928551710789)) (node (lf 9150666052579047833768) (lf 6272559594774731063308) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 3691192343) (lf 3383707) (lf 140753863868476) (lf 3691192343)) (node (lf 31339772796967) (lf 1080956277062221864) (lf 31339772796967) (lf 31339772796967)) (node (lf 1744981) (lf 1071979317867429924) (lf 1744981) (lf 1744981)) (node (lf 132507191877809) (lf 140746884087820) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10671546511) (lf 1008906378532012067) (lf 10671546511) (lf 10671546511)) (node (lf 105015911276715) (lf 1117002666804314158) (lf 105015911276715) (lf 105015911276715)) (node (lf 679963) (lf 122608297689148) (lf 679963) (lf 679963)) (node (lf 141303956300009) (lf 1044916484390223892) (lf 141303956300009) (lf 141303956300009)))) (node (node (node (lf 11074183301) (lf 3326245) (lf 8707655929791062081578) (lf 11074183301)) (node (lf 128104447385737) (lf 900803493190025240) (lf 128104447385737) (lf 128104447385737)) (node (lf 954873085387358340) (lf 8855446067257749012544) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16443547813) (lf 8560054936911655288840) (lf 16443547813) (lf 16443547813))) (node (node (lf 43433863667727) (lf 3391835) (lf 8781713125362212110384) (lf 43433863667727)) (node (lf 3288719401) (lf 6863008537417445982238) (lf 3288719401) (lf 3288719401)) (node (lf 12322785372643846045710) (lf 122604942229516) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 7584194667) (lf 1153011673955860492) (lf 7584194667) (lf 7584194667))) (node (node (lf 31337759301641) (lf 107212584878104) (lf 1153049061915164752) (lf 31337759301641)) (node (lf 105015642841255) (lf 864783492532666408) (lf 105015642841255) (lf 105015642841255)) (node (lf 729111) (lf 950360687853895722) (lf 729111) (lf 729111)) (node (lf 9445818463007429755056) (lf 6493920524759159963662) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 319523) (lf 900825483422728227) (lf 319523) (lf 319523)) (node (lf 1564735) (lf 7822257256844736544822) (lf 1564735) (lf 1564735)) (node (lf 2056347) (lf 1062972120357503038) (lf 2056347) (lf 2056347)) (node (lf 7852499005) (lf 7231889378995314442276) (lf 7852499005) (lf 7852499005)))) (node (node (node (lf 11208417415) (lf 3359031) (lf 1044928579018129450) (lf 11208417415)) (node (lf 128654337392778) (lf 7822257240352062128152) (lf 128654337392778) (lf 128654337392778)) (node (lf 57729796874309) (lf 9150666034429723279432) (lf 57729796874309) (lf 57729796874309)) (node (lf 9076870068535266164902) (lf 8707691939896383438856) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 3288440841) (lf 3211625) (lf 8707718987882426777656) (lf 3288440841)) (node (lf 16107577512) (lf 7379562407478526738462) (lf 16107577512) (lf 16107577512)) (node (lf 44535523156041) (lf 1004396184921784334) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856700463) (lf 8707628891700623392780) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 12416393353) (lf 954870333990141982) (lf 12416393353) (lf 12416393353)) (node (lf 66524816023593) (lf 8265096200508301541416) (lf 66524816023593) (lf 66524816023593)) (node (lf 1827015) (lf 140751649718314) (lf 1827015) (lf 1827015)) (node (lf 16712114419) (lf 7231916388498450808846) (lf 16712114419) (lf 16712114419))) (node (node (lf 88859811120685952419553314) (lf 109964249628744) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 4228341791) (lf 1080963973643862070) (lf 4228341791) (lf 4228341791)) (node (lf 1585320401323098192) (lf 140753059438696) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 141303889002688) (lf 1153022670682914852) (lf 141303889002688) (lf 141303889002688))))) (node (node (node (node (lf 1597573) (lf 3326217) (lf 7010528451209908797478) (lf 1597573)) (node (lf 57727649128487) (lf 1080980471888609364) (lf 57727649128487) (lf 57727649128487)) (node (lf 1441187619047702576) (lf 1116994970222952506) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1876131) (lf 1152998479547695112) (lf 1876131) (lf 1876131))) (node (node (lf 900803497552822404) (lf 3260741) (lf 1153051258388316202) (lf 900803497552822404)) (node (lf 7315365925) (lf 1080947480969445400) (lf 7315365925) (lf 7315365925)) (node (lf 8560262142083443769540) (lf 1004392885984198664) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132506789388489) (lf 8707908112678497615880) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1243039678052057092) (lf 3473785) (lf 1044949469739221052) (lf 1243039678052057092)) (node (lf 16443138213) (lf 8855392005370522796062) (lf 16443138213) (lf 16443138213)) (node (lf 132505178595529) (lf 950352990869733412) (lf 132505178595529) (lf 132505178595529)) (node (lf 13577312605488510992464) (lf 7010591487311040937996) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10403094669) (lf 113262784528430) (lf 10403094669) (lf 10403094669)) (node (lf 136902151184553) (lf 1116994970222805038) (lf 136902151184553) (lf 136902151184553)) (node (lf 16711885013) (lf 116010422599730) (lf 16711885013) (lf 16711885013)) (node (lf 1117028513516142774) (lf 8781713106670514438158) (lf 1117028513516142774) (lf 1117028513516142774)))) (node (node (node (lf 2483134469) (lf 3490073) (lf 8707718977986822127654) (lf 2483134469)) (node (lf 128104447402149) (lf 9150296712871999160344) (lf 128104447402149) (lf 128104447402149)) (node (lf 1663171) (lf 927847081589702720) (lf 1663171) (lf 1663171)) (node (lf 7315693605) (lf 8707601867903835865096) (lf 7315693605) (lf 7315693605))) (node (node (lf 13624500363) (lf 3490127) (lf 8560145030894435418160) (lf 13624500363)) (node (lf 61026049810471) (lf 8855193846986918133790) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928551661581) (lf 950349690724188172) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315742763) (lf 1153002877862707212) (lf 7315742763) (lf 7315742763))) (node (node (lf 10268893331) (lf 3506559) (lf 1153035866567475262) (lf 10268893331)) (node (lf 93696104730989123407855654) (lf 819747496258879528) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 102762974726248130400632852) (lf 950356289538883622) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419347153) (lf 1153025967607234572) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 105014031999119) (lf 1080971125167358006) (lf 105014031999119) (lf 105014031999119)) (node (lf 102816351084699) (lf 131948912148526) (lf 102816351084699) (lf 102816351084699)) (node (lf 1810643) (lf 127557509644348) (lf 1810643) (lf 1810643)) (node (lf 141303956185273) (lf 1153035863748902932) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 1105927) (lf 3309863) (lf 801734196187250730) (lf 1105927)) (node (lf 128105521160329) (lf 1080947480969199640) (lf 128105521160329) (lf 128105521160329)) (node (lf 1630279) (lf 954873077803089992) (lf 1630279) (lf 1630279)) (node (lf 7047274567) (lf 792708305234821128) (lf 7047274567) (lf 7047274567))) (node (node (lf 86871016292486) (lf 3408225) (lf 1044932977064640562) (lf 86871016292486)) (node (lf 4362477609) (lf 7822239229252087496734) (lf 4362477609) (lf 4362477609)) (node (lf 131405666967755) (lf 1044951121422778380) (lf 131405666967755) (lf 131405666967755)) (node (lf 7584194637) (lf 7010510422517748121612) (lf 7584194637) (lf 7584194637))) (node (node (lf 10330573011789929414664) (lf 1080971123154092056) (lf 1153052360450097232) (lf 10330573011789929414664)) (node (lf 9076653869361651925158) (lf 8855301938875533361192) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 974919) (lf 950363986388828202) (lf 974919) (lf 974919)) (node (lf 16846332147) (lf 8707601871202370748430) (lf 16846332147) (lf 16846332147))) (node (node (lf 1368227) (lf 105558217064483) (lf 1368227) (lf 1368227)) (node (lf 4362592315) (lf 864791189114060854) (lf 4362592315) (lf 4362592315)) (node (lf 6510321741) (lf 950373883738456132) (lf 6510321741) (lf 6510321741)) (node (lf 208914457788476) (lf 8781415881189735350308) (lf 208914457788476) (lf 208914457788476)))) (node (node (node (lf 1677795335) (lf 3211577) (lf 140748897353770) (lf 1677795335)) (node (lf 4094042155) (lf 7379562404179991855128) (lf 4094042155) (lf 4094042155)) (node (lf 99135754527527676485877828) (lf 1008922871206674508) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66528037642281) (lf 1044909887320457224) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1225005487863463944) (lf 3342697) (lf 1153029269094957112) (lf 1225005487863463944)) (node (lf 1466419) (lf 8265006123018195828766) (lf 1466419) (lf 1466419)) (node (lf 53331750412361) (lf 116008006680590) (lf 53331750412361) (lf 53331750412361)) (node (lf 110620845065368920025317422) (lf 6567833600744187363340) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7969822186296669536392) (lf 107213658374184) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11511308769138242404392) (lf 9150593959243499175976) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1630359) (lf 1004403883784994864) (lf 1630359) (lf 1630359)) (node (lf 16712114389) (lf 9002803819577788989454) (lf 16712114389) (lf 16712114389))) (node (node (lf 100616656707719) (lf 954873077803057219) (lf 100616656707719) (lf 100616656707719)) (node (lf 4228243487) (lf 9150539923744552026166) (lf 4228243487) (lf 4228243487)) (node (lf 193520556769360) (lf 140753326932051) (lf 193520556769360) (lf 193520556769360)) (node (lf 3162371) (lf 1062939679261163556) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1597575) (lf 3457297) (lf 7674638259462424887334) (lf 1597575)) (node (lf 31339370061861) (lf 1117015865977405536) (lf 31339370061861) (lf 31339370061861)) (node (lf 12953575609) (lf 8265096210403906191418) (lf 12953575609) (lf 12953575609)) (node (lf 1990891) (lf 7674485120582419595272) (lf 1990891) (lf 1990891))) (node (node (lf 900812294652502148) (lf 3424585) (lf 1153019372953288752) (lf 900812294652502148)) (node (lf 11068532865973654683660) (lf 8855392002071987912728) (lf 11068532865973654683660) (lf 11068532865973654683660)) (node (lf 8560262142083443769480) (lf 1004403881100640264) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 128108474212521) (lf 6124958620587021942796) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1253525) (lf 3375485) (lf 1062977062656868412) (lf 1253525)) (node (lf 16443023509) (lf 9150666011339979096094) (lf 16443023509) (lf 16443023509)) (node (lf 131955422773448) (lf 1004403882979688484) (lf 131955422773448) (lf 131955422773448)) (node (lf 13577312604388730732592) (lf 1153022669072302092) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14832279693) (lf 136352529055790) (lf 14832279693) (lf 14832279693)) (node (lf 34638710399027) (lf 954868679756480558) (lf 34638710399027) (lf 34638710399027)) (node (lf 15101272217) (lf 116010825252920) (lf 15101272217) (lf 15101272217)) (node (lf 66528305946681) (lf 6494019607249497178132) (lf 66528305946681) (lf 66528305946681)))) (node (node (node (lf 4630814725) (lf 3440927) (lf 1153051258119880742) (lf 4630814725)) (node (lf 101716168335497) (lf 756688305382555672) (lf 101716168335497) (lf 101716168335497)) (node (lf 46734412128261) (lf 1116998268757835840) (lf 46734412128261) (lf 46734412128261)) (node (lf 15906709733) (lf 7674593206973476683784) (lf 15906709733) (lf 15906709733))) (node (node (lf 9463480452) (lf 3424597) (lf 7674728336952530599984) (lf 9463480452)) (node (lf 34637770711055) (lf 864777994169073694) (lf 34637770711055) (lf 34637770711055)) (node (lf 100344827939109294114947084) (lf 950352989259120652) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726091) (lf 6789140486433576091660) (lf 15906726091) (lf 15906726091))) (node (node (lf 10671546515) (lf 113262784528419) (lf 8781713133058793504830) (lf 10671546515)) (node (lf 101717107957927) (lf 9150404808059149271080) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002018649834406084) (lf 1044957720237375526) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 141303419314353) (lf 8781587004781436207116) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1843359) (lf 900827140340645946) (lf 1843359) (lf 1843359)) (node (lf 1126004372998078618) (lf 1008922871206674478) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1827019) (lf 129757338239036) (lf 1827019) (lf 1827019)) (node (lf 9445854497302812229816) (lf 747687702123823140) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 4765048839) (lf 3375405) (lf 1153019372550635562) (lf 4765048839)) (node (lf 8560118009301034123400) (lf 7379517368183718068248) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 13490512007) (lf 7822347338732888768584) (lf 13490512007) (lf 13490512007)) (node (lf 16040927463) (lf 8560081958509419560968) (lf 16040927463) (lf 16040927463))) (node (node (lf 113260302033030) (lf 3514795) (lf 1153025970157371442) (lf 113260302033030)) (node (lf 7583834161) (lf 7084387480700872769566) (lf 7583834161) (lf 7583834161)) (node (lf 113813078204559) (lf 1071979316256817164) (lf 113813078204559) (lf 113813078204559)) (node (lf 131957302051044) (lf 6494019602851450667020) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 10268893333) (lf 819744752982736926) (lf 1153052362329145452) (lf 10268893333)) (node (lf 1515577) (lf 7822320299542938452008) (lf 1515577) (lf 1515577)) (node (lf 1777875) (lf 1004417077522071594) (lf 1777875) (lf 1777875)) (node (lf 9224480056519836713138) (lf 765690006005432334) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10773348921001831055364) (lf 927848738507571264) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 35738356146207) (lf 9150449851752004452406) (lf 35738356146207) (lf 35738356146207)) (node (lf 761933) (lf 1062965524495695952) (lf 761933) (lf 761933)) (node (lf 210014640652350) (lf 7674638258362913259556) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 4899151881) (lf 3391803) (lf 1153025969620500522) (lf 4899151881)) (node (lf 2885984269) (lf 8265006119719660945432) (lf 2885984269) (lf 2885984269)) (node (lf 114912455614661) (lf 1117015860944044108) (lf 114912455614661) (lf 114912455614661)) (node (lf 108807751488355205487820840) (lf 7231979435594699227144) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 1225023082331226120) (lf 3342703) (lf 1153051259327840312) (lf 1225023082331226120)) (node (lf 11289920815357025861650) (lf 7600959365160463040542) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 7583965263) (lf 1062965520066510862) (lf 7583965263) (lf 7583965263)) (node (lf 131957436268774) (lf 7231916387398939181068) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 3959676955) (lf 927848736896958504) (lf 3959676955) (lf 3959676955)) (node (lf 12416639145) (lf 900819985864507438) (lf 12416639145) (lf 12416639145)) (node (lf 6510288981) (lf 1004407182319927344) (lf 6510288981) (lf 6510288981)) (node (lf 8121147507) (lf 882783596854083598) (lf 8121147507) (lf 8121147507))) (node (node (lf 819747502366670982) (lf 1008916280780783688) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 105565935583414) (lf 864793388137316410) (lf 105565935583414) (lf 105565935583414)) (node (lf 17248821457) (lf 140753864745076) (lf 17248821457) (lf 17248821457)) (node (lf 3227907) (lf 8707718976887310499876) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1597587) (lf 3195157) (lf 8560118003799113007142) (lf 1597587)) (node (lf 57727112224777) (lf 6862900447727854010392) (lf 57727112224777) (lf 57727112224777)) (node (lf 12953526449) (lf 9150593969139103825978) (lf 12953526449) (lf 12953526449)) (node (lf 8929278100447367282850) (lf 1153002877594271752) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9597722763) (lf 3440973) (lf 855780690384879664) (lf 9597722763)) (node (lf 34637904994343) (lf 9150666008041444212760) (lf 34637904994343) (lf 34637904994343)) (node (lf 15772278987) (lf 950373879711924232) (lf 15772278987) (lf 15772278987)) (node (lf 136904835670185) (lf 7674485122781442850828) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1745045) (lf 3473789) (lf 1071986461069115452) (lf 1745045)) (node (lf 134152365310100) (lf 900812289283047464) (lf 134152365310100) (lf 134152365310100)) (node (lf 1745107) (lf 1044951123033391140) (lf 1745107) (lf 1745107)) (node (lf 141303419363561) (lf 1044912086343712780) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1288063580369010710) (lf 900819985864613942) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 34638576115755) (lf 109956263641134) (lf 34638576115755) (lf 34638576115755)) (node (lf 9150593986187708924056) (lf 1062965522885083192) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 13872496543863466033208) (lf 1153014973027663892) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 13221568645) (lf 3178789) (lf 7010555475006696325162) (lf 13221568645)) (node (lf 97318121808009) (lf 9150341748868272947224) (lf 97318121808009) (lf 97318121808009)) (node (lf 125908377215173) (lf 9150512907644345892928) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443613413) (lf 765686707470549000) (lf 16443613413) (lf 16443613413))) (node (node (lf 3154370575) (lf 3424599) (lf 8707800048277673082928) (lf 3154370575)) (node (lf 1450033) (lf 954849988058660894) (lf 1450033) (lf 1450033)) (node (lf 61028331806735) (lf 950357387305697292) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040943787) (lf 8560027917512914272268) (lf 16040943787) (lf 16040943787))) (node (node (lf 12282159239) (lf 878301993096364056) (lf 1153035866970128452) (lf 12282159239)) (node (lf 105015777091735) (lf 8264979106917989695528) (lf 105015777091735) (lf 105015777091735)) (node (lf 9003002017000365523092) (lf 140752454991910) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9445818464107210014896) (lf 9003074034455920082956) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1843353) (lf 1008913531397734458) (lf 1843353) (lf 1843353)) (node (lf 4362575931) (lf 1117015860944044078) (lf 4362575931) (lf 4362575931)) (node (lf 2056403) (lf 17180549180) (lf 2056403) (lf 2056403)) (node (lf 16846315707) (lf 6494019616045590200356) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 13355786375) (lf 3162419) (lf 1153022671085568042) (lf 13355786375)) (node (lf 90068884532267569981440010) (lf 9150404799263056248856) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1646665) (lf 8265096218100487585864) (lf 1646665) (lf 1646665)) (node (lf 16577847527) (lf 7674647250169005228040) (lf 16577847527) (lf 16577847527))) (node (node (lf 5435940877) (lf 3260771) (lf 936849882932019256) (lf 5435940877)) (node (lf 7583703081) (lf 7822257243650597011486) (lf 7583703081) (lf 7583703081)) (node (lf 8781650092566125297806) (lf 950349690858405902) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1957999) (lf 7010528436916257636364) (lf 1957999) (lf 1957999))) (node (node (lf 10268876937) (lf 878307491057238046) (lf 10268876937) (lf 10268876937)) (node (lf 31339772715033) (lf 1008898681950797864) (lf 31339772715033) (lf 31339772715033)) (node (lf 1777815) (lf 1062972119015325738) (lf 1777815) (lf 1777815)) (node (lf 8121131093) (lf 8707628892800135020558) (lf 8121131093) (lf 8121131093))) (node (node (lf 1368103) (lf 1080969474624847936) (lf 1368103) (lf 1368103)) (node (lf 34638576148511) (lf 8265042165009354391606) (lf 34638576148511) (lf 34638576148511)) (node (lf 1843423) (lf 1062977069569114216) (lf 1843423) (lf 1843423)) (node (lf 141303956119745) (lf 1153018272636338212) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 92919001325703) (lf 3375425) (lf 1153029268155433002) (lf 92919001325703)) (node (lf 7315218445) (lf 7600959361861928157208) (lf 7315218445) (lf 7315218445)) (node (lf 128106595147913) (lf 9150593980134220103758) (lf 128106595147913) (lf 128106595147913)) (node (lf 108807751488355205353373736) (lf 8707745983091911983112) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 10134659219) (lf 3482023) (lf 1062953972912341052) (lf 10134659219)) (node (lf 12550824083) (lf 9150485867354883948574) (lf 12550824083) (lf 12550824083)) (node (lf 62128917192781) (lf 140752454795278) (lf 62128917192781) (lf 62128917192781)) (node (lf 1974385) (lf 8781442889593360089100) (lf 1974385) (lf 1974385))) (node (node (lf 1532059) (lf 107214597963822) (lf 1532059) (lf 1532059)) (node (lf 101717107875993) (lf 1080963973643681838) (lf 101717107875993) (lf 101717107875993)) (node (lf 6510288969) (lf 1044951123838697520) (lf 6510288969) (lf 6510288969)) (node (lf 974963) (lf 1071934784022216718) (lf 974963) (lf 974963))) (node (node (lf 1035927981061849222) (lf 131952334995532) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 105015844192414) (lf 8855301948771138011194) (lf 105015844192414) (lf 105015844192414)) (node (lf 942183) (lf 6493884492663606050824) (lf 942183) (lf 942183)) (node (lf 3318163) (lf 8707800041680603316260) (lf 3318163) (lf 3318163)))))))
set_option maxRecDepth 524288 in
private def p35665 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17228fac007016d47ce2cc8572a3e31ae413251ef8ae205ba8f6c65d046a218a8f5c0cf00c215ca8f4c82111ea210a8f3c78923cb166434f87b8a3c7071410282b903cd478605482669123232c44851d9909220fa8ebc455092d09ae051826a882b105417551d188ae00828e5c4290a5210ea8e4c1d30c22185c0ff8013060946fe0e98011003207fc3098304a33316342b94e8b80d207f23dec04923311ed63da855d0f7923a648288e89d131acc36a4e818312061c01047ef8fde001272fc06304ce18440ff4e099c2e03747044e37838e0c9c1794e1d8c861b52027c04f1caa0734736828704de0a247048e451d0e028c17b4ca18e1219da471c6c10b91217e489885e9063054c403c807106101960328572889b10ac226486380c607ea424c9131091200e302880311c5218636988538d6a1adc2e441f58c3e00840fa861f00421e343fac13f06a91fc648a8852893308a40e6849903ba181c30491c88933001c00481fb0c22099a027c04f0452126474581cd0fe2010c0ee8643237d1fc673691d723a1180e42f87f1103a043a24cc04f0452073432381dd0012010c7048e6d052609ec7438e4505ef1ae4133404f809e39b20d7c0fd05e1013e0278e791d023a2c0d7839723c106be02786031c8a3a0474587f51c6e0bdc731804f1cf20ca47408e8b0c8e071c8e58e1d039a002405481dd1c2e0804120830f00aa3a1472f849901fa06ba3fdc7fb10c51fd60e6826323420c3c3f9c17f076d180e17b8e63009e39e471b83291d023a2c32381c7239638740e682ab073209ec704804303ba0804120830f1d0a397c32880fd03ce06be8e782f0809f47647438e6d009e09f4722404f9d023a2c8ec8e6d0c8e38dc0e391cb1c3a0bdc73181cd23c607741008241061e3a1472f80fd064e013c04c80a90146385c7048055005a126442587f50fe62184002860305e9013e70e8e5f01fa19440e38c9f1942099c13186190d861afc1ca83ab1d120bc443087f51096079c24c82bb009e385c01081030ade06bc26d80d8a3c73a1c02182931c1147861878e5e9d0338dc74082f71cc60ca473c8e6d0f8a3a1c8ecce8d083647628efc42b0096192422451dd8856012c324844aa3b31cc41744e81a396387474085270a5239f48e9c42b009619242264e819c6e474c1208e850ca20bdc73187950c4a08048e58e1d1d0239f4215804b0c92476433d845f089147660e388e511ce1fc43fa8849103e126400091d89d03474c1208e850ca20bdc73187950c4a08040e391cb1c3a00d474086ff0cee239447387f10fea212440f849923b3000c0874e81a396387401a84310852474c1208e850ca20bdc73187950c4a08040e391d90fe221240f391dd10de1fd44468e8108754776731836f08020ba2740ce81237d476e2c7853c9d03190c36a86b30d723a028ecc4290c4a222c472843d0cee1b2c8ed51d385ee398c8de8e7d0c62474c742879523b1476e36c8e86a3b3398c109865105ce1bfc33b88eb0ff621c41b7882388020b923ffc7ff1045475e70486431d1a1cc48eb51d3839a18f40ee80431cda474c8e8d1d11c11474e31e81cd03ba010c7048e6d23a6475e8ea827b1c89475635c86d4a3a739b4704872d23a30a4c74351cb85ee398c0e6804723963a1c32181dd040208a4120830d062e38dc7428e6d1cbe3a2c0e38651064e1d2474687310daa1acc35c8e891c8a0abc1ce81e705e6473e42591cd922a21828e5d1cb032238228e5c2931cd947260fd801104cd471e2af8354a38b464c0cc51c38b1a47062ee853a85ef08f40e691bd1cfa47040048023008e387418383151cbe3a2c73681cb01fa1d24294810f103a1fc442f82f7072a0e741318e44a38308f40e681dd062a190c74591bf9cda1f1474351bd839a012c32481dca3771b0c05782688dbb1afc13346d98db2182436e51b98392015415681e8a36f204c8dac9271065035e2aa8837121a22fa06ac0d50022035a8d9cb17018232028d8d1b12366314c2768c5aa367140c27b8c4c94670d9c1ae836914650d861b0836b14a946c628484fd09e231aa8d7c0530ca207a28d6c17d015e17228d5c7510c721dca8d4c5590aae029c05585c884d71ae413551a79216243444146a98d522aa457f866f15f9226647f88989d03469c1578e8908ce3a028d3ce4508ce390a354c6a9156219b455746a98ce219cc58b46a78d52181c35351a585c20b2452751838bc2460a8d1c3a7060a185c13551a18d82099a8cfc3bb233b1f043df861ea33745d40d881830041126632881ea892712642ad8492a33310ac29a864508991af635e86bb0b91465e2cd816ea32b28740618a26a32705ec0be8020a323233c33fc91b116919f633f85fb0cf902c60c180b0a31f246c467518d8d962fc28c5c49d0965462625084e2915f07340e78254900b201445751878aa61f4a8c2c5df0a1a460e22984e0a303114c2ef850d09b938c67188e4d0426395a37dc6bf04d51be637d86110df145fe0bb81a122fb1f4c8bdc83b11ae24ba8bcc26304ce05fc36083b58d8617221d9c3b50b8e0eca8bbc64d0d621bba8bac137030206c28b9c08b092945c62c483630f3d45be1e99164a2db1c1c3819116a2d70e240b751698aee17342f551678b9e14042f651658256067a8b1c50b22c3160c2f7515f8b9e14048aec5830bcd028605080a50b91) (ReplayFast.packedGroup 6 0x230a446c9151119207e48a881e9083245442048a191fe228242dc8ff10b5205e47f8816904f243441348db921a242a45fc91b117d227648d889c90b3246c42c48c1924e230243ac92710e921f643e88f6919721f4477489390fa224a408c8cb10212036465880c825b23d4096487191ea21c2410c8f51041231e48988c68fdf244c3f748c9922623c2302c8df0c09231e46d8604918b238430248c391ba18122d5c8c90b55230646285aa917f231c2d5455591861552413c8bf0aa920064608554825b209c0964005900200123fcc7f900091fde3fb8004a6571de4964c17725914ca632881eb838e07aa8b8c77d22e147860e891e0a3cf0e048f34863839e218a901c1d1240546860e891a0a31317848c446fb83a21bea222c42b0889112e215844a8eaf148c3ab41038a4a040a0eec1cd03b907f60e781fc83ff073c0ff426383a2098a2fcc5df0bf107ee0e781fa83f3073c0fc41f7839e07da29fc51f0a7d14e628f85388a7b147c29e44a3885e128a223c42b088d1126215844889bb178426e445d885a1172132c1d104c909a60e8826884cf074413344df8bc2137a26dc5e109b513862f084e089c717842714e2b809e38aa182c1d306094b161f992c484d7074413551ed839e47b28ddc1d1237545d62f19174a64f166434c87b88363178c0d8453b8b1e177428f811f0a754c9622a8572a64710cc2385321833a4c7e2d484c68a771dbc29d531d824e4c6e2c1815324e24572418c58322d220c446c5319a5461e7a98bc03901194c5631c87730c261a82989c5e108a615ca988c7e90f9a1a643ac87b8a61f21dc41a530d80da10c4248530b87e604f41a853098a523622983c669091d1c5616f8714a60b2484451c8d7114522ee45d8920a60704d40b7530183c240b248cc12512314bfe2c4836b00f619cc0a991fd0f414bf6092819ea5cb13bc97252fb905a054a97cd20708214bde0829264a5eb19cc3d052f390fe103a44bc90d112d24964938924a5e3482c3d052ef87c24bb63c187d2a49b49342a38545257d4bae2c083e724994ba63be87a08a5b147429652e7893a12da972c45108e54b8e453881285bb0d6416e8410a5c3073418d52df886611ba942c31b250a0c723fec00511961ff236ec1d10db94b760928150a5b701d40a952d98a3a041429748bb91ae22ea96bc0f91037222440d48a7924e229a17bc77925ad05560e882f6829b05542a3814ca59f0fac96752d78dca1c543eb92d5a47a23e2969c887082523f647f88fca5a3157c2b887b6858b0b141ec84109c6340641138e30a59f078419a52cd8a1e460a48cc77925910d3e1a78918a4130f34092840d2412488a931c2c9017e498c20752cba44a2202964c3e7257d4ab6956879ea58f0fbc05f917da2fa068a962c5e3027a06140d852c38ade15b41a8529d8a3e177494e52938ba24a4a492c9250fa54806900831d0c8e0c62960c0a1016d0d3e48d8908869b0d342b8834ea50f4a1c3cd52bfa2fa067a95ec5b30b6a0eda95dc51d0ebe14ba95cc3c108194ade3bc83cf245d4ad69048410a567481c20752b185f20de418e52af8f361f4438087c8a55b19fc48452ab8ef2486a954c581242f174490b51c38a3e470a43bc91b10ed4a9e28e84330a554a9601c80b690cf249c43352a3a47a241a45ec927117a1552950d2490821470628f91c0a53f147c94ec1190b2214ea94dc5df0a26164c2fc48879112221a94cc2c908214a5e49688ad91fe22b294ac07702a549a61f69268a5271f4c948d23f0bd54a3e2c2866d0f414a361f792508bcf15fc28285e6a517148c2e452898cba1a8a943c54f08e54a1608e81dca5071e243db52818aa2053a93fc077029d49a69349164a4fb15fc28385e8a4f7249c4929236a4f348c4092927791b2067c41ec889107949d61988869921a21a2939c15124e32344416c90d105949be3659158a4db1e1c3c2861ea4d7176c9325269a2f648ca46ac91b12321f3a419c87f110a249c46b883311aa067c927c5a30bd548b61ea922d246d481e9038924a48f493c41951db8a3e476a41dc83b248e103a933c2b52151499628f853aa4c7221490881a08a6f147c29b526191ae235292fc1252445025e22b8572812b02540038096a4bb19a41ab87baa4b701dc23852598ece1db430f525785f20eca92ac3c10f99494e17c83b6a4a31b943ea524f924e2332926c5eb119a249c4198925243148060cc9201063121ae444886aa49745a4206924991aa491e46b8884a48b166434c87baa48745a4920d233247f233491ec927124948ee3c4813d24730be41bd8350a46f1e0c1ea87d2a46b23348b452338f060fb43e952318b0617aa917c7d3245b2494493887f081948ae2e887cd243624642a2891b2453233c2f5522788a6125a912c91b1231488e1e68177033d488645d88d712421f3245ac8b51236225245bc90d116d487e28e85770a5e48768c89168a4371f343e98919123624a2415c8b5123620aa90cd187033d485e3e685eb231f463c48c521585f20d42909c51f0ed61af430f521191ae20ea907c06d01ed48363cf920b91aa235c48852099066481e493887ea40b0da42c48152a407028c36e520180860772331c6650cc615ca745c1cf0cca3a2a8ffc61b0c2201740fd51fd922220be46b882ea3f718dc36b51f983a2028c13451e38652194c8f151f7815a)) (q (ReplayFast.packedGroup 6 0x9b414182811db9523e13a82771de55226a448fd51d6a09ec7df5489a9123acc1438fc2a91b09b4142828120d1522e13a8279214d5226138826f1d71521e8558f0104f6412aa42d485290e0fbc1f28ac6a90f2acc1f38b72a90b0fac1f083ed156951f62c0947ca9070124226548180ee4c6a9d8c077276151fe91f85e8a8fb15ec2c48a94a8f7174c29546598cb619642b954798aee15f42bc8a82a8ef2a642c18c84a8eb227425b547384ea0a0482654718f0651bea2a85e8a4e749cc8af546d824e0542a35cdf30f8a37da5bdc3ed07de2dea98cd3190fa551a63cf920b0bd1519e1db91a1076551960048266a8c7028ca0354618b464afa435c86b12614ef62bd875f0baa4ef293ac78324ea24aaa2fc4530a1e125aa2ec50b0bd9516e1e9812b10661032a2cd4010bd5515e2ad85f8a86f50dc247542f86fa1e24a175455924a2332a29c75f0f3d51462cc8699091d513e004808ea89b0df4941400591260012a25c0a90041235e05488d6a70b0be49c254498d9612daa22c3f12889511e35c8e1ca88b1e241be941305f21ee41a6831d0636011c31e822f03b9510e39985f8a88316c42fc543f87ca1f4aa1ec36b25b550ee0518266a873017498b5437807e1132a1ac42f0b9150ce3238772a8634ccc9059168a85f1f74922542d87de5062a15c76d0f6950a62e685e8a84f1de43cd54258d2a1ed2a11c2cd017e03daa0fc3f105f24af4a0f542187ca4942a0fc37d02fe0fc417c83b7069a0c7490087c103e24962a0ec87106dd506e1f49419817e068aa0bc6c3015e099aa0acfbf08463f42a09c55f0aba0fc490a541187c60682a07c869281b24ac919540b82ee0f9c92654098ef21e7aa03c60904cd50160ed82508d2f1a2c34b861ea8071acc30f5401a41645c29ffc07506d64c6a9fec49907652316462889108714fee4178152a55f1de495753f98d3e1eea9fbc0c101e1219e060819c8667234441688cd10ce049c0a88153020a01b418e825705de077c19953b982ee4ee29fac1dd000e07ea48dc07512354fce34d87b4a7e3190422453ef811611229a1c12b26854fb601c93aca7d7245c3e453e981824d9a9aac1d726aa12ea9f3c5d323164d540eb53e5914624ba400c80112214f8e413892aa7874f0c0ce53e18c8a111243dc87b12454f7e93085eaa7bb236c3cf53dba76e06629ecc56d092d4f5e22984daa7ab49842f653d3808a111a9e8c64508954f3e06081a0a79b114490f43918b3a1a6c1c887baa79717342bb84f908664d42914d2290a554f2603181fea50f01e43399286a78f1a5430f53c5915a234a9e1c551098d45961ef817722c94f0626584c90aa216a40ce53bf88a614629d0c44f27414ef6956852aa7771b7c3e853b987ce4bf29dbc04508914ed60eb88bb91761f229d9d38312594ec609280c1029e4ebe4169320a75b027c05b53ab8a1e4db29d4c45101824c8444b8472a50311d4239852925014dc62c387590a7e10c423a937108e14e9e2a88152a74b07c43c68666a74700fc047476b8b1a1dac21f8536a74301b424a534382ee4d0a9cfc059011d4e563bc9394a73b24ac0938826a73722b441c409780c2025a9ccc38b0f754b663ac92d8a72f154c3cf53958dc61f429c9c56d0f754e463c582fd0ead4c1e2189306a71f20a49c6d23d246524362c5890ca717187c9c4c49f0de2136a9c3c0a307654e161db83b30f8247829c1c8ad09914e063bc87d0a6ff48cc9519170a3fb4dac8fe92e8a6fb00ec047537b900e24c245ac6130ee50bee23a88b503ad04e609c82faa6f302a436e5321906e22ac99053778d921f229bac3ed26e74d7c91953718aa21e540a9536f807202dc008808ea5ef1d6497b44d98d7a136425152e986c64ba29b6c45309b94dae093836302a54da63bc9292a6cf114426353658cee230c4735363807e111a9b0c66d250d242e31f86d4827f04fc485535f925e4d7690881a2a6b716543ed85f8a6b317343af9169232346440eb53578a5a48a633f9228a6ab228445c535389964a5c3ea53518a5a19fc46785e8900b2014480534f823e1dca9a6c13700414d2e3bc87d2a6931b2c38953478cd21ee217dc2fb02054d163228448a6870f7c95f5341893a131a99fc5cd0ebe17a48c8852aa67b04dc081533b8a7e477c19053398ffa231299bc69104b14cd631d84488feb07bc3fa5331a6621e6a967c8db259e4cbc21887590a7d4cce3af9170a65b054c416932ca663153c237532f8cda1e8a996c8d10bdd4c768da92eb919a17ba967c89711b619b4237854f0f41487e24e84c4a4270c341178352a3e30be41a651af8ada1ee28d1c0b30965466e37283eb0fad45fe31d8444a2f3076c0ec844c9cbf1e243dc492788a6123a48dc35f2639246601d803f0a71245609f891380be15ca486c5d90bf1242e09c80208ecb1d9490949058bc6466a47fc1d122f123de0bb891891eb05dc97548f18f064b3a477c5cd243d23860e991a291bf0f9c8bf48dd839e47c246bc1d11cbd22260e891f086c30d9c1b041af839606ba297c215235d07960e381e485eb072c17a42f383960bca178c1cb05e107a60e381e883db071c0f641e7838e079a12fc1c904bd10e62148438887710a421d443d885210f2295c51d0a5d075e28e852a838b07140eb487b911221ea400c8d71001206646b88188fef24143fb48c3922a) (q (ReplayFast.packedGroup 6 0xa2413795a699e755641bb953a967710042b485df0ad6178c2ac8d9b038655840a1816f2a4a2cecaac953b04660d5259dcd9b0ad215ac6d38cf3167608cc12683551b8a08fc6838d1d06420c640198751060a18a407d81c523d2042a59dc3bf1675366eaa48d9a9b47368c0e255ad8146098aad5c63d2b53010c0ee55a79b8e09ac6a84d9b9b4e35dc2048d9aab4b0cf41fe55a38cba07e2ad0c3fd076d5676ace8cbd198e0a04658559dab3a34541438d1aab3f0044133559d85060a346b9554b8bc6552aacdc65d067a07e2accc28d1a55556e32e86372ab5565e0bb92fcab2b177c3f3869b0fd1564e31e82471b01554e2b485df0ab2554a6c0c03d03b9345e6c08291051a36da64bc2f907f9323e6478c971a2d56461e78adaab1f1004ab14d9d903e202a69bcd371b99325e64b821f1b39368e40688449b03346c1498d249adf093439c82ec9a6f368c2018dc29a6712749e24d319a6635bc69882131b0134ce69b8d33041e367269bc20b044634daac6c65d03f9559e2f189b507ce257aaacc5e32ace5564ab385e315920f9c5e1558b8bae486aac4c5fd05e9560602e81fcaaaf01740464d219a4256041f2955699eb19840fc4ced8846370a646c20119da338410e821b19ea55dc646552d8ad215aca96558780c607daac0d5811a430f6469055818bc6555c1f78ad6aaaf178caab8ca32b0156163718abc976717842f18ac301822ecaac1c0c117295606abf8ab707aa2acaabfc3db07da2dd2690c5e3079e0f6c55a42a59a420a9414d8d509a4335dc1588d42994716ec2dc9252991f323c113821b1a41323e651821d191d55f632e955aaaf701740fd557980ba07daabbc05d2aeb19740fd546ba8d6370aab9c6e50dc62c82593cb270dda2d92ab8c3ef07d62a8aa9fd53f07de178c1f28aa4aadf55bc67382bd1ac555be15982b119f54d0e3c19342a3b34764aa15549aa9235cc2018d6eaadb178c1d383faaad715fc61355698ba2502aab3c5e32acb0f6c1ea83cf158d558e2dd85ad033255862ef85e32abf045c0e1555d8b7616e42b4856b0bc60edc1a983fcaab707ec00b861eaa77178ca9d85e3079e0f9c553555987da0f8456b55578bc62e041f38ab6aaab014ca9b55538f721f9aaa8c23300ba19840fd554f8652079aaa6c5e307f5549e02981ea996b549c65a554b86ee0ff2aa4c405080e3662aa3c7092a8b193433c554380aa0aeca9b554181aa33caa9ac5e32a6a0ff2a9fc5e32a7b2c6c1f38aa0aa772ce41ed8aa4aa73178438e86f8aa6f194c0f45535aa520feaa99c5e3290954c62f085e3156a03045c355278bc2549aa97c3890385549e35f9526aa5b0dd41aa46fb81521beaa95c5bb0b5a0662a94c5bb0b7254a2a14c577285154a617c83ba967717842f18aa501822ceaa93c6610df954962f085e301a9548e33c952191962142a8fc05901a1547637f86f8aa371984431432f8b3a1eea196c32f0aa60cb2a8cc31b0a6a0c62a8bc6430db5545635c91e0aa2712148ef55118dda1f52a87c6f308b2136aa86c0cb0161542e36f84e2aa13122431d803f08954fde27693f6a6ab15e49aa55078afe13bc2f455058afe17ba93bc5430aa249dc2f453c589e61b8ca8187d10a8a153c2f493c50989540e496892f115a498426285430bd154067798fd50522429aa7fc6950f7138de3a48e36a9fb00fc31d8489089152ae3bc94aaa9f7046429c54f991fa234aa7bd20329e753cc8568fdf051a3c0aa7acfdd051a3c02a79d4f31fea0a0c79354f385020a1c76354f1a9e2419c7f6826d214953c6a78826f05023f2aa78cfd904ea4112a77d4ef1fda3c7c14190a4a9df53bc77d82811d7d53be14682871fb153b6a768fd11dda0a3483754eda9a609ec13a8ec6a9a7534c7fa54eba9d63fac13b8f1ca9d709ec13a8ebca9d34194771828d1f91539e19094e582020c12a67d4e5299e3b7413c8eb8a99f09fca6754e59e423fbc13b9068a9c7538c13d828d1f99538e77382751d81538613f9110a9bf537ca70907504f63caaa70c27d05263b7aa6fd0ff20c209fc78c54dd82be0232a6dc64303b953661ce9076a9af0b8c1c28424a9ab206c46c54d39e4e09dc83754d19fd63c7414190a2a99f0a447e154cd8d7e0992a65c07f00414bc62c0866f25e217aa9e4c66127915326280850b151d531e2c085eaa98b1324a61c5a10bd1530634e945ea97f173c2f454bd8b9e13fc2f454bb819a032c01054b98b06141c03b85ef24e24daa3a3c74709aa1cfaa5bc047009614e2a5ac5dd0a6d52ce095877d0b020fb4a30d461248349042f552f791b620b497b5475a8ea233aa58c58d28bd52be1d983b70312099a2d2c839115a20dc0608451104e169426354ad8b12054297bc58922e24bdc0a853e5893a1b8c25b93e50fa152ae3cf92a30fa145d68ba94ab036224142e2845b09b952ae2b7813b09ba52a62508020a94f163424b54a584ce1afc35c8742a94701040228538a943027c069549f8a065122a40c507290152760e286791196211aa4dc55f0ade125299ec783252548a62e692288303060499e520da41a17aaa4cc80d11d9525e26a8518a92b1274264549385863bca9a6c13b26994ab63af92aca9231b2c3e752ada55a075a9aac5d308664d529d8c451276148862ea875f244214aaa47c6d10f9d5226a449491291e40f41468ed6a923) (ReplayFast.packedGroup 6 0x234a68ac42b085a5142688c2412509341e12095aa99f7177429c4ced8b1e14e2673c59d0a4210b43c481350ae5338e4ea843313b133861b494ac99af0d340f781f11d0233568ce83b699a3128426e48bb8baa22ec2954cc98a064d22493c50f124d330e2ec85388a6b14d42254cb58d124f1a35dc6570d76187a654c2d90d9a1c4a649c581267d323e98e81a2991b03040d14c8b85622eccace80a302aa16ea5d9cbb3191635341408d10991709bca9d4bb39ae6345413a8d42970f001c5a5c011016d16ee90085bb05020a3c6c245bb9a2a0a2469243f9808a0ae6320844c84d70ac4135959d057235cc68a8275051e350cad88d8485730ac4135959d0572346c13782891a2256c469242b9856209acace828104da4804ad88d4c84d7177c2f1826b2a5e16ec2dc85e307f20ae4a9483fd07710ae613583f905720ac4aa68b4b2ab2369c6a8826f1aed2d2e2b485df0ad6178c2ac8355045a2d2a1fcc3f9057256b4a954b4b82de070a1fcc26b057254ac0ec81cd28c6028c1fc80210c32099a1fcc5df0ad6178c2ac81c300fe05ba15cc30d169616ec2dc85690ad60eec1fc954d06a255646d382b91aa12d2e18b826b170e2ecc13486b903222d2a5d9c0a311122d2a5c3c5690b720c3418b875704d6076c0e685bb0bc60edc0c88b4b0d72055400e861f2aba07c41fe4b4b99aa5654aa943f9856216ec2dc83bb2a6a15a42b5835107f1106e6838d7687f355646bb8d071b4d09ae13583f90626106c0ee860904ce028ca95441b8b5a0fe418985bb008606621fcc41b07f2077220dc6430c8e18f4aa9946a84d709ac1fc81dd0c8e18f4aa986431a390fe602180472a5509ae2dd85b9060e0eec1fc8d2104d50fe62ac91bd0b5a0c4c29c85b9062a0c1c2dd83bb0bbe178c1fc833d06f61f9c1588823195237dc5a8875f169509ae6d385bb0b7235441dc826b057309ec66442b18bc216ec2dc82b908360f1c1dc8d212a6654b4a9282b105c608a437c956f170e2ecc678827519c12ece2f086f90bc62ecca98839907ce56146dd4b878bc21be4ab785e319ce358c5d995310dc60f9c55e42b1883616ec2dc82b9078e0ee4690953306ea54b4a9281cf0ad215ac1a882fd2a7e322c64682b11a92344410d8d5f043a324c6ad91ff2ab50ac62dd85b9078e0ee4a9f82b119f62e1c02e81fb0cba323c1cc9530991f36646d8821d1a352e1e6478b8704ea326c10d8d98970f178468d8d2704fa0e646928b870e5a1b8c5c64c8b883616ec2dc82b9078e0ee4a9f8d212a660dd4a9685690ad60d4466e830f19160774321842328d5322e021803d196a334464582271b3209ec6614c8b991609ec64d4cd199a209ec6d84cb59926356c1138d488837106c15c8ce30bc2178caa0441b857233b420d8cb5056a338c6a8441b99da106c15c95391a3932d66b18dbb055a09ec13a827d1a76335c6938deb0452552220dc2b90836354465a85e119ff1c9437c441b8572106ca9a4ced857233ec6768cff1a2e12fc3718bb30e621cec6ec8d5704fa36b268bc8230bc2108c5ca4cff8572338c6e64cfb8bc21be4a9c87251a3933b615c8dc919c71064a9a4cdd8cba08a431e93f4996b0ad46e442b99b8e0ae46768d172a721ae413285b9295e0c041338009003a32d405184232b32337265ac643240e32b612081dc8573552c6e1954b1be6549468b95610b72552c2dd8293051e0ae4a3583c31a5633fc18783b72a610ae665a8ce1195a12649018ce3057233ea65ac2bd056e558c9018cb4aac7349c24c8d3aaac3552c68b8dccaa97108c6e354cb861a0eda903c6b903a2159c2b484990c86199c30f4dc783a2177c2b585e30ab2558c0e1956105ca028c1c4816f04c6099c01c807f28c6569a6cdc26304ca00246e24d178bc610641fd956d1a2e5574aa582e49a2f1064ab685e307f61264ad295610631335666e8dc3052637ca658cd17198e32c41478cd4967737cc6e1828f1a55208e59d95b3240e10042f188231b36532c64b8dc6a997563ca658619167616ec2dc95b504ce0eeaadad2071046366c59d84010bc6325aac7d2071046366cac78401014654d2a65cb3b2b66481c200956128c6532aad9c5bb0b72074c0e883baab63028c0aa48239676481c200958f2ac215642b585df0bc6070c0b78823047e0c6417c81d328c616ec2dc83fd0772028c13386192995357e6af8d4d04f236da6afc275051e357a297c1c70a5d518e2dd856b05fe040a903d2070712518a903c823240e0e34a31c4010bbe178c0e15207a8c6481aad7c61104cd56962dd85b90bc656941db54639676563c2dd85b900860c1c0ee94630775481e20085df0fce363469582811b85379e20892070fad34fe4198410995334fc6c68203041a083c6958ca92b26379a59dc4010bc60fec59d55a78c320082a9dc26d1a35532eac784010bbe15ac2f185592ac2070c0b78039299548066db8d73050a346a6e3c5bb0b5a55849004d379a9a36dc1398d729a3b370c6b4827d1be533ce32381dc967733cc59d82012b1e34dc135d53b1b8e09ac6a882751a3a552602194daaa7709f41478d511a3a47a605182690086371630481dc9a6f10046904cf3967610042ef85e31b4e55641678d7319e60de40e14cf3840210042b4856b1a6e36641a882ed0e6e36c4aa9821d061e346a59dc401167633cc1e28da69a0f)))) (q (q (ReplayFast.packedGroup 6 0xf9450e487babb20f0c12e887aa7770f94a37531b8d524c6cada93bb0bba0dd4ae7933aa38f15748e353bb8b02173c28085e9119a48f43bc93bb290a1f4a9ddc7790b02173c28085e9119e233491e85dd02fe06649dd93b70a7e57863ac95c6a70f4e1c05b53bb8ee24cec29f8421083e190431d93bb0e7d577e187834c827305ec09c55b5a636573c8e1531bab6a4c6aaa0d541210d21ee43d83a4abbb0f1c9a555db87ce4d2aadad5cd0a02575c2e785810bd6233491e95b515be1de4a1f8abeabb30f0ca4755b58b9e16043bc940b2b6a2e22aebc37507e257160bf82f9257a0ecc18c95c3833256e605195b8a8634454842827d229950663af95c4a6371de42e785810bd6233491e95cd159e2dec3e952818da202d425b5273824a5062354c6a903661aa40da8c4714f249cc61580772502310c08f85cf1856160427c85e911a220b444b88cf00ee4a0462185dd26e2571a940c5810b9e13e42f488d1105a225c59a8433250211c43ca8551263549ce35481b5188e173c2c085eb119e19fc9398105023e4aec62152738d5206d462385812862310c8e1875924e556e602180b6a8631aa40da875f2b86311a939c5cf2b7126be1b1812724e526b64d689af00414efe24a93bf09251aa63548c4715e21de42c094312525575691295c4a8630fbc5cd46a9837a1aa296bc05d0121464646c850125ad129e912867f0bae15ec3af81d7094e1e8a59ac4f9086646442f446a9966a28b4354943115a548363bc920ca8632c4c3c883750fc61de42c485d70bd64a4c46688d9078e48f440d84250fa20afc2808ac3016a0af407a52f78bba4ff2354cb13145a175c09383630b121e442f5943111a22c3c46d85dd023e45c497492f70eb216349fe83850d512cd659a8a9b024a574e3bc92c71779574626f84e308a6146a60cc07726e12cd659a85810bae17ac46688cf247a19fc60c8105023e4aec9a583ef177130661ba8c190bba4ff4ae7c7592b87175c2c095b98bd6571c46753fdaba2499260cc5d70f2257343f18bed11ea30625f6c37507e20be4212834d27fa0c62253c4a70f912cd62eb85810bd623444168501166a041408f8c93152e2fb41b192dc966b175c2c085eb11a220b4466923d2b720e149198a5d166a0494a1e55b98bae573cadc85dd0b0217ac46888db024a570c1b1917125ee1d64ae8c58d2675570e2c085012b85573e2eb85810bd623348da95cd17da506c5dc55cd8bae16042f588cf2b971d7cae355c980ba07faae3d2250bae571636887c8ab871de4ada8b7eab83477c29f55bf8a0252faadec1cd063156ee12e83a4ab732a6ca598a5cab6f0f9ca3755b587de51baad9c1252591498e0bb83c124c5569e1e09208ab330f64965d2f92695201605a80f48f974b2c3e546e78dce56644028712ab4b0b2c3bc86e507b2379aaccc6e72929563e965840eab0b001c00480ceaaff164c2869226a1f717dc87d52b5817e0f5c95a81a2aafb1274060819d2736131aab7d56121954816092836907b655749a5892b125e20b4908920501c2068aab6c3db245d558e093938f02a155862fb90beaabb1de41ed8411124a21faaadc3cf25f251d2aacc0f51026554e91e934aa7cb176c2c593e48f4316241b487a0aa9b437c2fb90e49203228c480434f869e1f22aa5cfdb2916411a7afcf7d1e9e09d47af5055a0aa41d486a839d21fd4156aa59069072e4152aa5c39f07324342aa0d05d0f2a4232a9fc42d0a4215ca8bcd17904b154ee6908591268a54a2a9ac2ff2a6954e678085291d5154d60978102a1f3074c0e78352a1df428485585291f413e9687c8fa50a5243baa97c497092218ec226552d80b200e404847a38a3a174c45f479d8f3a15143d1552b8fae4a5ca4a48bb8af622ea4acc32106321d44182495792ae2564010552982324702a92c3cf0782549290dc77907b6486aa92c7790ba61d7c90d550d8bae10cc95654fb8eb253ae2ed858b023e4992a74c4310a6d53760e7957ca87b1624a1e51fd8b1247f226cc5b109b14dd60959374a65f15fc997526387ae498aa5ac3ef2afd52be01d94dca3371e0c8cd54ad8d72545aa45c26d291551dea3e9476a83704aca0d53598aee4d62974c58925d14dae2c4936a8a6b191429a5439846650e2a54c4a12a1952460548262a8270dd4a0953518aee17349a84cc38b16330aa3ac3cf2695358e37187d490f30f6c92643a3874621e443b92111252358aa35c4e109be116ca5445e78bce1414a31c8d311fa1c5a66bc2f903b6076466b51998a3e466226cc0ab09b1345e28084bb1a2e50a2a28c42b27eb17749f2c11f0a714f3e1e09490a78f4f1c4c383dd13354f1e1e583c912fd4d5684190bf04de444299fd34313554c762c1857d141948862ae8352a43315dc91052078b1e52d2900c6d10d9a28028ffc929244a1f228b9c4eb27c934862ee8d208a6f162c2ec85369bef10cc3688f309bd710ac6904dd98f8617226e6c5790b0a284245dc75f1175372637b84e29b8f08fc0ee4dbb8dc61bb44ca4d998b9a51ba6c2c42b085a166c24a4d77a9d653a26b1c1771abf0f9c90c4d5b80ea4c6a6a8c0bf1d3535260ea94cf051e538a1d5c3ab0b9134ee27e93549a57166c215842d0d3a45ca693c3e7279d349669284e909f227aa692c9fb09de279a690c59129f534762e784e9093a51d4a144d179142) (q (ReplayFast.packedGroup 6 0x1de41ed9318a893140c05a9448aca7049447b9652acab127406084ed2afa06742a488bf1069594e3bc92c71701594621887590a6d593e1368ff48ff31fe4410810aac9b1df41ae879eac970b5c1608bbcac93047cb1e45c78b66171a167c2cf0825591e1b492b5824a4ad2b22c75f0f99235646a8880ac874e6ca4a5635ac6a4d2a64bc3bb192e0ee2b20c5c5033158fe198819b038558f63b891c090f7175c43d563b87ae0f4c5be47fd8ffa213a95ac2c9256958e61f78b98ac6b0f34b1a45c78b8e0662b1bd63707ae0f345c5563797fa58d61f18b98a6374d1498d8538866306f419856338b7a138ab18c1ff08b21984271562f8cc607f2b16c6150c3a1e3ca9f4dd98c3a18642178dd89b9318542168619085e3722b15c09f23ea033ab14c4e30e461372b13c09f2c39589600c80b6ac4708fc8fe562188663012b0fc177094d587602c80ceac3701e451d5179890a120c8bc5619888e11148ef803f0c760962b0bd4170b91539ea73831aac2b027c06756138c12182c3e15611808a06629edc5dd0a7e470c99b93daac1f02fc5c5560d8bba582e08f93fc85ef19b417b5609824a4b1ab03c1f703f2019c33156058b1649ac9a28cc2ac07121448c8448ac03063c2e455ff8d9e0b6405a8efc89770fbc1f68b7c896b12d42d084baabfb0f9c1f68bc885ef0b3417b4acfa2f64d2a198cacf06621b2c37f86d9032202d416c8f4108463bf299ac483266957ee2bd92baabd71bfc36c55e78c821adc3694b5780ee01d45ab55d78aba157c1a8531b8abe15741a990f926350cc6200819b066147fe1e391feabab1d3c3e155cd88ae020c24a537f8182131a98ac05901192b3e0e08acea5d3182430b8772a3fb191cad44acfabce2b3c200819b11761b2c9749315084247f436c9158a62b4ba4200819b11761b2caf38acf26fe4c5419086d922b243dc3af8795152a454c1b5824116cd4c5636c82d921954ba6200819b11761b2caf3947d159e1e443ac92e92b9a0d5c2108385083e4c5486591530e1252aaae6c7912bce2b3c97487590802066c45d86cb0bae4dfc87b95cd083244e4aea95d72bd557563c892e90eb25752ae6d5cd084957e612895c904b147f61c2875f152a2d9c1ba866f00ea47f45f555f784ba0a52afac0390b5557ce322804508994ba697495e8abcf07045678401033622ec365937f2bce1b64891841f219657bcaf8c281201157be2ee83152b81579e9bf8401033622ec36585dd159e4ff43ac86d921ee57545f695e7083244e4af5d5eb07da296aaf5c36307de2df2af3d0f72196579c1b182cd16f9579e1668a4cabab1b2c2eb95cd066644e2ae6c3c727d7554c9f5537f959e1e443f1536b861e415299bc63f0c8214fa974c60b0c2e1b4a96ec3c314d12b3e200819b0dfe0cc60e08330894b15ec2c28c5e86630cc445d84a525d126be22b8496894b12940828acf0b0204144d744a5820a1294567c5011926047c51444a5820a12945678779020a0fc408f837525ba0be41d981d10b02259c8af88cf11a2236c416933706d62aac66b95e106354cde4b382f9076607443cf814d0eb201d418d8cd7155548662c694c0959f047c56744a5820a047c25292dd15bd12962c085cf020a129408f87790b02173c280946f07ca2afa252d2bb24321294459839b2aa52b3e96e8acea5d3041408f92f716194b762808c92894b16042e784a491771aa419892e925ba22ea97fc34f0f3d22ee08f87790b02573494983ef149516ae05180b6894b147464992bb1176129445b85aaa5bb4bfc2c0810522be233c33f85cf25764b7408f877916f64a4a96ed15f119e19fc2c085cf020a4aec0bf812511a220b40a7806d25ba0dac1ab83f1023e0be41db877925260fbc59182e305f20ecc0e8834d03e226448ce8cd7266d4bfe8af88cf0cfe16042e7810525760494466923d0ef21f4c99583ef023e2e22974c33125d2041408f947d152a174c95d88b3247a4dac9a552e98662047c082877925d24bde36888baa5d304949638bb686670f9c1f78b8a86630ccc97483311456049c3be937f0eb21d7c97b8b0d070a470c55692ff15f54dfe2eb91712baa2422434c3dd15810cc69748333066204ac3be92c714990cc61b1812b0efa0fb4919892b26fe20b443495e70eb21d7c198838505de0c7caf595ed8bba57068e195c0abd750f45b355e98c7e1dcaaf3c3630efa236c4349171066257963ac82ef06395766837904d05023f42974c33325d22b44aeb95d8a5ef1d643af92f7161957663bc8ae10bae576448b923d287e2b02a2cc5dd0b914ba619992e914b6575c534877911be02fc526536b87de29328ccc5e108a646628ffd34b0da247fa98dc1ef00414ba619992e926354cee2eb95d8a637049447b92f58ef24b1c5c552e9824a0cccaeb8779258e2df2199d31b0d520cccaf3858125d2288c2e784f90bd21df451188d111b64bd446795c70eb21d7c51485dd26754bd61ab838525e94ba68af88d111b645c43ac92e90cd220b41b1877d0b024dacaf294b900ea2aa2259c89d09654ffe2ee853e86674c6c35495e7066616042e785010bd2233cae387590ebe470c51443338b02173ca2c812706c61df42c085cf0eb21d7c8e1850122be4ffc55582e3070a1a7419955e78b02173c92055e585c60e1419952f5a5ea286aaf1c3e32b2d573e1f78a42ab6b) (ReplayFast.packedGroup 6 0x4a6219812886630b245d141298af6174c0eb40bb894e1e5c41b80f3017625ec3ac929d094a04a427e8b3f06ba1e545e48beb086611ba094cc0526862f7a05dc779094e1e5c0798135167e0d5c09484370ff213f459f80f30f2e04d41ab812901761e5425288370662129cb1b843308de02d416a960f2ab111be3bc9475259224ac2a8846e8ff303cc3cb8135167e0d5c09480bb0eb220dc19884a72c6e30140bb8117063a0bbc9584129823259a205dc8370ef20cc425396370f2e03cc0a184a5017604a421bcc1711be02fc5db41298ef2174c219892503ad02ee252877913e630144fa8c5f28ea237c96485d3125202f405d81290cfe075ca3d84370ff1129e0bf8797106e03cc0a18cf321d20d744d389a917be16148c684a6924b2494459518d9a4254ec2ee81192c2125e67818e5d01b63dc23cbc83701e61e5c4bc918d167f597441b497981e625ec3ac83310f2e58dc41b897906ae0d9c08b9663063a2cfc177817725630efc1d1497981e6166c4bd87592a521e5c41b897905b6556c3af8c16a31b0d5c1b3835d16662f24045932b022e048c8cb479781e6166c41b814319e61de4b1d918d0eb254a4958835d0f2e269c4d484a7894e2faa958c5d729f61d7c917892912622fac3e2889d110e49a49ba84110b52037407284b6a31b20dc679963b01e6166c874836706ba2ccc2eb93eb27ce022c8c694c117d143a641b8cf32c761e4419887e701e6066c965955d05b62c941c483fd21d145963bc931899e703cc4bd875916cf045c958497ba61a20da4bcc83701e6050c08b966316ce25e44bd959899a3030424e933091730b2416d8b24916f0fbcaa94837866220dc5e99233125e484445c483781e620dc1988117026a0de48cb80872cc61de445b8c4119a22ff417c831919e60c72668d6352c3e24a245bc117026a0de48cb8087027227744ed80810042166cb318d210bba58f4b018479116e237c5fe82f9237a546245bc0b90182334461d48378662175c0798c290b0a22dc5e98837188210cc3af81d7116646d445cd41b173120de5e9877d022e30a42c28d210bba1644a94953b23be1d643b4800b2946596c5fe9165117220dc1ab93dc91730e541829518916f03cc1988117185213f42eb813506f222dc5a686732cd23104219875f117159a62ee85912a76599648c816e916f0cc40798379022e30a42c285d713ba276cb328c4108661d7c0eb88b3116e48f448e933b17fa0be418c934b078e335ab32c5dd0b220464a9d89192cc9599e32084449173161445c5665826a0dfc0b75663826a022c1bf9196a91f175c1e2948eacbf175c92a565b82fe0662b1fc119026a0de40b740f3866203ccb1f56518b2614342fc4acf8b462b3c0d052cb87b60b24965533183464e6cb2848b983ae22e433f889912124cc2afdc66f0f3956662bd84a6a7cf030424e83db29f624b449788ad242259442a881a2a60f1b0c251518b89da462a90dc2c914851b9e8ce85c881e703cc22793e70dcd129e3af85d70ef20f6c983921b29f624a4495867f094e236cafd81d702e605d43cf8035021612bc2548409103a556405e87eea9f70f6c9a546e7a61a1d7c1ed934b1262221c37387c5081e0b24525530d8da24c32237c89708dd53a6060849d0bae05dc1e681a12caa20d42a688bea7cf03cc36894fb26194e861649598a61b175c983c3db27d532a644388fb85aa103a40ac43127c91b9e2eb83db269624a491283c50f9d12e63af93ea81e7113c25c8a7929d21b9c53a875f0af6164c28180b505b24c3498388a9102a23ec3348ca90dbe596cb2f8a7301824f9c26380f308624e82373c44f097229e4365966314e603043738a44acc712e4a7487910a1a1f94486565fa30a55fc907c0b9241d596e24d849d14e614349eb53078d96140c16c930d11f61c5a25cc44f148a113ca7487790a26164c2eb80bf07de4b1c9a585470aa224a4495892d125e19fc46d88ad242206842d4965114e6114c25c8a750ebe075c983879aaca313b426344b9a69624a444e85d7016a1b449f5965109714fa627e849d27d1594e0bf965ea9d3113c522844f14de13f43bc83ef0fa624a4986c89d016a1b44ae395cb096a1d64a748a74a5ff1de446f526b8b1649aa97bc54f243d48162c984530a1a1242227d205089d474621691d08f970f1436887ca914b0b5407c480190362292227d665089e1bfc2c985db0f221f942fc84e50a1a200437f819b172a1be406a86e5017e3e548ffc5f71f151b9e28182cd0dcd200628180c12cb5113eb329653089e0d8c09292ff06d60d5c1b191ff2cc60be409287910ebe4bdc082831d0632191c3b9861d100147fe2c9812529d6047ca28875923fe4bfe3bc92c716e947fe17c831910031de40e685d7258e2c748ff8cd6889f599497f85932cc6174c0928779089e144c9638b9a889f1de4092875f0a3a1624986879f089e200297fd4eb0eb216242eb87790da24bfab32c1252cca594c0bf965f2cc610cc2e985890ebe075c45b891d283159963bc92c71721598e0928779258e2e5ab2fc11f2cbd1fd61bb87f4acc3585c64b565f8bb60664b02c58b29465812b2ec2d52ab955b63bc956cacb71b8ca4ad495115a24b49c054378a1a114c2c994372afd59663208637091d4c362c4879f1212244433f882f03ae4c340a95653a40a594ab2bc3690b12))) (q (ReplayFast.packedGroup 6 0x580a9e0c8a7236a4f022a1c839298a22b42a184ca899317b42f785a109914f3e2e885eca73759c4466939aa58f005400d80ce89b3171426c51c98aee4b1a8dfc347074e46fc8e48268a59f16149674cd7839a335a943c585250d21e62e888788b4b13c42d25213848a484a17dc57905f549de2eb93ce9a4f0f9c0bb80c109ea349c93b94c2ad47153c3ec4e5b8f8a396a964c5470a8a4b229c9c55b27255a862d187cc9abf05dc91e91b51abd5756aea87c32d2b1d5418e4bb5818202fc5da539b818213d4b4a85ef0b4616842a181a127364dfa264c54709914fae2d185ec899303049f584c8ad3f045cb2d569da71a59fab4dc8d92d33221c4fa5697a30e068ab4ac4f50bda59c4466569390fe27d2b48d169119a5a3e27a9670ad1b15fc2bb8c5686070c0c65a568b8d361eeab44d23d0fa920ce1ed887f106648f48c3568786ae1ee22f3c6710bcd5a1691e91b507de461ca16568385163ae2b40c7870f7559fe46685ec9ed349c40a742598d36096274fce9f01ce3da2b3ec07716b533ce1e28cf2acf30decb3c535da6ba5442a2dc58306b6516a9aec92f018e4d72478c35f11e159de03a9676acf70fbc37287d5125e498490892310b464bf2a30c583024a0fb43c19460a62349142cc9310acf31e2418d87b50f6e18f42af859906a6484c94453d5a7aa24bab3bc35f02a559d61f79510ace7005c00e842d019e1372b38c8a7236a030498fc1a30342154498f566f824a068ab36c5830d4d576e3ee838708494bde27492f6aabf155caaf497b824a16043bc955312f5557e2ac96168d1f578c4c346838d1e1a0aa4dc59b293605ba327c4610c9e17940cd955e916f0f8c5e1464f88c217940cd864f038520162e785010bd6236440d88048c9f193c2c086a7119a48f4b36923d2bb622dab36d66d06f25774ae2566d8b021de4a5a92928d071a0c30f566b877e598aa1ac521286959a613d904cacc70b04207565d82be095ab1ed433063158d61bc8318ac1b02fc5c855cfa24241b413990aaab7b17443e648b7916e2e02accc1d32b79532628585eea7bb04946704a5386d2294a9cbc5d10d4e463c3e7532d9042223a963c5cd03ad4aee2928523060923ee2e886a7119e4894366939691770efc47d464f8b021a9c466923d29f511860de864f0dfe11842f28401033622eca598a590ef216042e886a72526502c46783c714ca19fc1ba93dd2b8a2a2c08292ba88c3193c0de812526561de42f2840103361bfc45d8461258e2e12230c5e50802066c37f88bb024a1de4963932d024a1794200819b117611845d5532da65a4f761f88375023e5712996c12529661de49638b78978f1a7424744618b021a9c46888db119e19fc466875f0f361e7c1b58460959f439487b827d20bd193e0de85810c9e2f1c52780bf07de22dc4668acf0bd52f1e3278125178e1de4a5992c716fd2f1e2f2864f0b021e442e886a70fc62334467923d0cfe23dc9ee8b8d17da041495d811f17712cae28380772659193e327817f0b022cac2e886a7119a233c468923d244a236c5e3811f255e1e442f287e30eb24f6c8e1851b0a164d6688a87c522992f1e2c086a711a2236c4679225119a48f42e892af0b021a9c466923d0ebe2dec9a54b2b8c9e16043c885e507e20be41ba87e307660d34212849906361d642e886a7119a233c468923d244a236c957464f837a193ca6485d126b1193e2c081250ba21a9c46688cf11a246d491e922511b620b4327943d16560e14acc8bc72b9e5832accd2250ba21604acc464f8b021a9c46888db119e4894466923d0ba2193cb1a95cf8eb24aba327c5810d4e233446888db119e489491e91b50ba2193caccc75f255d2caea598b2aa6b316042f788cd247a5664a0595ce96574ee45954bc7a9664ee45e3464fa7ba4ee45c444618ba2160428e92bb26b222f401a86270c9e1184b1dc679087258de44688e6a78303049e055b78bba56da978c36b25e14d2616c93488273045409c563586ea58329b0c07726c1587e36682d90e2d306608f8c18a82305dca08561180ee03daa61c839236a22b446694c3098d583e2f0950f25154f0e27a85cf0bd223348da88a727854a2e30f919d2515580e2d185e8a787127406093c2a98b20e48da88ad119a5312a08c0bf282156de08f965aab3316043bc87d72b6e1b945215559aab224a2ac7c4590ae501260248490aab321dc1d24a5b86ba0da452d4535809214d2a9ac5050bdd54a643e8850aa3302ec5af53dfa7be22120c3c113030d543605d8a7ca8f70834aaa546983a607441d9545388a2139c23853eb916220f40ce53e787de2e429eec77907de1f4a9e6c92b11b61e6a9cbc3c30f9d49e62e89278a68713a45fc5341a6562fda998c05900414c662bd9452a61b1614a864903856a097a0c3c1872a69231e4638902a5a716c48c04dc58086028c6e28266a59721fc94c51b7a36e03da958c5d50ebe4952927c2c901ed43a61e282d5082533ce170840e97d705dc6934b3fa9f624c444383db13eb0f1447d49f3878a0b5496949a980c6033a41dc4411232528ca5b804c833f20ec0cf49a789ce4f324bdc8cd249e4afa492c5810d4d237e2ea9254906f0f04ac787cc8ff3492435347978a0e5412353c5d10bd5129e2c09468894b092c353446f8a8e4e5a21bc4e9268103ce2c0835d28b502ee07981bf0175) (q (ReplayFast.packedGroup 6 0x5d962b983452c5d54863289520aec7193433c88e510920abc29757618ca20854a90c6792a4246e2bafc04525815d760e4809d00a21fba21ec5290c5a03f4368843c9193232437756c78e761fb2a91c2150ca211ac015862d2d8e14bc3679522a39700d48e556cb81fa5b2abadd6e7016d5d6612482e482bb016c0ae808c8a9b12142a6808ea51308d4944575780fa202c407888d119610e43678678a387011422491c308995d5639691faad875b0c4734dc7807a371aba9c03f27e1526633d949900f95d4611e87b4ae9f047caf6574dac6e19f2ba5c6170db54cb69968110ae93117c04757478d6a1b6aba2c8ff192d5d0e1248094a1f743ec88156c1ad824a52ba0d1bd0a7956ee1df95baa57f0f6cb44454daa76111a2a5c54d0a964afa9f5c83d126220e445680c10dc64faab97d72f22f64a32911c929106a461c911531f915220d498f53f98b321e241c093f8ae7f15140a9573d8b1a0252b9dc3692ab55ce69a68572ae3f0f6cb8f52f387b6357c1e092f2a8475a144099422ae6f04642c8816eae6b02d436884b4a6a71bb49a95281893a4a023fcc3c10ff2103a8b2c57b0ebe4592a00cd6d1ad60c9c6975229a802531a670c75f245111be1b4846f19c15cce3e284b4a6e30b6c07b4147a6e204140a6814f0f2a051ab98c59d071a05bab97c0bf2e5d4a7e3b7929eae5f0fbc0d056038866514aaaec3cf28ea580c4984be786d255725eac11f23812dfe46d931894bb29745ea8be707b22dfa5f3c3c505aa103c4409225291e2f9ab96c8cf261f4894a4742cf86ca0b3a654c5eb1952236245dcd5f10fe22ea40cc81911092fc62a386a695a74c3cb7e4a5d97e206d456981bd14ba160c35388cd2d0a2dfa9efc5cf09d24f7a5f8c1c117e15cae1f286ed0fb15ca61f283ef15495c9e0e981cf06995a9631396a48bff17fc0f55725a0ce409c1568f7aae4707a4a908676a0f30f6c0928cd09c8b41e42358e449ff311ac7fc54638c9e02eaa2ec2e128ba142ca315721a24a41bc157902ca55717543af92aaae3f0f14b8ed2b3269510261118408acd70f2cb3547158cde1c52b8dc38b27e55c6662582cd17392f061648bc0ae2f30d457897158176312ab89c2d505a20b645a757118c2e0c12859c5d7250142be85790b30e0242c2b87c27f1f7d0f7e5c08ab707be2dd2267c39f05560cac5b944a38d7a133c251548b8e760ba291dc17f075a585a8f9c3f3247545b635186a10f1247ca7eacfd522da443c38091109fab444c88c870b223d3f0e7e1948d291640f27e1cfd51fde09cc7e152a5a9c64a92b86c00b06095c2e893879522395c2610d82111f6d0bee27e843305f55c1e37893d6ae0b06ac06a44098e12102433b83732e0721c4475416b804e18942358529087658dc33d415b82d6056c2b9416582ca00ec1249314ae030a8c37753b38dda030c9d987d0adff1b8c27b8cc911f2487e453923d252e487aa09c583252533561f8838723e21e2417c9413289a1eec3b6817f0cba33528c7c2352ae913e62bf84f92676463ca5f43a382ee0f9c1d156fd878656ea9efc6ed093a540ca8853698b024da2463d3df081d1d8e463876280e701cc99c52398f1248e2b7dc06903f50f262e8858327be0f22948c581252251d2419c87f106648f4b7cc5450fa548b61ad922cadef1de41b4922eadeb448c7fa96f384f241ba8b5c5650aae45aab78c76d0c6e1ed2462c42911894cde99b853f24ca16349db561b8cba218a5abcb572c362a02b77c63b08955bb6254846908715bae2418444add3001c0ee51d9a3b20712b73c01100120242a71c01100120232a67d4cf29c60a4c13e8eb2adcb18cc01981c4adc718a40e256cb864e5b2ab70c20503890f261ad83c8a8db0d6ca3656df8b2617e294ac58725295b760bc81b0a5970f6cb4292ca887b0434996843c821703f408553bfadaa4efc28d56db9cea11ac88656d9803a003c05b56d78036003405b56d58b32165428d56d3893e138ab68c0130032034ab67c7090e1a455ab66c501016a459ca6ad4d501e95b2e424885f2a4e17fc17a520ba4161e6ab64cde51b421e546fa41a582ee04ac1ef81a4ad8f189c2978439111a212ab62c24902ce0232b61c63510820712b41c4f5279d5406a809682ad83151c2a88472ad7f01e427e804e828f161c2a8814708e520ee2c6883a99af0fc466b554f8416553ab5ec6c104d150d62f1817928695aeeb5c923f28e95ae62c085eead6f229c91e93eaa5fb0f6c3ea917b25f95ad63af96568f3f16241b4879ea5ef48f445386ed25ee1f42b59c5952d63176c2fc56af8d721ad41dc56ad89b6137c22d80cead571b7400881faad5316743db568f80aa0a840f4409380ba08b40494fe39fa63f8c1078fb4aa035a3ca80828105063c82a80d68f1dfa0a34a80568f851e0a441428ef2ad075a3cb418eb505265402b41c2892d055a3e7ed8ec1050e3fba19ac783066958463608264a987141cb0844c18a92130445f53eb89964a5e2a787d09bcf1bb41ec82c91bcd132627a93c1119a4fac26444cd834606842a885530b52133494b87d88a875a3c2a188cd298508ae19e822aad4f009431184af2d4b11ac21c422b845607da95cc3d5256648da1e4c3c9257158f6b1e831ca5474a8c91b54c587b65312b4bc3cd2ce32364b01c8871175531691e91b52d2d530e0d181a10a8e) (ReplayFast.packedGroup 6 0x4941f38177277220d441e89310fb2130429d931d077a2832347c3e70fba502c6b18a148a973524a674427837a109c0d281a1118610ac4ee84f50f060f8469089d90aee36622a0d3d525dd109e2ce81a503420e5446181bd13ba266c67397992ace257c21389d48997022c34f8d84884f173c24e84f502ee030498f93c30a8222fa0d2c1a11186132c0e083950a96177c673899b0182069441c88ad106a05dc4ea849d09da175c21343c989ee0f22265c1a1099607041ca854b89e6257a265c1a11186152c26545cb893a05dc4a587a3106a2faa2a5c1c102ee12744a1854b106a1a3a2a5c42b0f464f944ec4549824a5952265c1a1038227521e6c0771c350f2641e8931107222b437183e72d46132a0d0c549079a0f2446181a129d2251a0d0c1bf03420f244a68549079a5e7499f454983420f241ca81b3129a13ce2f184eb8a42176c0bc8dd8879b06844b483c9037e24e20d0c8c309d606842e884f3079a05dc92644f3801e007c00e80172d06233491e92ef2f3a255a0d0c4eb0792230c49c85d10342541c27985ec834305dc1e688cd236a0684063893c89e7251427284f31a2a253a275c3c9118606cc1e7894727be24f2263c5131a29109e45f854926fd0f2646183c9079e0f0491685cb084e131c092817726ba49e44c944c7879e25a42c189d70d4d109e29083950bbe230c2ed8dd902e20f241e08143001e005c213849d0bae13ac263896b0fb65a2c4a9808d00ea39d2263c3cf2446152c45f44278a420e542ef88c30bb637640b883c9098e258cad392fd06ca1b8c213853b141d172e007801f003a005c4b289570eea56ca263c5d512c6569c49b83651402109eb4589748793230c30e83950c321f0ca1a85dd0bb60f041e48a0d13fa48b44d597990b3227dc228843309ce264c1e78395118610ac30c801d0c2a1bb49a986fd04d24acc14d907c87930f3c30e83950c321f0ca1a85dd0bb64c742e583c108021e4421386a707924a4c46688cf11a223643ba85530a9e1e043bf88a7247a489444b882d110e1f54a888d63081a103c3748357126624d44c789a3262213a424e89a1098e03844d2493391b2221c20688d1105a225c3c884272f321664499898b131a26940a493cb1321275e466923d2a2225524d2c45109de4b940a984710c4e0d949b2498fa5de358c52e497781b639d24b2c143001e007c00e801702825e4c4b28957079225a24b2c3c1079a05dc904927906b626aa4a4c7892f25230eab489d72f2a25244bb88c312ca4ad44c748c3836e230a4bbd795129255a44eb88c306d2282c2ca835b134a1e24bcb89652f26048c1b289772d1628244c789eba51a26ee497897ba42250b249bc3c11abe4bcc0bb891725fa1c143e748c3af2a2524ab489d7126e109c50385830ba21a9c46688cf11a2236491e922511b6225c4439237134a25ec50297a312ca5e94505878923e65e5c4dd8599079e0f0492a89eb25261f54206840f0f9e1d843ae854f0f020d9435687051186239c33b89fb1a4a4b7abd2c3690ef24c62bd1c98f2f2a252450385830d4e5e86b4288cc92f75e544a4956913ae281cbd0896507b625ec29d8a0aaf4355a44eb88232f2a252450385830d4e233491e9237134a04f4a9f8a0b26960f644c7553f8b1e1e24a9f579f8f8a12c2bcad795037e281a46fd3190ebe242491288deaf2b5e54505956913ae2cfc0d98964af2b55a44eb9795134a5e764118ce6af2b10ac6908a050aee5e72ab4c1c1140e55a4bca8a0a99c316046704deb8bb237aabc9c5df0b2a54faab4c53b140a070450385cd2ad226ecbc98965248626941f88ca319ce252491888cd2d0a263abc9d5691376070450391f3037226944a4878328260fac4c75569af260704ab48a06af3b263cbcdc3eb26795e663c497978bc604f4a9f579588c25e4e0da8964af2316fc2dc8572a5cb15fc972578fa9aa17a22aac1250aa95e36312846b23955e2e0d5961caf1303747c15787808e0772bc2d23f22c547d604f91f529415be6b7c8a3100ee2c7ab7cc07500f2291ab60d34b247e531a94ad6f90d4d4a169709284a51f071c3298802934f40b467a912485970b2c8b9490f925a22b44d3489983563dc2417c125271a0d6c94a466d80ee19b4284928f121e244444c882f2d815e0e102909aaf031af437e568b8f120e04b45577f8f121a6c1c087baab4b0da4ad253dd820a4f7291ad2bf24694a564149294866b04aca078334a4b710cc92d54c18b325302b45c5950fb65a2a9cac4f7272953963b7926aa7d7163c8e0539587b64e0a275c4eb0d961f3c371921f122d4e0e37193eb0182133295bc3c1256d4ace1e083cf22e74acc3ea4867a72a127437191732dfe24b406e93828b4b169441385a710cd49fe2c3927ea75f161c9d853a9818213c42288125275e4a522aac58700ee4ea21dec51d0aa90ed61da83bc91e3049c4784cada9ca0c14190800b19593446688831aad4b00acb5252e380ee114406184f101ee4b8c265577da03e0864809577bae1238d2bbcc1172b315dde80a8f63055a40f2bbac5832cef049cb3b57738a1e4f5abb8c6390ee6184c352491b8a02246a17dc5d305f558de082946c8daf189c2338707087258dc33a41ad8d661c7436b40a7835a029cbb7d6ad01a95db626e86fcaed718ec9db57698ca2084c02a82ad2e455d9e0a4802700f9))))) (q (q (q (ReplayFast.packedGroup 6 0x150c06c895b0792230c0dc8619098e185437a896b12be1b8c1e2896b0c32183436a86cd223d131e263896112c61f6c215800f002e06fc49c808f00ee3a0c219965312cd13061e485db09820f242a181b91186186400e8615002e1ba441187db13c21bd437180d1018213dc8ff48238dd20f240dc85950bf2139449f88c30982030400b8543003a03441e481b90856208c26389cd19c63e2249fc4c103720f242a188c30856007400b8cc3020a06fc4a180d10182208c26393af1399208e46186190c2a278437a86e31f291ba60e083c889830f6c1e481b90982252409188c301824d740d1883d12621f4c2a78cd1131913060dc83c91186003c00f801d002e1304374939513591f6627b93828dd3268c26389a108a241e40df893e89830f4c09588c3246e24bc9088c8c87931ba41e484c113ba03644df854312d2230c41183c707e2264c4d580c702561e0c9af87d890470f24374854312d2230c30c801d0c2a005c06880c113261bf41f78f848dd30f2446186ed132513061e4854312d206e446184c107b6208c67386e9129913064b489ab02560f6c2604543879206dc2a181b31299150e2a183c9036e03644df81b9118647cc4d5878306b625124b2c0b51e69150e0db83c9036a2772275d6b72cfd1326111821d1c450f260dc88c3079213ac26484f512ca4e6c9e793750a860f6c46688a712da4fa44c3897f285e262a4b6c4f50a8626324b2c4f512c625044a9c6ed12a925062e7849d2a06487c3e888cd0a8a17a249dc8d9103603c2275c5e50a32005c00e80d11186186430a86f5127603044b184eb12d524ee27a8dbb1f150f261e481b891eb189c9b243c9836a230c2e884f50bda233447a83c913a923d646180d9036a23d42e884f50bda23340d0923d128224ea4a8c5990929250627a85d10bda233491e92f7246e25fa49dd237134523d62f189b9136a5a0c46688d1247a225c41688f5137a15dc91b89992f32339c2cc8941136e01dcb0148f58856163c69085dd2f32250467689990b0658da2a1c0c70dda0fbc2a144eb8b9e34ca264c0c1127506e60dc81c10372187430685490ee6230c30c801d0c2a005c4f1899701a61bf406186ed05923dfc7ca8f931eda1f943e287311f1d06e600e801701a606e2213c07526e106e6213896d0372254450b88c309ea03644e285d122ba233491e92c5136206d491b89e2884f230c50b8427099106e6461842b037225b40df8a1709ea34845089429119a4f04213c6ed132d06e60dc81bb142d06e60dc89e30262178c21389b12c5a0f542ba933c884f03644e281a1803a005c06992c481b3036421381a109d606d44b644eb81b206842758a17084e05dc0de895124f20f8c4cb47a38ebe2832277c7790b024eea06cc42703821e8c277894d01b213bc4618779277220f4498972b132513be06c85d111e913ae0e0842681b3109c46184eb01b207044b484f5085634844b381c112d217342bd877928de0f944aa40d989d624e44aa84eb0ef213bc21388c30c32007430a801707ca036437e86ed0186504c7ca87e112d1253e832904305023f22277c427038213ba49dc0c312a913be27587a309de24e23d1c1bd084d13be46184eb12d225ac3719785270113ae0da84278f4613ac461893b09de109c3d184eb036e06fc4b5894f127113be27784270f4613ac50a896905c206ccb9d894c929f0b84b9d468f86ba1042213c42709df13ac3d188c309ea5aea213c7a309d61a3c2778427129a0da44618779128b379c4c9468f8f4613bc27581bf1a5625f41b382db2ab5109e215800f085a005c2c984270a261a3a3d1c1a109d6251450b88c309de1e8c5089169119a48f41e79511132d251627581a1118606dc4a2494b817627f249dd475125e48445f544ef89d624ec27743bd89ce11441de49478ebe3a4a49dc5db118606841ca86190c3a15243e194351276251650194e912d924ee2ed861d072a18643e19435167e258ca92896689df13ac0d084ef2aba27e240cc13d2db913be40c88c309de15fc27581a10bde2364443966b2d76265a49bd06f215a09cc8914935823e4ffa499c3cb2b7520660d088c309d620644c99263036625a240cc4f1142e25341b4807713260f2c16480c3249e2064208468f811a1242275c1a113c6230c27589dd09ea5ae4466923d0d1d13ae49985e3072a13aa499c1a113c6230c4af80c125fd1e8e2c694508d1f261c3bc86ed0fa115262c59450884f10ac21685930a262f1a1dec177024a55f20d2c07700ea25ca0d0c3bd0ba2502c0d081a5036a258a0d0c1a5034227520d2c3bd118613d42e78427034206944a1915d119a0f2697b8986834b0ef446184270b9e12749e281a5129e160c69381b512d506961c388c3077a13d40d28427001e005c3ee83c927e61ed404686990a2a152449d894500f23a322a4c5cf09ea160c6938e8d036a01dc4b043c9884e230c1de85cf0eb21dbc3478549036a0f222e5c577166915260bb85490b951a3e21383cd0c321f74215800f085a185400b85990d32125404682e30dfa1cfa1e6c6190c1a1b6a1e4c5cf1272259c4b0858316690ef60d287a3034227740da8427034a25340d089dd1186003c00e801701a225a40608beb077a20f44d589310d1e0f2450a942f011e0f344fb43c981820f223d1c5d50a762832374c12509834d744c943bd8f06) (ReplayFast.packedGroup 6 0xea44eb4a0994123ccc89f84ad228527c60d5841907fa0fec17c89f089af17842b084d70b9127c60d5841907f60ff44c989f1132e04d4505c117140d2826504914d09563d02504c4a9095e3ce2503d58502de2554b0e49f1932e04d40d595850aba058c4ebc35312aa26a24cbc17f026a06ac2d98193077602a44d289a9244205ba4cac0a9019d264e20c81ab07fa0ddc17240a783565c1420c89870e721cdc39085e1014e176c1fd85f902fe155c2ad84db0b861284ba240a783561064ac280a70b62170c2e2899307f52636789898d1e29264e0e1969f0b56325a053c1ab0832070c4c387390e425c14b56809f014e5a7c1fd40a7ae0a06ac4c387210e725ab40548419014e16cc4c8cc9707f526362548f10931713f4615498788320ba24c1cf9f1c96052482f497f8bee146a4aac0110036007404f91c4927b0eac37d45518f120ff21d5c3ad075511bea9c8ef685bb11bc4c98551132e16044ca84e50ba217a44679225131a0b74a47898685bb06d42a8899708de264c00f82dd132a26342e7850f131610bc216801d002e033c271927d0dbe275a2a8c46f1326007c16e8995131a173c287898b0afe1394217842d003a005ca5f88cd0aa2261c0da8955019e4e34a0584e312fe260c39383f12bb51546237899305ba007c4ca850f131615fc272898d297e234444b88cd247a173c2f0842b001e005c91b897f19ce24f4047807713e2255409e953f132210cc2388e830aa2153c39d948128de101c72949f1803e10bc216801d002e066c95f80cf2a152656237899305ba26544f889971a2a141c4c549f188de264c2c0801f085a10bc26d86df13e1265616e846f132626544c3801f085a10bc26d86df09ba02e450289971a2a262ca8288cd247a531491b87d512aa25fc1e383cf027a48e44c14a058ba21604a3f938093f716044f8c6a713af48fc9c04995836a2582237c2dd08de15ee00f85378a22176c9ad446f803e0b744cb8779085a10bc28884db0dbe18349c08929125619fc46d846f13221d7c2bd879b131a19a40949437131511be00f82dd132e10b4217851109b61b7c9c0892b105a236c215890d0a6e330c6f587e10eb2041449e846f130d04a63af812885bb0b744bec017003a25f40db80ce92df11ac743495f803a005c067897c85bb0b744be801d002e06d406742dd9326265428582dd1306257c4eb899692bf26544c9896f1316257c46c881b137e28124b7c993130e26fc4ca85990a7626448b485cd11b2234c40d88fd13262634285801f085610bc21686cb1992517436f866909c6483c24a42dd93262654285842b13e2265c4fd82dd22c650a449e8d2113210b762cc89bf130e2654215842d003a005c46c8887103625f405c80cf01ee5e64036897f278e125416e869f12dd27ee4c98987132a262c4af88cf244a27ea502c97d003a005c05c80cf298606cc49e4a0181725b724fdd277131927c64ca89930a165aec4c349d79326261cb5c88d9103626fc4be80b901ea185405995b7132126fe4df89e1059a261a4dfc2e1059226524dec46b087526e639686d893631c9ca4b483387b620ca1efd56507bd26b62c38b2a92d317544b448c38bae230a4d2c0a92f1506862c381a09237173c48d49a38c5a5bb22e5c5cf0b95266624f9706931f18c48e54093807a024a11cc2392b352586217896092fb372400f44d98b7a1362057c0af260d25d6431861123c125ce2c2936083eb5c9c0fa45058a0a4b3a4b6c5d7283125ae2e78d1692d315ec95649678a064d224b1d1792c312586b39801e92bf15fca9a495b8bb258124abc11f2bdd0f8e1f18ad292a7052403e494b8bba11324a4c04507f2529c9f84945928a25247eb820f1ff92526104820321792516818901704323eea49fc93f128a38c411182211c71251649f8e332026089480f493f927e2514106820f1cc9251649f8e4d042a426a49fc20b0426084472b4939927e24e47f1820b04263f6249fc93f2efa085c10e9018927f3ed47d982231f7924e610182092f05230e27692809047208c81a82a91ea5208e15182a11f1d1bf614586fd05460a8475146fd9da60aa474b45439d963bfc15d8e9a89e7406c86382bb1ed51306576875f15e511861ec925083731ac43ea40d987de4d7200fc0d9003e06e423081c1003e252c0dc41a189e24ec206cc01f037203640d080bb13a9068600f8b3f037103660dc864f003f007c06c84c1034213cc4df41a1803e06d437e84c10372150c4a6858913ba0da40d089ab0efa208c4618a0d25464c62461c42b0bba14fc3ac92a32c99208e4a689ab0efa27741b48105277a047c50641a18342007a37ec1b7003d130600f81b509811bd63be812711791ba6186830f0a7d1306260801e8a8706cc00f44c1898206e4a28855f0b02230c00e801709ea034c2f796dd119a0f1caa944c18a8606e43bc858111861744374899107b213022a1c1b90c3a1e4430687730bca1f9c4ec875f0a86261a374c1b90c2b1d7c2e887790b0217ac9b492a911a2100c5bf45439186186430a86ed0dfa456a263c75f13e1130627a946e803f06e400f89690b02230c2e884f50bd2233491e895327010f2617c83752c79007e2a481b90382257c06c895b1186259c3af857b0c3a1e443068773003e254ca55401f801e007c00e801706ba0da44ab8b67127106e61e481c10982)) (q (ReplayFast.packedGroup 6 0x468782f3062e34040138201045208f41208d2d1a8e35640298651087a354c2358953101221240f58327061e351221ec0530002343c18b8d01004e147c8ee845f061e254c2698d4485e72cd40008d0f0a3e359421e82f3040208a411e82411a5a351c6ac86250f2a474c6ac86511922014c0008d0f1aa611ac33d88e5109207ac193830d1a890bce0008d0f008e359464885610ac6155c8de831303ba354c6a3863d1ab21ee424a8795044e0bca21ec0011a1e17042d78b5b1a8e08f421e8d592b56066221ecd010002343c5ad8d47047a46f46a98529166a324401385610aae19a4235849516ca050c5bf8cb72a923574183843d1a892dfe28f80b5189d2d962b08557166a19a424a8c910a3e2d5a5adcb351922340401380011a1e147c2b2855706ae05240b78b5b040208a41208d2d1ab2014c32886250f2a05ac6a991dd08be52625adcb35192205240008d0f0a3e46f46a98529147608441138d2d19ba356259ac0011a1e2d6c18b8b3496b734045ad8d470002343c11f851f0ac6155c6e39593237a181c3238d591aa635943dc85290f2a2dac109957b1a592d6e0008d0f062a2cd66b28dc70c8635743e28d4a96571944b474b27807e0ae2503c45f01292646151947a8bf7195c5034001800217ec1748d670bf61cc44c848418a3e2102000c5fb0002107c6a34ad38b5e155c3989442942b1704505c5af0331281e29185210c6e500a4cbc41d1acd00062fd8a071416352c2de85610002100c6a78d67014e522c26e4001800234b44cb8d612aa2324433081cf06ae148c29085610ac6155c4c886b30c3e18dc31f86411ab235943dc8d53092a1e542358c2c932326446a54a0b9ace265c67f8d60932f1b7c6a580011a5a281c4cb8d4f0806359c5938a0b142a35645ca821d0c9a1b8c58e823315a52c9e2de85612916136a4cbc6df0b7a15844cb8a071ace0004696835703aa282c6ac864d142a2c9c3718ad300ba08ccabc8347295e0c62569c21d0c52147c5694b279ab208740008d2d164208cc64880a719ca038ca458d54942b282c6ac864d043a18a40008d2d0a3e1bb43728a1504662b4e64880292dc6211c46586770cf21e5422f846b1aca4f846a94a15843a352c5b287311321282e0008d2d0cba08d439b957b1922086cab98b26932f029c271485f8e721eea420c45f08d64f4c6a942f388d62d6a000c0010a3e0bcc31a862f0c52354c6ae8d5907f254244208cb685e7000417980a70bf717ec6a542f39a960bcc2fdc2811a810bce42f82f30bf6354c01b8ce5000210644cb485f840a0bcc2fd8d53006e33948ec8d610002324407180e11aaa3504422c4190e4e0ba22ffc24d05c917ee2ff85fa9083324406d80e719ca029c6a045ff908e232c422880d040a147c022885f1aaa21046ac95092dde324422f802900a6254c2ff485f808a147c99a8d592be6111c3288d6508be1e5433d48418a3e0fe46ae80450ca21c2c33c867708be1e549e88d648bff064468042f385e6147c2ff40018a3e00042ffc6350c5e354c6ae83f90bf732dc1468d4a80030004425884105e75b84019802f1a02064465b40019a9e0ca4102851f05e6217c41f8001265207ac6ac85fb2dc200dc0148d532a123242000c2050a3e000402996e12dc6324431a8d592a12354a179cd4b1a9e0ca42b183570aca077c1aa82050b8216fc291852507720c146a2839705e20bcc00185fe940f108c6b349d780721484292809f2661265e17282e9049a3564314820523b235843928d6693272644691827d1a1d264614782751ab9261e682814919311bbe6818149192916d632995430b6754a437744d3ad9620221d6c26f1e410ea61d483ad1dae09f477943ad852609fc81e43a99dfa411c13d90a686970d2c141828b04e23f321a5c34b1d8209b4773434b84e60a14759433f895e373a053c41903560ff405381ab06921064b82833f075217dc4c387310e4a0d2c2e183ad2a1e5ab400d809f233a0b940ed854a8697029c0bf89870e4a0d2c0d597050832135c64b941709b5105630386090ded0ea605381ab0832070c3f3859d0706045c09a834b0356281a1bfc4ad1ba10d2e05384190bb61fa40d584190b6a16cc2d880a72e0a1cec39296ad015226421a0c5070a16314a053c1ab08320ff4b828993014e1064569415b8a3e5162053c0a7035610640e189932e0a134c2f0834106fe058420a815b0b5e2852053c4190356264c05381c3026a0fec0bf970509a217844cb85c90aae282a053c419014e0b9219fc1ab08320fea053c1ab0832029c11e8229067e15742af835307520fea19fc0a7047a06ac4c997050b6610641748511038604d419f4349802e0074067433f9416070a053d7051326134c0538b2b13ae0cfc12a834906965e424ebc1ab132616cc20c855d0abe17cc0e1837f02c6275c1fd4b2b932606acac284192e0a0164595816903565c1420c958513260164595815f026a5b142d98a069657070c286808e8af315e49534ad38a220ba24cbc2f9132d0cfe19f83412f2128560d5841907fa5c144c98511038604d41fd84d10bc20b941bf8a0702fe155c2ae89d70b91283e250961c93e3140c2858c50932706ac4b084192e0a0fec1fe899313e2070c2ed85f90ab615742af90f905f20d4c4d4809f015202ac8d484db2a361984114919d063618fc2a549d7ab0a) (q (ReplayFast.packedGroup 6 0x38e25f1c4e3003d2eaea1e855325e12d762b8855f07161a6c3dc4b03884242b2545c3ef0dca5a223b1cb5d18de1d8c61881b5037a2c0c54585830d4e2334b428baa96bb1d8c0e08c3092f709741d0476392f62eaa315d6f70ba2160c91586a725262334467877f0f0248f491287d50f9e18ac356876292f72d7454583d9037e31bc0d98b030a8f5a1446692950d4e24bc2a3897a96bb0b241ec8f8f17c63e4c1b4836518e62d744fa83d910fe221491e926108c24a54638968b18dd3e4e16483d908224ad443f8885160648f49309295036e31ba7c7d23706b64be27c4c2db06ca01d4207922f1106154c2a292fa9f0b230c982948e9edb3db47c28fed05263afa7c2c28f05223c7a7b6cf3b20060a3488b4f53ab5a5402789ce751fea087c88e4ec59e4e448c13f906e9d2f12b44c64e659cca3a5c14082831e493a5ea7a90aa9ccb3fcc7ee82871d89253e4a78e9704ea399274bce971fd53c461c295489dd7393c13a8e3a9dcf156c2ae86669da741ac1548f569d833aa46ff81491de13ad665c90ad2cd23c0a759d0a11dee09ec8204cb9997241bc1438eec9d2f253c1378fd69ccb419413690a29c73576471c964f215938e6a39826f1fbd38ce216842f09b6007a718cfc31c6238cc13782891f9938ce7ed827d1f7d38c67e1948d051e552a122c2452b5537ae6f58e311de20a2478a4e3185260a1c84e4deba1323c3414590e290d357f4568886915c1379e26d8d4da6f2505c26e4d43a8ca0772695cf191dea0a0475d45798ba615e2663cd2b06660f945604cbda90e32f4792827120d932f6143826f1dd532e6138826f1e4d0eb61d68d73197a09ec6a143ad875a35341438cb8875b09c41378cc687530ea46f38deb04e20eb26f5cde720d20a1c7734de785120a2c1398edc9bc70a848064d2b86662b821a5c34b1a5537662c085e89b931e2496883549a5734ac6e482912e1d372675a82791dad36ee3c483549b3315942b183509b0b15a41a84d67a586138a6b2c2bf01da038474f48b58c0e22d2350c63d0d41358e0bf83b89ac301dc5544d5d8a1653548b14d598a161c5a6aac6632af5354e2818b5e99231b946484d4fad0a1b9447c87129a972c941f78aac96c3142c2808b609a935ca4a9e4c91a5aa33223abd57119222c62180c3010ead351e06193529a8b06cc5214d4191a2236c467867f0afe4724235879a9a670f54a384d2d919a459a49dc93b285134ae1a58fdb208e09dc77e4d27881e28ce43f8885116f48f4930929487bf0b241ec971c8313099ca0b8265031217221eed56507be22dc1ee83e915ad22de45b8ac886b32d44519836506b2297a692c587112e20b49d384709a3f18b401884389a2f02a40694b5196a228d45198a3e96a3345c596836316a1345e1ad8a33166d34563908727092d343e1ec83db15713406022894a99ff51dca3e85770afa2a72673c2bd2985339688190d3073e41ba03dc07b1061338e005809099bb015432882a12e450f2e57283cb158933469e4902c99870ab415a902a86ff405415d90a8867f0dfc19f8dd6996f0e343dc4ca1871653fa648c3ed15410a8e0b3809483cf0a8c0f3463b8c765baa646c48526c5313e02a87fc941717040598a0a97d70a2c6da4b7f96fe377a5e3cd0b1bda14a46e84b7f9bda1e546cf4841854621025b2c48d012914863e28de285e7074429185210d72190c30f420384060bca595c20f16552d6e1ca94cc966b21c4426429f853e553a485c6b31215265e28f85610aae0ae4b33803f092d0dfe255837e90df375c3e28dda8c4b193431282230f2a3282436c22d2af52106105832703cf194c0f3443d8bee1f9a179c20f1a3d00060008191166900066a583c510da340459a8d4b05e635040008d0f0b8216fc28f8289078635741fc8d53087a0c1c18a83bb1aca14a45fd443d9a9621b40008d0f078634042e085bf0aca155c6a3843d1ab2564c648816f029221bc4208a60887b2cd428f82f31a82352c43680011a1e2d6c1448d5d07f2354c10081cd0c4e10f44eb822d19ca34b43288b2b10a2232c4cb845f2bd619e24cbcb5b04020bcc6a080011a1e073459a89d719ca08b46968b2b1096223428f8d4b051235741fc8d53132e119c6aa86d90e5e359a4cbcb350a3e0bcc6a08d4b10da000468782891aba0fe46a983c31a0217042df8bf5131e21061dd830f1ac910f63348d471a02000468785650aae32440b7843d02922104537486d9a020004687886d061e35945b28d4708022cd46a580011a1e17042df851f0ac6155c3e28d5d1ace55241fc8d530a5221bc0a48c91048e10746ac87b907860ee43ca8c1a90df2cd40008d0f1a961f146ae851f07f2354c29480352a9208046b381110ffe21cc1b987950db21ca46ac486d9a022d946a38401166a0bcc6a080011a1e0734291851f1a8a2dfc10089972c7a1e441b9886d10de212440f810b004e32444eb822d048e33946968b2b1ab1265e1008b651a8e2cd46a582f31a82000468781cd029232444eb822d048e33946968d59064e2cac42591cd132e06ba5bfcb650002343c18e86472b522cd25b2c38516b70bcc6a08d4b166a00046879549051235724cbc397132e353a59ac2f31a82352c1438cb692a715942ab819102dd10f628f85610aae474c24a42f38002343c2e085af05e60c5c21e84d3a3fa066221ecb351922) (ReplayFast.packedGroup 6 0x4d049a392ad06d20ddc8725347a84229a29a0cb8b28ea2efa969cb99059a4a5e17490aca32b0fdc881902b268e2e621e5d5ad20dd0ef628c9115077a31d42768c7c877b146488a850327a106e69d881b9252e4ef41e59195077949e61b4956ca32b0fec1ed9102922b543454343bd8bb64a6c0df83bd2d16025493c8e7514de01e451a43bd8bb64a6c0df9403024a4d0461b8c01185a0ef427e851122290f2e2ed81bf079517ce48a8a2300f2286a1e5d29b287a0fec881959125a6144406a85f31f061e248ca83cb06d243941a2902d056e510a969d29b1a1e13f488a4d61816a4dbc79345f381aa3e0c8ca85f32d16025473a891580ea35822f9c0d51f0646546e08dc325a60da4872934901862aec55c84ed00ee445473a85f3012a2454124808f215a00e406e8f26a69303547c19195157a2bdc1648077215a5d0c73a527da4fa02fcac1527d95d6030c55b43bd986e30b41de8c3ea4f302549af8e749f7f0e4c8724c17aa322dba47bcbe501762fca43bcc33017631221d2c33d205906e69d888f724f207043c886ff198e440c1ff942f06fa43940de8f9308325194100922126921a6c3ac858f223a586488683a50372305a1d2cbad18a202fcb6d8fbf1f0506e60bb862708520e8c6af81cb116649f49dc95b3106a20f43bf878110ee24c49b281b9074949f65418579152949e60e08b05198e440c1ff942f06fa2bec87281bd1f261064a3284fd269244542c7896324f923de0e08cc728e24f840bb81bd1f264d8447b9597177e20d441e8877126249e2a38ccc7160a2c54570934b1252489499d546b812a038c73a5465812a39d41108a3d28bb01dc5ac545980f22a0a93ed27d1619512655680751cea2ab45688ac12af24c029a0c0bb2681510e1fd8ab5079e440aa1ecad707f62adc1f29102a86b5c5461a5419972602ec5ce540394e202ec53d53ff855a40b29f0cc0b0176307a9b0d36115194f7e52480bb14a14f5613b8f2691ef518c60588f71519334614c829b053a33429e8c51918d213dc88a53c98a3631442849114982f588460b53bba362145c88a53b1a7624eea9e3c095278b039c73a53c18d962ba29ddd3bb0db2448a9ddd3bb27824f0e9e193c4a7770fec88193bb0d962ba41658abaa7771b2c9dd53c595e20f3c57153c387b60f9c5ff53c187f6440a9dec3fb07ba440a9ddc3db07ce2fda9d8c1c127371b649cd9122a75f46ec471536181762a7294bc3fb26c122fe36087c291532fec3af8c00898b22fc4548929252e13129d3cf0d1fc20a44871539b8d9a1b4463a53958c165d2a9c5c3eb25d94e0e36686d1151d4dfe36686d118694dc6615843318694d9e3688f40a6c749a45be5353a6a64d8a5b6cb25059a2db29a9c41726a50aae155903ca6c7439420e90daa6c3331c881535f80ee01d45a2535d8dca1b8c5ca51ff859a47fa9a9c42122054d263ee977ea68f0f941f58bc8a5e3143c9789198a67f1bb427680c32a554cc606184e6a63b42641418fe099a344946688f82a6230f641ea8b18a617393c06d8f628307060c0d852df8f2a42920b0c1612cb94a3e257912294a70d7452951a7a51e21424a0c5f7092120e696f88388f3f10348d3879e89d313a44a0433587da0cd2982cbc12e314bfe3299700894716f42514cd786ee335a97ece3328d532863b68ca086b310041ac4955801225524dec6271379347e2578d1e86031efc180490b8e32242a4d1c02b134508ae031822a9333011499a45b78a1e266226cc5b709b1051e2c281468813193420449738a1225ca97dc0332d854be610a9762894716c425146f58b121bd297bc2112d95155627885549fe70b847f951d1a3a2125a0f8c1f106994bc62b6878b27154bbe25f92e5857616d296fc8ad09cd386e06e8e1aa5b32aec0618b00976b2ed4969cac501862c2a967d0b501ba3e1a964c6ed07b20b248b952b585f24c2a959c5e10f1a563a273c49d09cd2f8e216842f17c54ab61658c88876b46741da861e89cf139c9b3501987aa40627c7c3d51f1d483e1ec920ea54f01d41b28152921f0f64376890f2a214a8e3c4837b0f714a5626e801e8e271b2c389528187b20f3c5c7527d886644328add15b063549e61d2829d0fa949de1648bbea4cf0f641e78ab4a4a3426c1aa524d87b20f6c5604ab387b22aca923c3d907aa2df291fc759106d48be1ec9662a4570d9416252238d321664493522187024fca90fc3d916f140ae1ec902aa41f0b2469352098eb25a1a8ffc6e521992ace20083d5296a2aca8e5d09b06a545e627280f6a2bb4b4cb28515ba5b20c6284dc5730cc65bea83ec3d9149d411e9a38716a06b48f43e8502b879e2e2a80fc3d907aa290280cc3d915650b2e37283d905952f061708bc0a02f181c34895f8997332e485650139ec6499c81e437f86fe3d8a36bc64d0dad3fce1648ac29f771d647dd471389fe1c4a388c6cb0e21259e37684ed292924064b3890128913f8e3c5835090cf1de428186cb0bae219a6a7c2cd1a9d3f7616182d116453f6eae885189fb33c342108f268877224c21d4fcda6d20a9c9c04fc38b8617141db4fbfab0a4e7a7c9cf93215a10648814f93883a3e4a17bc50905ed3ef66af88cd259253227ddc3830f125aa27dac039011d3ece1f296c09f27108c84f4c73a47e4f3a638d41b248e5322637c63d0c8e1ee2618d4f32b62)))) (q (q (ReplayFast.packedGroup 6 0x7be0738f26837307840dc81ef036e176c15482f703820ef428885f90ab64e241c886db0d22190c3a294f71c710e4649b8d4d0e850c0e429951685ef0f7c154c5db25361bfc0db82e307220bdc15491230e6617e42ae855f074a0ddc90a42a9860641bc154827f1f0658ac79343039b82370c47f80a301523c9c7c1829106061d1a1c8c5db253606dc0bf82f722060e4489187330e5a5abc36d9115223a1904687846722190e46881839120de343c13c83028723440c6e08dc311fe028c6878f2705220c0e7fa91df08150bde2ed929b0dfe06fc6e08dc3014e48ec7c1906f0552448c3998c1122290aa613c8ff5047e090411491df1cea447481696db0c465d820f7c1e10382119485681e1036e06fc2ed82a92ca203547c1927d234a3fcc0f793f924f22f020f7c1b70bb6594406a8f8303de49f2154c465215a26fc0dc81e1036e176c0bf8dc11b864eec1c888f7055251a445c88770b2a1e241c087b70f7618e4344919d0b920edc24f830285534eec4df81b70bb605fc6e08dc3078e0bdc2ca96b30f120e043db87bb0c721a241548f83258e134437342a98c7205fc6e08dc3055217241d587c1233a41bc37b81cf19862612154c17f1b86127c25084a3224a47ec15491230e0a2e6a17bd30510ee2b9c55b82f715e123de85681b71fe60f6c88190ad037e46942ed817f1b82370c1bb90e506d24c142ca87891942218491d893691732adc1668af090ef50d416694188f974f9c5734747ac1a2b9a232c46503c11bd617c8fc288cb0704174440b847e090494b439183c20e440db83a4877b035493e8f82874b0ff488194b515920fac55b4391836e07ba1c4c915144507be20083fd1566440a0f0c1ef037207841bec3f3258a05fc9c241e388be14520f0c1ef036a4e6c0f7837d17a62e640f192ad169a3e0c0d981e101860e948168c3b19ea4b320f1cb9903c606cc6198bd307d61e0c99f8c3b13ba276c53b82c3016a42b4793838904924dbc9f992450b6e1e1c92c43899cea01dca608c2883c72e640d98c4917a61bfc53b836321ca0ef4100824b0462092411e911d205a39d47fa862903c600a403b949c86fb4e6c0f7837d071206cc1c590e527e61d641c88be516fa1f2c917439186b6407c1ad8a8d0f06562a1bed39b03de0df41c4c8b905ca42b21bec38921ca06cc1be438987121bfc1c883df85aa42b21c8c357040236fc15f8249047a092c1188e751fea44748168053005218a432896e3107e211c42488cb265214bc33b867907a211ac2368465081621fc44086f5113a5cd4546438f81b63c9a1beca5b153a0d6c5f942b7aa2a3e0a0f7c1b903de4e6a150c039033107be15b90ad1b82370c0f781c305420df41fe8135072221dc164897686fb2b041648aee83df0adc1ef81ef07e2440c212837d07de25da0f7c2b707be06f43a39103084a23dc1c781ee91ef23dc1f48977975a02ec5df4747856e0f7c0de90ad078e105c9a9897703de1a6c9f98759134e334483780bf1f060354a8a8746934f2df49c689172d424d8a0f7c3a50d3216640f78f832b0a035498a945e92ef42b447b936106c60b0c5df43df95820ef616190ac856f0adc15080a71f060f7c05f83df056e070c15083bd026a37046e18bad01762efc1c8c551070616741c882f923950f7e15f82b705420ef41e381c3160a2b04577840f110248942eb83df0f9a3eec58a43bd87fa0a8215bc2bf05c606f420f84191f260e948729469056e0ef4a178d4b07de28ac1b58b14877b0fbca248a2a856f0b7459282b7149a0d7c5be42a1a2060a8492696388543493457741efa15a0a84881842506fa07ba150cdc11b860f1c1f893532c0e40b4150820b16490ade5608bad017633545df41ef83de0af415b89a683df12ec56041b9837206dc0f743a5a602025473a807528b907be1de81b9074a42b40f7897703de06d463f8b9883df46540da813d1f0606ccb6e83c703de0b2445c8a4d01c20374b7b8e751e4e2efc01c8191032a4fe4910934519da4b4c88641ef97320a8407282c70186038406e902d222a2d3461d8e751e4e07bc2878fb4874b06e41de83a5171625de815897697170afc5c581b518ff2ff41f289778356440a1e5c03926290e960dc83bd057e2e2c8ca81b5027a06ccb6e8d611f060e941e58c11222a1c9c89282b5057641bc81695ad046625dc7934c1181be038c793936f1ce90f2ea358095222a39d439380db224a3c9c15a83ca874b3e0c06182bf078e103c43f923d25b63044a3a943f18fe45cc3ba924505760e926b0cf83186629dc0618c3b25b630a403b8d611ce94b6e7c193ab0a1e46ec88a906f01be038c1568f271cea50e48164b8ba32a06d45c58b99079e06cc5cc8a4d081e5bdc43f8883177e48f444b882d0f121f4c2a985450a9e4d0492293f906ae4b6c5925341975a2e8c03b84fd08e214ec9695301812a28f4a2c8e74a5a72eb45d18433176d4ab65e98b992b0e4c045a65297adb64472947d10d251e3c9a1dec1b9036e0ef40dc81b5255a311cb259296a55b4ab488a9347232a114c0da92d32c9640ac856910305d64fe420781ab10fe3e0c8c184dd247a127c8dd93410dee41bc33093fea68f4d1c9e45195836a46529a3c4fb13e14b4e2818c32a55b146c0da8dc1232a04f40d992ad0f125b5498952ada32a4b4cb25902b215a103c175887f247a) (q (ReplayFast.packedGroup 6 0x52448f089a9030a238a317c45f089116d607680e11ef116ce32985b32aa9122e0ca818d0b910f7e0e8919d2d790e3e0a4810a868b23944768849101a549cbb383271f560c3486942b58d7e350a154cf270522448a11dc46d25f106e611d961a8193018c68b400583720aa400280c9068a0ad47fa823f2a910ad61a280c9007202dc4dc911d013e16ac837838f056a0e9638e86d8856b18a488a8f83224a1c1c25f86b1056a45dc47988e9074a080410e94e302ce43921d2c64d0b6a19e4816845f04665b9a1c7c675068b03241a29593223a5524116902d040242b401c85e50b5602dc837809f0db20a647c186ff1656214443e838f01ca44521c7d593223a190ca8982f7221a449431391772a4212f40f14345819200e42d58e38819303241a295491a0e190c1008229223a06b48928675222a1c1c892902d008616ac05b906f2e42027c3588f83097e16d21a2cff5071e44743148f13068a445473a80c91b82370c1d28493008a19044a5974725810e9623685e50132102c4f8871d221a4494326867911ce223428096a4871f26e406443458cea032215bd4f92979032615b80c885ef1c6c74442b7808642b473a80b7013e0e92064ce75215a038415b8e38800b0aa4002803901920bdc11f9623016e46f489396e729c6443422f8143022e3eac294898f006a4cb217bc2f71fe90d061a2857285ef448c01c85ab2de5032615480c9000908e60ae809108fa122cbb240c980720e3a04cc5010681001615481b91cea08e402183df1a0e447404c8201042a089c8fe91bd03ba40b48729127221a181c24c8307062610a4015886320de434c7d58f830392027407e978d00a2001204cce750bca448c17b845f1a0e447431180430b5602dc837809f1f060144317902d0ca25d8415691b90dfe213c4288811119619ec04c870b2229026602180b70132179428c84bd0c9e0322317c043016e004411481dd095b181c0fd42f7a3be4434683911d0c46010c2d580b720de027c3578f8305ee038c88a42f78a36145437f872705ee12f489288e50c9a0ad446443df855208e4021838f8b5624da19bc9912a524bfa11cd123055206e47fa8239050a42b211ccff51cea448c6e08dc304f241bc051838f04023c4c103821b205a439432e82392b5a23fc0fc833725790e3e8918ff504f241bc05186dd224a18bc73a85e5071e117c1ef91150b5601040228fab221a12b488e92fb077912b62d580a30dba1ce423d8519282e0ba427181b52b090f7e13c906f09ca0f7c241c0e31f050f7e05186dd23c21b0c9eb91f4871f448c31785e5071e44542d5851b008201147d5910d25f60bda1c7c0a30dba0e3c8868045280e11221c7c3df224a448c38184e50952268c5a98c5311261cf440785ab071e01047d543bd8e0255121c7c235049640b487280532ecd0bde37f87390e4e4474892846b2a890aa679383bd05ee44341c786410552121488a86911b8e12b2154ce751e4e1d6c17b910d0906474c0258f271cea00941c7864103ba5d3c114823d0551120e1c78f271fea39d413b906f2a2a036c7c1438f85ee44341de8f27071e121488a8483095a19246e34483a24618e4793438fa2463c9c73a838f0eb50aa608f82a9205a43941878fab103a4bdc869438f85ee443479383bd0c721924025894b23a6073473a842b08be06e42f28dc11b860e4488a8483223a188c1c78f831362449438084a320de4be48168063023e4712251c0a911fd0e462518f268553149c4ab811f21ca0aa47d542f79e4e1a4417b90ad05161d1c89142f78d220e4417b91231123190c6e342f78d220e4411f83bd1e4e0bdc4489115091a122c88e827f1b8e41bc32396490932449c3b1902d0a523eac18990e50f6a084cb858b62912309fc6e3906f0c12478406f8f828d233c9c7fa8691050642b2348cf270c72448c7fa827720de54547c180df0d210e467938e7507221d6e07390ac87233c9c3ad867507211d6e3ad8e751e4e0ef422f91230c5a347c44888ed04fe41bc24c902d072222e488e82150ca2036c33c8f830e024de489248b98e7221de12082e687230e4473a475b9cea3c9c31c912301d21a4688a86758e661b621dec3bd0cea1a443a3c64319721b9e35c86da8d230ef4a7946759e4e0ef4891828b215912b607590ac88cb42b49e28f26877b119433a9753221a119479384ad0cea1ccc88a83bd0e5a447438e81b908ce037c27a8f83189a5454348906f04ee3fd233ac4ad08ca3c9c0dc85e5224619d488a87270a2a18e4348c23f007a0254048805f00b2138c2d885c502be066233ac3bd0372037c2838f83014e2e7c88183ef07b22bd40da8c22895b119479381b90bca146c88a83bd068111967938e7508ca12b48918733072112b637f8e7501d2445439c8727224a447473a81b9095a44348ef863985223fd2256c6ad0c9a188c01284af08d65a9c4f28891118a23b433c86750ef21744113875b094d128e0748e7488cb39d479381b90bca146c1c8440b8c824eda1efc46d08d24474bb5910c877b12b425591232ea6443217bc4ad095e4454242910c8553052408841e186524ca20dcc1e10372176c17b929b077a42b41ef82a92b62552471c42a9837e0aa21efd0ad1b82370c8918937051623fc0518f26877b070417243a581c23e0a1c8c0e922290bde17390ad03825c4a154d3c71e4d) (ReplayFast.packedGroup 6 0x374c2948d0c935f020c4d74349885a10bc00f83492c514fee1908101063524169fd856f08b624129fdd18909c6171414d482b905649fa7f1c5991fc54f363bc875f279a4d2a9fcc5cf0b9a1d8a9c7ca6d0c9e287a938d38f2ced435ea6c90d69757458c9388baaa6bf0b1c16f8bbca4eb52cc52e4f918ef2582270fce931d0614a470f4f8d9f221c047c64c178afa14aa556cc17155948c67a087c51e8534b6b428d2c869f1de43af834f263123c609583ed24ea48ca435c8f107d621ac9764ca38642328c18e4f698b0604947b492308a7b0c348ef853c99470c34ba0406786ea0fc417c834d1946147c3b7935f00ce0c6a9f9c28b21454f9e3bd877711894f861f28ac299c7004c67153d1807a00ec19053778ec24dda9e4c76d06414f1e37287d0a78b0b645cd44eb818613aa9dec2bf2f1d4eee153978ea5c3074c97053259c1e3c5c1138f3c9fc71e1c99244eb89ea1bb427542fd85fa3f8a9dbcf3d1e2e1e547a1516dae164392374d1bd0dd12c0e20f8b0294b71d6408283208477296c8b642398e0e08ea11bc2370471153601f854c92b7010c4ad51759fe645d21b0c36506c10ef631183bc81a308b406849678186259a66ec20f19b94ec61808cb50f71466e8cd8a56881f0f6c20752e38dda4b8a9cec13524714e6e9078a42a73313d461753918fba5c6a0c1d4910306098a45bc917116e248246ac3cf11a90f861f083e51481103e419840ea70b14ec53649338b4624ca1f1c3e317794d9e1c5876d28494d967d190bb0a5243229b1c5772ad54d860e8944b12094d7e3b7858f25454d4e3b3939090bb097436880b5052a215c42e887511465bf42d490b292e75cb48b343e382ee0f8caf141478a1201dc46d8897105a051c4b953498da23cfa9a3c0bb1525491612487ba8e171c2c9af9244934b46ec4d284e2871f009c1c753419ba637c42578cda90030f5452e44b5816a1b3c07a880109690bee334875905f5386e70d8e0ea65b02d49b35323913a5cd2990c58700ee13f499152b1a56243a292ec789026a0e0c1a94793a75249742aa45a588a213c42c4812501824ea42aa93210f261692994c0770a123a3294ac377256947662ea9294920312743718900806f00dc8ec40938486024c1a9530b8b924c162b187b8a5634c3c440526787b6499a46fc58906d24ac446f89210aa64fea981cbcf06be2d1a96dc5030a12308a564c0c115910d860a1836106be2f5a64acd7b192a03a465d4f2981ce03b479448d587ce4b6a16bca2f07ce29b20cfc6cd05ae33cc0cf85a311a94c061c19302a5ff2a7c51680bb151d4bee28186cf12c94bc621f92f0a5b70f9455b52d3913a230a956c783273a48da491d48f2d32248a94ac5d70ec5472e1b490e9110248948e54df981ca03ac6fc527981d23a6a922c07914dd48561b08b50a3f758245c951eba80628828e5c5d52c8946e6b42887f245d465661684fd186d441603a8079150d3cdeb3e8a3e9d473cdc75180e91f153cde07180db1e6d3d767ae8ee301c63a627aec0db01d23d7259acb3506d9304660891048687181c8ca434186860d028cac6110db509de7ab82771e99441e8838e02937b00ac4de517389da140461d516d94ee0d8c5e95105a21e39b42359104a20f38fc13b8e26a1a7025498b859900be123a80ec2711e39404e05a94929fe710b421792949fe30044a2744d189a202ba7f6c3f104c93f8668c8d71050633127ddceab1e3614a47924fb78416083c8704fb59de603a48514f138aca05ba769cfed1e3e09dc8334985833205e40e14067845e18f403395a28d871b0c80945b58b6a26147274069845e123401e92d680cf1974aba806900cd198633096aa9cd7181c304959f03f5378e40889909b7f3df41398f56930b26148514d6188d65d34b524d4ba0ca538478e4d1f88be146a489c05b12250a6614c977699eb09cc71f4ced9b8e564c32387b480cf019c8b64cd19c7e39c413f8e02930f261c6cb4cc3a0b2438c13c8fe0997323cc8f549f18a1227c2515ca2b2ef64072515ca2b040e5c247f04a2b9c4e081473042099456082487082051fd931fe7f8827920d52d4e5a98077146d3046608910708da39aa608c46708d239ba5e0c37b0f692c865909116973f389c73882791c7d08261048a2a93b7276c8884b8ba0c23fa413c90fe8413084c1048fe083ef07e40fb86072dd12df67be8e9d05223d32592c2911e312c8e0fb81f9002256ba4d4c9a920512c867f6827920cd2b067a682791ead025e04b94a09457409c7db821d203927968888feb05223c724edd06504f23faa4d8c50709e231a24d4cfb704f240324d3c6d10ec5268e328867693234c2c77947f781fa1fda4c2c0e31ec525de0b481590ae5197e32b865f2731256ead581dd070e50aa48ac2d505860b4458e48f78a76474a479c5e32e710a6e9a681b085330a6c7ab82991ea10a6e14d8de291db03b40738f1c91d3195c31e86a48df71bec35f91bb2ed916d62da8e6d01ca3852471c19112b51d6e1d887550609034601e955680cb03443ad80649193255c8e948b994163312408c8111c06037470a48638ab6138a408c0e101ce3a72407c6ad25dd1d6e03080d08e8f06ac0e1471b9b7a36a42948d048e174d7c51a470395422c94590969116451b0e769829d05363dfa11cc05d007208e2357c45f0a2d1a464d290fe8c73))) (q (ReplayFast.packedGroup 6 0x285e007941e8d2f003c34b4a11801e49623b2c00f0ec907d600781f4941b003c8e24a03801e464a4fec00f233927e6007919e8c3f003c30f4021801e00824fbc36b069d12e62ea84b893cf018c12b49e5861a0eca4f1c26f2a81131e86184c721392786637978693bb27748018275210d2776147827d1f951e8e3d189e493b34514819821321e51e8e3d1828f05263af24eac26f1c4126de84e89b721852736139900c938b430c85282931df526fe13e8289208526de109901a936b2c3405d8c8493570a3c1498eb68163003c2b988f3034e02c24d0d5811271266e2ce87b892fb35e49848d0292c342447cf852920fd1f2e68787ca929b08a4ad449439f9e0a347744885910a09d49ea48859fea09ec76342a985523fd4763829320110aa6154828f051a3d023d1cfff051a3cd2389c6cd14b91b5636886cd181913de27b86d509da13d463a44f789ee140c2858c688dab31f42808c6a8c3b4114772828720cd012601d80488c331e241fb460d8e66152a2a4c191085510be3d687e6885707440e69488879b02e421341a390fe22148da926117e2068a16ec00f03a2512a0d2c28d1f95005ea7392852e1a0772007c3cd001e005c2158d210a920b7421781a513b910be16e800f1336005c2ee94510b1a10ac69083cd001e27544e6894309fa1e5c46788d1112e20b460c95c6834b253400ec3692741003e2158017126a1d6408f81a50a92285ca2885750bba003c00e801f138a02dcb2d401f8786485a00bc01712fa005c00f8511036e258200bc1a5003e10bc00b86d50f46278c4ec89d50ebe172c4e6860d0e265dca306c0170f4606944f189d90ebe275430e860d0ee6186436987ed24de27823d1c2dd0f461b544cdc5810d4e233491e895f87b24d2a389c6df0daa281428086d4856f0adc38947a3834a280c4b986d4802f005c36ac6d5034a285c3d1861d0c1a1dcc0078619003a27f405b86db016a3cfa36ac6d113f9005e30c860d002e1b544af44c78f2a432200bc61d034a18343b9801f001e10bc30c801d002e5dcc2878267016e1b6c4d083a914061d8c39282e30ebe07748db442d8aee5e6a00bc4c7001e186400e860d016e1b6c00b81a5085628444cd8a02802f007400780b7034a37342e8861d0c1a1dcc00b85070bd2233c912842d0ec61d7c3bc95bd1a821f241498e0d037a023a216c89d0c1a186436d801d001e02dc00f842f085a02d436889a1265a5cd4b148735037a3cec9cf846b1c15131e30e81a50c1a1dcc0078619003a27e426380b70db6279c05a93489343007c215842f085a38cc6f38a090e4a0ea24cdc0b51bed1d1e7e8857b884638c21a4ce5908d642ea0d2c1a50af627f42bd8fdf034a0f344ee89bf1fe627dc03b8349001e005c047842b0e8e3a0c0e18433141a0b742c782c92f323e3c4d5474793ba01dc27e899b003e10bc21696290e760b7416483d90e8e39424cdce331d1a1c9416e82c91ca915ee2bd89be834b0f347ef8583137e3fcc35388cd11a248f444b81a5139a141c4d082dd2f36266cbcc858f13b247cc4da943f13aa153c92d49a1879a17941a481c2834b0f342f28349137e3fcc7ef81c30b061a9c466923d246e236440d82dd0592483c1ec83c125261f543ba86df1c662f8c27280b9249e530c0d289a1252a26da7f9c01f0856488a419c3db106627d27efc349003e26fc29b894d06920f344a182dd078a483a73dc4671cf526fe30c860d0daa0f34b6c8fdf09ca26fc4af82e9240255ba7efcff31c660ba4676d3790751257e30c801d04ce0f343f482e9090d132e1478fde879b0f34b6c800f0c3218344af81dd0db6132a4afc1b512bd0f360078619003a0f3405b904c92bf0b8c4af4349836606fc08b838d2db2186430686db09960d244b044cb8c320074133854a8693183430c86db001e0774265851b001e18340ee869b2db2186400e826706920ea4676832ea09b099c1d4432f8b3a47bc1974937878a4ae2243c487126e413413e90ca8bdb4fe42f64c8f991e2ad41ed8b80991f0fbc1ec8ad68ffb1db463783208d2b01dc28380f08d131a249d2432d81c203b464741c7838e072c1964655a3a657cc190440d90660f6c206410983b64f2203dc36500f5041e1c586952809015e2be851d06b60cd4956956324d24dd402b8655020e04240ba87fd2d1d50e633f8759182d50d6af287cca7bb0f9caac934aa7630e2c9d850478eb21f1482353b38ba251ba266d67522f61332975c4f50b065adc97545a189ea0f6427585a11a8e153c9d9492ba9f6595c4958759105a4f74935542fa7f217aa836c28904e6419c836879520b1121e49b826f0512423a23cc479090e15ca4d1c21313453f46b7a942f201209f47e8542f84ea0a3c847542b95d2193c61b4f4b84fa3d2a7a7d42b1d2a0a4c7a7542b851e0a34750542584de3a9c2948ee0a0830a1c13d8f970a524102a10c27b20bd5056146827b2829506614990ca8237164408d54078152505c8d085c8a8070ebcaaf453d861e14f29afcf531c6146de805915905223d0a81ac5452069046e08d966496db4d7c5b64ea5836a28ba4f8c09913e1318e8db966e93e327c463184fd18e9324664894209c3729aca058a2c91eb0b34372871288e311cc47a847098e7142c639928c99230b34648497992f2386c07080e71d494ebe9d78268a7ff1a24b404df59bea) (q (ReplayFast.packedGroup 6 0x176c94d8a7d0b7a114c2db87370e521c7c1d48e31259a5854b1381cd008601848c94a7d88a6144426e84db0e4a1c6438f83a92c4e55fa4f4c0570bb6144c9ad81b70be72c2456281c787b2248a02bc1b70bb649640df926d0a6e16549ad805715ea2bdc0e38acb07aa1e0c99f8ab8838f288cbbf837b012a2aa42f983651cd1015e1ed8057124629f202bc1250a76015c0e3977f0f120dec04a87bb0e7249e458f80d916a9071e09283db17b22f6c83c80c10a9e45f202bc3db26ea0d6ca0780c1038e27a402b8c56a4f30b6c03a8e5ca4df5a145d3526d95fe3bac62a52598fb6485662a81b715fe3bae1ed892296a34dec97643619dd6388a1acd21506b20d845a8523b9dae3a640728ee2a447000490ed21d04de09f46c1521d9ae209cc6da436186c229ea37ac6f523754806a4487310a9547be8da9692803b289c00e8abc9f8301ac0104e2988ce11b472182751c5138f6733827d1c79330e66191ef1f820a3c82e51ef84ea09f47f248bf876222fa8e4d1c51a26346669182891a3147168e28281051e360a8e2cdb5050a35c24c9c993000236d413c8d189bc346ec24543df87be5d7a290c5bf0b7a37842908dae9d2739d474987c51d2146de3b184fd184d467e27e84332e6615e28cec05905b9338ea0b86dd2d59320e8c18ce325f924165f6804f120a320a708ce11015214442ef85db2209464e28885932a5e4c4c34181910e9a49aa882d41711fe15846f34e118a22177c0e8941709ba137c2ad856f0ada158422d86bf0dba53349018009015a06fc2ed8537247628342fc961718d61c9438c83b12a020c4c0ed835106b237aa641cc831c2141fe1ec92989c274f7c50e4c6f9c2603947264bed97da31ba150d37d0542023a83ec11d022a0082830ce2505023932820d06120fa4104711507d850a0a2471350619cb238bc1408e70968b2d1427e8b46a0830a3c7274fcb822a047416e439187224452789cf3505123be274fc4e109be156ca204e1b8152519ca4849038d6202744814d65813e018c0104905920a35940274de19bc2377c2e44df98aae3c4a482cd651bf1195e32b8904996b0be4b1a4ca398022ff43278ad693371e244cd4c89ac3a035425097731fe11b5e25586d698f71d8c28084ed18f5320e07280df1bfd2fb60718bec98df3a7c0769278988f116c5014c1d8a02140c033458f8bba163a4dac9b50ec51d9642986410db5163e2c787652381040e081802092f70bbc4bd4c178c46194410a867897db359474f80db1df12ef65de8bed216209bc83a4bed85123f2a5ded0ff20c209cc84f47179b82336c1438d8a8bdf1c5ca7c85ee953f1cb439887b49537427c78c827120c12a5e3f38eb4951f189c233864d2c7529e60c6819510c129ae90e91c8949f05fc6354a2d842240520d1c3d7017e068cb31442d953629e41e2842c942731bc3b6831a885b10b45168a9b142629e245bc8b7291d10b65de8a9b14f2293c1ec8a8f14d64da454f91f30a7629742168a96951f2a6c53c8bbd151e0f3cb389166977b06dc0334a9b90ba06d454d8a2c96270f148dc48bb87b622ea54dca8f1a5a293a50bc3c525551f363e68067037e285c0db92fe942f1f3403381bf0a762a5a509d1b9149d1f363e68a97208206cc58747cd8bba284c0de8119253a1d6494f83790366174450b88b726d21f341e28c4a942f0f1cae293c2942717442f2811f0a761f8c54f8a1314f241f49b44a13836a2fb470d46a9a2d21d8a29ecc350d52312a19ac58f0ede328c18e83210d3e14f202bc1250afa0d6c9c683351f1e015c414907e87d30f0c1f4485d8382019a1f4c2c310b90f8e1f8925680cf441454d8c47036a2c4c09280672ba63222033cc47036a44145898a9b2326311c1f48a5d00ce284c65a4067988e0fa40da910516262a6c52e8a130fc60f8c60e8bbd2d0a22cc0339445142e320c3ac81050baa305a1f1d10507c62a6a8c9c3e318390fa662383e9036a2c4a1f4cbbd07d202fc8828a9b024e4dca882c1bd188d34ae78c8ef51a560a24a238f2aa0ff08340a94c47988e0f143f48004a0832ee4696876288270b541df84128d1f0f443474d4789da4cfc2a78d4698cf335c3dc4a85950a30ac6338be715f909b6000904104de09b468c50419ae209d4689503985123cea819c3c3183d406e17c831a8d430b645b8465d8cba1a8276cd0091dde09bc76c5009850e09ec81c4a69a71e29a2801d0031f7b3ef4143826f1bf9400e804828704f6400a804cec104de3b6c0a48ea6a00740ec0a48f969fe73bec13d90449f7b37fc13d8e3a990f321460d8c871f7a2c4279bd1051e6d3f7e8718795222d3f2e13e903e9d5b366c1d44e519ca23f7c14382891e623cfc2948eac9f7732f47e590ef1f7609c47cc852920c53f7e9b2829308dd3f2e820942508dd3b1e2638ec704fa573c96f90989d8f412c81d879520893a06a7180b69ca343bc7dd828b1f52442429491209c67065cb004e0d82ee4f7210dc1490436368e6d1807c920b1afc30f400f801e24126fbc00f2975373600793609a83003c9d84d0f801e4bc265cc00f19710f7e00783de91e7003c479429b801e0a6a1dac00f0769335e007926c99ab003c9a64cb5801e335263ec00f19ad1a0e007868298eb003c9454c6b801e583a60cc00f263504fe007813e8d77003c35d4bf1801e32d25f1c00f1d01) (ReplayFast.packedGroup 6 0x108c0ce8ee5083e06d477f830f29d93bfe13d94ed11220c5c1148ef1869a52147818f9b20b639048288ee9a5ee20741c74ee588460012770c7dd1d693b7e7598271050e418a765c28704f640ea764ced91e093b0e3ca86252e060dba716ce2d1d913ade759826f1dc1388e7118ee896ab3b945aa8f1e9c73108475a4e2d9d9609bc7664e239c463bfa6fecf5d1bf9388e1378f2295372a6c76f8ef49afb186c36d4d51858635426bdccbb050232ba6b4d16d276e0a346abcfe720161e548024c15982a4c7414682871fa530567788f0d05023ada607d0a3051a3f5a580c31b074e539a4eac00902a9217e255885e92c3419480e90a292870e140ee44b9928609ec13a8ec2883738b413a8e46833b067420f84b886c30d84140841a897356c425c4569807206f474044b9833a3c440ce84211c71106e4ea8e22833b1b64ad889610fc21cbc3ee87190e52108c20d80b30d8a10740de81b5031a06440ca8f872b82010ca8b8cff275a1adcb5784df09722ed40ce8f651eb209bc7ba419d99fe331c16b85d10bd6233446791b5244a15a4092819d02ee303c60d8d1d182915a6572933b161112e635b84df2d5e1b1425c8cc727f217ac46792250f9e1f242b4875f18f512e6362890f097215a4327850109ea2c0225cc4b913692586ad8841b25c22e1c4b080432a2e552450182e3032a1ad435b8d571b82370c4294d579ad2122c000826f1b15258620d8f848af742144b08c7a8ad315a44298d7d04de355a2b4c00104de35ea2accdc1000209d4694441b8c7e1b6c35a86b70d721b642ac92e90a3e3f14211857b0e5e010c187848b083636b49d68d7301ca33c220dc423083a122c1d9856b0ad20d44a99841a9f8b18fc36d855925d2147c35a86b70d721b647e2954905c6122c0028d699ad209bc6c64fc58a3e322c24545598d6a1adc35c86d90fba3f0424585590ad2322c3dd869b2b553f062ab85631b8200043dd826f04ea1cb434d95491a253b7e143826f1dbd15ee7e2857a8993089c264457b8af63f043ee8c671f0d3f16211857b1f0e09b45d98fc50c7e3f2636d85dd10a53f16211818d29113f0636c857a9f0f108ca4484211f0b06441904f7187862ad237bc4dd09be116439286f69ebf1cc436c4f4f9fee3cac14690fe9e9727c49b684f69e77438c13f8f0c9c7b38f47304e6f9d1e39bc13e8e469e07408413d900e966b0ca459a81e0921f440448790da9df73cec3ca8f3e9aa7139427b918313e12d865b08d5300cd3bae8e392a29da7244c0464e2f9b3e084c69c4b8b8aca15842928fc093ef27dc5c54ac19ebe2b041478ed293b7276c717827d051e3f22717d08304ea3ffa710ce2104fa38ba769cf4b1ebd3afe88b8e71044e438a74ccf3504f6420a687d613258109de13b8d0e9d2b190cbc34c6d98da3b94149908698db09f413d8f3a935726ac9d341a59da6069413d8c6c9c27422c88f8275200d348e6da8cd3051a348a6b2c2a91a2356b47e84d0f9d323a5413a8e9c98db09d475f43aba82e0eac55d4b2193ba2c82633d3952bd11836306948896fb3b6c778826f1e192d561378efa935726ac78a828d1fc92c2e13e8f409577505cb0891f704c506960d28ee4951f5dbc28880d4944b3d3c5be4a178032002c05b42ab8556427a4fbc9f704fa09d47fb49f79f8a0a3c83a49e9a15a506478149e18e721caca80492b8dda4baa493c3d5082249ec43f42a180b20a82347c92524921a3a487c79521f922fe2db851f0b1a4664959878b1a1e1a0c49348b3a34e07b2441c12507b6104443f8883247a20b4b9f87d280af04ac02b485f8e0e2a3a41cd2e118cd20be2ea89f6904f0c4c4f0479f8762500a3aac5d526ed12d616c84b48ea3099471841e1842607821a7c5d5069d195e3aa88be8c73073c6b245f383a2195a084c38b0211169e02193ac8aa3074c3a8861e899b02a431c44b58a0612d20cfc3c5033d0e269708d10825310cc44d88b32f3e15e2063c0c70dda133206cc8392cdd015e02b85a724d1015e3c18827281900762ed801d00c24a6c3c8805726b6165429b81b7037e035406c8129157629245d4882f0f261e245bc4129859204a451292e3160104a616483d9080202fc9658f871ee20d5c2a8885e81b3007429b81b712460f6c1ec8f85157900760db801d0be606dc0df83db1246036200ec0610bb64a6c0db81bf0bca007405d879f142e1d8a00ec0610bb64a6c0db81bf0bca243c1c48e13144a257c4b38929003a19fc2888129121a28a2487c77906d24adc9d08ab512562ae4b29930d157d01860308eeb16aa38443ed81b700c231b458589e9121e2b12636cb551c2206dc0308f85037e00725aacb55036e31b41e39257156531b6491806098af4c3c4944b55836e0184933892280c306fc0db806094fb183c0e6861b0db638c2030c0610ec61f6c53e8b09144a0da48b283d91255285e1ed8a1694fb1f6c06ccb13125501863ed8a7d037e2d5454881b716120494495806101b231b25aac1bf036e1f6c59f8a2506d24e844954a7d8fb606dc0df879f9256594ca7587590f3e2c249318c0e8f3f0f643bc879f2cae498c532479f944a2b6c1b483c10f3d24ae2f28e1317622aecb5a892b0ec50186708819b0bb6164c94d85b714fa128403089272afe587496687250e321bcc1d48e310322073432491d323862bd63b4861e80c3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12440ee81e923ca08bc909869d0d2e00c400084d3075a06dc2868603171609841fd83dc8c0700c400085c10b7e5c14ad083dd87ba35d469582871b49134e2e085bd03823f6c70d841d03490bde11795aa821f0644001c5c10b7e15842b185650aae000c323830f062a043c17b8495232e134c50a95b91a0e56a400083bb244635b46b5822f0d3e008c377839d06a629b45298a608bf709f413d8cd289a7000c17b85570ac2125408785c10b5e35c412084d285ef000c187810f0bf622446b58d71062a191c0e685c10ac2158c2b285571b02564c116848f1a5e0d4ca0082f71b0e199c17989f900020e741578b728bf7043c00186471b8e35c46c19223052656e465d410f80060c3c15f810f0bf6000450a921d039a275c0e4954904de564c1168d051b5236bc6c78cef1a6a00d421480fd013a313c59545fb8b8216bcae142ad85ee199a087ca0b0ac2155c24a8491021e56e445c81e90512334a0f4c72b288d043e00183150aca465c2ab85610922125450582bf039a187466289872446008c2fd872b0b4e1b0c8d28a448007043c0018a152b7200046c4826f1b79043e50a95b90002010c2b085571a0e12542478891047e3a040df86030ad25b1c6e0827d1be1000e50a95b908be1b5c4be8d031af2263c01a888b111e21244108d030002010c91193ad2a9233a41008111021e000c07e8d6b060e35b43779593045a35fc6978651055a07a236bca150dae1c6c28f95b924460b541618023172d1b5e50a95b90c3b09bc00046038ac6155c65b457b98f63772264ccc50f8a336222ec27b19b510ee6fc8db51ae2261c6dc870508590eb63f681a59be237041448d8a833b00c4000417d99b2332c6608cbb1966333c65586310f2a0b6466e4031806233141378cba806309ec1388d7080471b6401186b900620eb40be93950db618fc0d2417d82fa108c0118889075a06d40e08155001205fca0b82e300621ccc35c97552a2a06740de94e3000a10ec26482b90926004400c81410e3a1ccc26f975506864e5436d845d0c7e5bc41908d690b3e1e3c0c98bb52f220ac42e48cdf051a32aa264c02311120674adb443b82fa0eb4011888902aa0044171834303f647c21d6c41f02f90dce6bd8fe082fb05f401186b9033a4e5436c86db0c8618fc0d28425038206f40da87dd11121ae436d8643182a18fc732863729de1e5436c83432036405c17889a109910bc651f8aad1562518459b41a59fda2c020bec031033a1084a794031a95a008e0ce81a52912008c18a819d034a52240118317061e0bc476c817d00623a9c76b81c1036a06f4321840116fa0eb46c08fbd20060e3c1108a3d14361ffc327887306e50eb60ce81a52912190c1d684098d661b6a1d6c1a5033a52240118317061e0bc476c817d00621b640ec82010dfe2df476b81bd0c8610ac71183ad141a17744a593950ee63adc3c8869b16aa1934313867708122394801884901a2210471643ad8db200c40ce81a52912008c18b85c7061e0bc476c817d038206d40de8eb5083a1f743978a9b1ac60e5c534900300b248ea018c6d9034a067475a82f1034a008c0ce9489062e0c3c14383151d963b640be8f9701fa00b420e87dd207e319c1cb83250a4e00c2178c17d034a067476e903d20de1b6439780eb12c105f60d2819d2912008c18b85c7061e07040da81bd0c8610ec0be8ec904de3aac7ec80fd1d6a242c20e8e230db22a6c6b187dd0e520c941cf8a6916aa0bc40a4864d0ff6380c4268d81045a0a7c716417d887606940ce948900460c3c77786d9033a0694011843b1de607040da81bd1dc2522418a8b7d073a0bbc18b85c70c860eb421586db18ce1adc35985dd2b6e056c7118a6902fa05ec801803d1b0208b45068e2d01060c9c1578c1916e510ee0ce81a52912008c18b827b04e23e8458190ad1f2600b484c86d90fba0c3c633857b0a4e03f4192839f0063180c17840238db206940ce948900463a54100974f23a610ec76f8eb500621cbc39487190c3a1b5c143896120ce217c83546d78062410c822885f20911876018827b04e22584854885f214915ee804909304e2413a25cc61d04f609c4852443b833a069475a80230326062c0d2819d29120c4c5be830d1d923a541008cbd0c860eb4200841d0e521c6454d8b551c461b6c1928ec31976214a011c1a5033a38e40ce81a5197a5224ba791d31f761d8c05a864316fa008c0ee843b05861b649c88bbb0f2a3ad43948b54887706940ce94890c86008c0ee974f23a63eec3b18cbd1d6618c436c80b51de63b5c5be81c1036a06f465e94890dfe4e4467f80791d82564c1168ff31c5a1e54bb48805190901e654a8a290c9e2a62011c19d034a5224ba781bd23a63eec3b180b5197a008c01e81d91fba3b047598ea91bfe044451d863100f210ec41241a5884606740de81b5083e10640d283430db20b8ca7687330e5a1c743218891237a3a540ee84930b8e001cac28d6303f637f425c93251a9112e67968e051d9e0abcb7c41a59de2107c0ce81c11dca09ec0da84230db21c74171872d0e66069436d86b71e0646f474a81dd2e9e0024b56857a834b09ec14686430c82355c7e384b9034a35dc01886d69de3106431f8ef102fe5abc36d4ef1883218fc772827b083e06d477f8f0311223a540ee830f0686001c0fd8ef09e070afca0a4eff8832) (ReplayFast.packedGroup 6 0x140432e499b8706266a5bed02b17320f945fe46178c2e09925b9c709226d1976b4e85a324d108be117865c894b1cdc3d784a496d32da4145828722452da67a082891e4d2c961688b6895370afc54d8e310b765404581c0a31603065447f4ac9814646ecb5e848a955b06341db8de09537471468c4a95948a0f94530467b88d61944264867a869702a404f834a94a70e34b98959306411f0e35a87c2947b23546474a2da0e239042359072945307340e88e30943708b4ac04a0b981e3be2063c3ef018d275e2ca928293433b7c75b49878bb6596a4a9c01d0e15250ead480431a1d242e1bd8dba87270e4c18e48bf9f023ddc2948f488d2f384c34b827d051e3f3a45ccb9f1c420a3c13a8e4891671cec39887a2911f308c2768c249117038c06f8e0b051e37ea439d001051a3ce242fc7890b2a1eea413c27d0f8a4242401d13904fa41da3ffc5c70fe517ce1c685f28ff73704694828f1be11e3e1e28c3e8e9340a48348f7d2ed2445a377d123223a443481695231ce91b5ea1093b68d9f43dc1498f168d8714a43b146b39fd61cec7fa469798fe384a318cf4f0c620a4c1478eba8c632c947f4461d8e721cec3da46038fce0aa22f9c1170641170600481dc8af7140407c881711a6459a28bc5170af609fc14990588af73b6c13e8f3a8a432144465884b111a11acb5286cf182d145e82e8f1504f6438a264c8e7111a02d4b5244a98086250a22ed16d07ba09f484443dd959e0eee8ac879522a50e765648bd086e70934922433f9c9e28b484c42f386e63f84143828d1a250ab604a80d524fa1c2c70a41ed80b200820d6c59d07061e243fe81352e620be465a925d045a36020bec135117e54ea03fc6bf0e7d00c603f8020800300c40de80310aae108c28f8001038217ec2e085bf0ac616bc20c81b502fa066418b830d29961edc1c481ad2d92321a0d6c5af006217040cc82e31d2a366c1ce417d8062108c2b1851f000206d42ab81c102fa17ec68381910f7606b403c417d8062000c11f81bd012900c600181ed008600c411f975a806307b42fd895303da341c0c882ad02fa07b40c88d07006200042fd851f000647746e88d9f1bbe3294685846b02922a02156c0010bf6147c00191dd1b5232644c38daf08d62a020f6c0310a3e000c8ee800105d2147c3b181ed0e764d020f6c33f1996334c2548ccc80630ba439885610b7a1ccc38e84db15a6000428f857a800300c40118000835b34346d08149194d00060d681ed0c3a00c432185fb00020ba4291851f0e623f043b940018062000428f800323ba0ab417441ed800228520d6c0010062190c0e685c10b7e148c2b085630b5e0664683894d035a199c179861f07760c3c00085c10062147c00191dd0b7a1584b5786b3014e138c0f682ad8e6237d20f6c51f0006477428b91b11b9e34242948dda8003064400041cb8d661c7470e400180623a540e581ed00021b64398845d1b8107b611482410ac2158c17994cd0ccd072e2b1830d1d2a08a412085c10b7e15841dd82f30cce1c74a23406b8846522a018c031061a17042d781990a3e000c8ee8031061e1c6c035817d84fa56e4000406b8062147c00191dd061a0c3c5e340318062364c2d7806b0b8236d415680010332126469c84c90bf6367c19381cb0a3e000c8ee8dd108520c5c0be86310e920f741ca8e3710ca1fec426880303da1aac8f08cf68993148c32986511bd2377c31e85f283db34e402a80030ac6155c0f681eb057608047178de9104e23a46ef43dd8e920c9ca6694911bd233dc32982bb00aa22cc3558264806301ac0188499073b0ab4000403180621a5c2b185650bf60d4c2d7851f0006477403585c1073a0f743018317064e13241498da9193212bc5ec846b07121482018c6970bf6147c00191dd00d608fc18b959300621f140be469780d62852301ccc10526365a1eecd8f052632fa1cecd35052632ca035c39d008607342e085bf0a4a15842b283bb07ba126405186090042371c9d6806a873b064430e80011a0e17ec28f800323ba1a5c6fc86c31ba2367c6858d931bbe329423581490c060e7453146c384fa180a34bd6230639187602181cd0932028c8fc94910c12371c5c546039a0e17ec28f800323ba158c2b28d970e3636a46c78daf0c8e47f4b11894d22d632644c383531a6a11ac1938a568bf708f420f82e489a710a401a89bd2eba222a1eec5c10b7e50ec1dd43ad8a3e474a156c5fb1b6a09fc662417d99b20a4c6f6410f875a05f445c40038a3e474c00140318ac6155c3dc8da91b7a365c6d78cc51a6a12bc3ca821316c5000e001830d062e0c4c2b0855700620e2424a88910062155c2b0800306260c5c1868389092a08fc2b187b9055a043c149827f1b5236f46cb8daf000212bc3ca849916c6084c69a410f80060c4c18b830d00620e240878db507ba17ec24c8000871318f41c443dd80060c4c6cf830d1b2634e419385630aca0d4c18b85610aae12543dc8b7f1bbe08fc7178b36855b000c18b810f19b233143e28cd28063043c00180311d2a07a61d68cc502fb334c1448cba8063158c2ab800306260c5c0f48561091e125408780310002011c29281db2b9a08b416e817d075a0ab417943ad875a2fac6b843ad850e0a4c6c141e9821e00c40008003061a0c5c1898047039a148c2b085630aca155cac9863d0be6)) (q (ReplayFast.packedGroup 6 0x1e7e3a18785a916448a3a3c2e50e87108c89146a39efa3c8406f9110894b1294891468da87641a2340c11f23a5195e39b91228c33083411290292c36445a2f9c03d143608b430381dc89af32fc890443d887a5342136c63f062e09b43739488887b282c14082871d7909b618b863f2b622ecc13686db0d6a1adc719434f97fa4d0c5fb433b89be136c0c684d6867336fc7b143359fa2480c15441e596520afc5b781b5037a2ac451f8b63017e160c402418f831e429402193ad01c23dea0c7c18f04520b94211911c831f063c0c89027066a446c2d38f7b00a600ac03684311f4e14a4088881d104a56e442488932e4a550c0f2898f22320ca4608884521f90cd618b830f1f4e3ba4867418f829206447d3418393b622e40718ac080c3060c0c780610fce0cd47e880a32342505c3fd8b3b0915018619a85db00c24a6c47193d30bbe0ce43b18fd1014616ac47f80411be90ce619a85db00c2177c3688fd1014637c447f4061836e063c0df85e5066a060c03091eb06760ce4368843d0bb6177c4ed8dd7014623fa19dc18f030630dc574877923f50ce60c781830bca06dc19a8061037e47ac2ef84ed069e113c61f91950b6e114c2c98191063e0c84177835711e22f5c19d833905f215cc8fc8992869f2bcc3688191064249ac1ab834f15d90cd60c7854b2a02505c19a82a90e4a1cec0db85f3144a137c030927c8be7505c0549379151d0cd60c781830c050ad61d3971104c9063e0c7950108460aa20cbcd23051e0a4c657418f8e8e2fac20f8f848317480c39f4183831e062c0c18e31056a480c3a0418b8306065c7c24183aa02060c3ed81970015060ea8082a90fba0b9439b854b071617cc18d832116ba195c08e8183074e46fc131861904aa0044993808e830732c42a5818b0386064c0c196170f3e4c12005c00b0f69063e272818f2a0222cc154418f831e18740cbc38707160b920c7c2b51c6216ec8e480a3066a480c39f87b1064201040c7819725824ebc1d8831a866b064471885bb063e0ad466c83210cae57d4820920723920e1c1c5838d19a6517c3858b57078a0b5487742b580161a6c15a838705c90ad634d95ab03f32fac718400b8d36002cad58f8480171a3434d81f900161e244d395010a9632c419087370f6e155c0c983aa80170cd415a878503f21a3434d83a92a02077402380090016238418e433583f21a3434d873913c20ea40ee8047063a0e9c00b42b5866a1a3434d872107520ad4a8043358fba07e420c874283f31a64340868d0d362c2c35187dd084a4b4439c81f9164a564c0ee91bd008e0cd45298cad1d2628245a94cad964a46f402387dd195933a681782931d9d32b650483910ec63e9470f82111daa0a4c81b4b258fba0aa2585c68d0d361e244d395010a961cdc9688dc906a2463c17c801104c5269e0ee8047063a0be400b46a38d4654044b2c73705511a8e34686990d36564c0ee8007008e0cd4351878512ca1cd44f44965a37a39444828763132a06cc48a80b516ae37fa3c2c69b05c91c3678790db0526439a351c54b0752090417242ed8f0a043e84782931dd9005e31e810f03ba001c38680170e6e55d417281dd0012098c20c8dc929be06d4a4240178e1a043c18e863d002e4a243518cad05da108c20c8dc885db043c176870c8f0b09ec58540178e1a043c31e859905da108ca2687b70f0a005a386c10f1d59185e3b189a7016a57fc5928efc821f09041d48617063a076434d869f04820cd40e689e90f4e1c34087841d033228340bd87f50609043e120810f0752565455d470da3ba394438685db0fd11c363ef89f10a36269c4b287628cf73a448a191531e8240dc1dd867a844f089c8a941ed8072027c0f647058e1a45548a987052189337e75884af1f711c36b6790cb0e021c3486646d3a6a6187a30dc60f0c361b4c5144cdb8aba4f6266cc0450b55334e05193070915333eaff8762999b0e0442f4ccb8bee0aa203fc07f07513316180861e93d32da44f44cc19a963a64149827d1dc529f612097508dfb3fe471546a38c16184c35145438a861bf473c48238a86013c37ed12908d644b22a1c5431cee11b4895454388d239ea279c1d114f90b4e16989b686ff13cc37e837f0526150a279c82309e532fe855828b1e4932f634287e299770a1c7054cb785120a4c6ff4cb399e20a2467c4ca5994a0a2464c4c87851209f47cb4c7f990e31fa655ce31075256a4ad5864713c5329e1378e4880cb027c0324c8f9f3a09bc7d14709a14e445c384911e93c73b1c643906d13c63f7a63fd5cf18fe4322643d5cf051209bc8464c85851209cc833822320b131fe13e904a96ab410c13d8ef8897312e45aa4c7b80b22652627c17f13f11f8660a8c4f23a61f82627c30d18291f8660a87dd061e1f84011842305f256b4a4881bd1ca201e43b189b5016a457c4679225189e4cec56f4c4f8c9e35445dd4c19a82e56b413194cd2922366c0ec80111fb6479c60bc08f120912b625695a8917f305c60c826f117d30667b78f670a523d1a60bcf5b1ec214a47a24a2f945e0fbc5284c158046108c607ce312a022fae05191c90b762c025e3d5b5143d2dce8578b730e1a1c148994b7396e644c2255c98d09563a5c876427f9c8609fc703467b8c4e19ea5cfd4171bce345a495d1731865030e061892a971716c47ed4b7f8ec6) (q (ReplayFast.packedGroup 6 0xc3c86c416d9e663d0479e8e0f1daa18b4235802b00a61944bab415d82ba0a4c7998f3d1c1e3b54029852103c21064797415d9d2219ec0a483171f61052e844827b1e790516860826f210904b64f49203090d044e1559014821b1644b9e40fb8522380a04dc773269e33ea018c187006101c6132961104c64ba4056815a80d30d647df40299fe2025411f936f11fe152a012c029214e01a4012911f00e2448c39182c305aa4f12038c029214e44440758f2101ca3df407693ed1ce101a601490a7004a447c16c806926f20ea40da8071222203b4b138e7080e3009488f84d5013e06f40da91232a3e1c8c2108e71085a1a3487140698052429c16c81bd004a447c7be80e501ba444479081c10322448c7d48723084210b403390e302964e5a02ac1bf085900a63a18025223e0ba43929122804b00a4012805504521d1a012d029004a01568538055222200a407580e51e42169c7be402580d239c402a9111004a00a46da8db701d2038c7908f7d0e8606540c882e509463ea411e9069004e438c0a484f080d301c4014405580aa39c43cf90a7005201a407385a71e4101a63cf90a700aa1aac73840558f3e429c01280290dbe0154ac991170e1219340348f7d037a0344814968f109621443f888cb2246108420e90e3021a189412d890326d64482034c79f0052015402c85a7075206d44ca405580aa1e7c04d83a90b4e00a202ac79f01360ea4014803d214e00946da8db700aa40a411680d125ae01a411b814308be121488b90e32212189caa388eb10e217cc655832306e101567be90a720d20a7401280290dbe36cc0ef86532d1e0154425884d10a22454ac991cd0fe2232c43e8243222e1c24481917721c60e54261862522420c5c1878fa921a2415419380fd073e0fec17a819b0bfa1d2c07d95210e9216149f1934a8137096c014879f214e1b7cac991170e12193404d8243045a438c814810d1efa044c890862511ca212414f884121fe43441d39490822700a401e825b2b26445c12190e3045a40a40868f7d00b20b7418b830f03022652086c025005207546d98b2b00aa212c4268851239a232c3129121062e3ea418790d1064e03f40d782f50bfa18043a58cdd2a8e4b943cc84511c1a03ec45e885701ba0a5a07dc1450259026e3cf8915214d01c611f8746804b08043a380251efa429c3518029214e00947be820100e2034404a9029041e445c246854c80e3026c871816d040200a4038804302ba429c6da8db701f6445c1078d55205103ee10080292b5601c204dd0a70402088c110820b222e39c4abb902880e300947be90a701ba3c82012c201021a39c40128619214d00960868e71040200948f690290422438c20f80fa804b0434738802902263c8401291171d7e0854814849904560c1c83490ff21a20ecc82a81c90d62026c18982b304be26047d480710fee2152089c20102261d1c853411380860804112820d222e40a4031958d027218e2086c029040204343a390a7022656ac88b4113840200f498a822302ce438a086c113021a444479080eb214d044e1008029007a4c5402c80910b3636d46db848d08fa445c08690a70446083c87190290682561a086c2010e8d00de24583b1159100a601b8029069654047188db51b6e2c02014c79f005100be02293ac805300a4738802f021a1d0cbac410d805239c4a8095f51c6103ee32b82ea805f00dc7f790e3005e085c10e8205214e445c8f69028805f00dc0148e7121c601647f78db51b6e00bc7d48033022602a407d810d2dca071489086210c6a44242449509007e4e8c04885330a620b74097824d0cb20f7ca80410d805239c401b81b920523fbc41f884923c61a4207dc1131fde00bc7d48033006e00a4738805922221b7c88b8fd50c521934b718843108e0c8441088cb0cf2117c2339109007e191422593a305ba149c0a180fb0219044e7f7802f1f5200ccacc8037005239c488886df0a9600e40f680fb094a445c7ea86290c9a5b8c421884706422084465867908be119c9cf9109028619142258527021900be87180291ce2081c88b821f107e12940148e71007600dc02c81b905ba40a407d810121a20c9c08990a703ce212c01791cd2b11044e02c803b05ba0934089808c843f081c88b80291ce200ec01b8059109212940dc82dd205200ec8718037043e0c44868811310824c5412690a6894b38c43a185fe843f016497093fb043d081e01b80291ce244447f786690c521934383802f108e232c33b86791fbe081c890402f80763fbc0e2802f275a3c8210fc2dd03da152a103c45f08ce14d48844029a22200a40748f20805344443c290a7043e1ec46db80371b6a524436f80a9282e5dbc0c2940723c218248f6902900a63fbc1038029170e3404069910927ae18d423484a521c61a346d147b19fde00dc8f69029040e00a4834854b09e21a34871824b0e8d13c61579555109e2034358805300fa13c428485b2843f3fbc01491110dbe445c7ea86290c9a087c236949c8f0b03b488846ab81c23df2351c0e11ce11a360a481911f5115360729110806f00dc54d90a6806f1b7c3c28e710e861a8c7be82e5006e0804119824d22223f5481492ef0d561ac434640378f0a39c43518f7d1fde35bc1729117040208cc3149029170e153401b91088f0b3df43a180e30f0a4442351c6a32a02) (ReplayFast.packedGroup 6 0xc3c183830d002e0be4211841d004637ac16b95b7036a474c72889b50ec6140405a822104ee1cd43688efb16220fb45f742d7856a1f8a126c51904990ad629d830d061e0ad421180230fba005c1d483af05ae07640ed82f90fba108c0cc81b5037a252c7288ccf14ba019c2168b0f0b062dec99e42d7a37a476c7288616856b0c1c15a82d7060e0c3c17387b50e5a002a16bc01705f20bfc15542b5861e0c1c00b82f905fe29f4155c425056a3ad2152c4190ffd096e20e89e883bf01b414e413f850e0a2c01240d18fba16644f84071850a009200bc02301a2108c17a8fd100e203446838191032a107c20c82f508462b3c12d830f0f6a005c8de86e9027e209c002413f804a0eec847913922b23ec48a183990a52306a00bc07101a2341c20f842304b60c3c3da82f5159e06d40de84190166005c200820105c608a411f80051006077c13e8399077604fc534425b80e203446838191083e106417a842308020c74b11864723fa00144a6820110060d340ef827d206e133c86c4217800a392c13e8e9083cf158c1aa92ba81a301c4ad6807103220344089c1e7004a3e641398fa081a306d408980d1004a121c20e8bbd0daa1b341f393e084174164139909881a30344087c41d090d0346087820b022601c400b81bd01a2052421681bd0786290c6398a1e81a306f405981f501a210b416c850b01f2205c46993ce81a306f471880d12b262ef410b94852bbe3baa10bce3101a2564c105813f06c6278c187834d0786085a09fc583027e2c5c47d8ae4827f0f0c6108b8f05b202fc6ae4113821e01c4155841d182a1f740de81b503220bd45de8113041604fc0f3814903ea564c068825b290a0d3418789e3171e0fbc57241f583ea329c72c41f584fa0a2471d41e7990e323a09fc3c314d1044e155841d05ea01c40c887dd182a043c00b813f1f4242645de81b5037a079c0a48e4f01a2393cac981bd036a2ef40f39485069a044c187829d13c62ec20f3c2d70c9e2f1a09fc02500e2043c155841d182a06f40da82f5054a2ef49118191032a0634514840104e641647cc9485064604e409f906b05a207d4806834d03ce0c3c4268c7f10e23b0c1b690670292564c71f41f5804a09cc021863901a20ce40708e3e827f010c38f86bd190a57546a480a103b604fc17e81f4854b34dc2f082a501aa0c42152cbbd054a096ca984311996633aa17ad5ad00e10aae03895ad090d043e2108487070a01c48dd91f923d21b0464591c9091501c60388421021e27a214ed15f016a464212dc3e507ce3dc2112ccb71cb101c608783a92a0201c46cd42179796193c5634071821e54040ec89e9036a0ea410b841d03d228a411287dd290a096c2d685dd032601c43f0831c84b7098c0088a0d15760c342b58d84846f07640ed894b23a6047c506422587525244a6691bb1fb60892087c42305620844154825b000208dc0ed823f04820764002810f1575093627b8220846f08446cd82a8821f252c08742259e960886110822527e63c72112c2931e25088601290bf050e3cd2107c38f1b3a5d9a00bc017044a3d4c11295ad041e06d400b8225198e085e20e8237052e09da107c20f042e019c14e82ab070e005c21281b507fd083e10781bd002e085c033829d05563064112420f802e085c14e82252b5a06d403382ab13d210743d594cd0441005e10b8067053a0aac1c3822508460ac410780010932001420c81b51592005c187834d049a21a4674870d064e43541498f06802f1ed400b8388841f083c1124017861a005a112c225084610640da8005198e200a155d0330d9a009214ec29d26be108c7e8935f041f108c107429d8f22085c14e838505565334ad6949105ea108c1588001048200140388abb276e2e2c1498d53077643d217ac2ab2b5a1e444f482170fc50aae1558225890e10740da822485db0f0c01242ab853a0e142118acf053a06f42118005048208a41c282ed05561172176c29d0846001412083850f2a0bb41ee827d21210bb614e81bd08460014114838505570c3c96e836308320d34126429d842e0b9c6cd8cab08420dd420b829c8417082c13e826f21390a760da8869084a440c5de829704ee47e430484a8852f0a4c14390b084ef3c6477a82891e5509361e18bc880e346ec0384217849a107413b8216825b04b439f42778832093212fc82707b909360da824d05620b8c12f8d9b04ee331ca6f427785c600040ca894284bf093421181b51a22331c318424d836a0894aed81b5049a307c58a83c307ce08de11b8024849b06f40da824d07864b74570812525e909360da8025198e08de7c98da71b4a0a2c5648f1884573c7c14589c4844f3c141459092844b331c5de4221998e2dca10fc2890995085e24395ad13d108461768ec4841f56b4154420da15a5e24793420ba0760a2482e42079ed609f47aa41eb9c8a42020efd05f2112404472586510652014c0f5884d166a21c44c1836f062e07563ca90908397443c84082751ff9071688380e304ed06e60e9831e835f0cf41a38318830f061c7cf8fab04fa072c7d841879f56480c7578293074a3ec2087c1870932043a0c3c41f02b906067489153042a40da0aec6cf02ba4c9414982271d2105b61008241045208f401186cf02bb05740b682931d22450c8a990370cf600ac2358053062e01f47d8880925ee)))) (q (q (ReplayFast.packedGroup 6 0x40e50181028317002c49585012731061e1b28830830304941ed819e80d3060452e8b2f00d21b9458c4069801601a45998b2d030229741708cc911f24afc0db8aa28303002c0348b33003a2cb2034c00b165a01a45518b3f166e061c0c0406980162cb4988818b00162cb41e2800b0bca1f9c0d98068831706dc0c08b32830f002c59683d716310606005853b166215dc35388d9110e27d4596416d829210420b1c14903223e820b0cfa121de03f4187909282bf38c41d48e4f00a206447d090ef2ece0c5484c415d99821cec1d4412d9582276c25f869681a3183c6be40a58abe15c46a0407980160fd2038d0eb21e612bc4c6402384da0c6a00bcc3100e1002e0058c150016008c7e88017032a002c01180a316761fec47f40178046005a038c079014a01c47fa40a5843e57c203cd0ad043e432a00bc2a900170294096838702ba01e4211895b0382005c15a82e301a2002c18b82a481a301e40ae812d014a108c4ad816280ff1ed43dd8787142101e605280790c7a07740ae812d00fe00240aa95ab13d101fe1c387df0f5605b203cc15f02c20574052812d070e008c03f80d1127e19840c0897500f210941f88d9a80f3008c0ae812d070e10743ef80790dea359c1264181814a05740af812d070e0584011807f01a22c8c49f407f870e1f7403f87b5209a191c2e040d18046057c0b0815d014a04b41c391bd039a06042f287df0b2a1ed43dd864719ae1afc0684181a77e2d84110415f82c202940968387039a00f46c086070c86191c6f587b5083a1f7c3ee8079002e4af418e944502be286c0bf931529c6025414d876b0302185c0c3806714ba490c557418785b21b34aff909521620c94597418183020d7c9c182d1136d060652e871305a505860ae80a51b890576052812d02ba1f7c00b841d02c255241c3842307c656ac5de95a90c0e06d40de8b8703fa4c5c49f875682bb008c0ae4161802e0ad41d9415d825a02944ad8210825b070409687e3025a057403c816102c70294a2382e713d1058600b83b3083a058a0aec15d014a56a432395ab0086552409691bd036a064449a81610302062c0c385ab13c5062e0b080a52b52191c0ae95ab0086552421181e50b56043a0c3cb6b0d421b349b24181955e019c3278b7082c304b43f180a52b52182c8de8647126a005c0c883c9037a181cad580432a924a942d58b87000a07f40b0415d8086005c20b8307270d04b60c381c1002e05fc05281a5025a0574210841f06260c1c0cc83b32a9256ac0c5415d825a07040c380a5237a24d400b816d03ba190c31e818103e6108c0ae83b3021e01e40f282070ad207da103c1bd03822a647528a5f24862a720fbc075042d057605281c1002e04b40c3816d03ba06040f981f705620004211863d0c8618240d281bd237a50ec0ae88fe830306041f141f3825a0704052818702da077431e8643034a06f40da81f7040e24fc69881f2840f1d5c5de8dc504ee0bc414b890e83e706f4052856929c607a447f83a8825b07040528187083a105c20c816d03ba190c31e812c834b005c0ca819300f21ffc20b831c830f070400b80a50c8e0c3c18b95a9054a1ffc20e802313d1060673591f082db010c02380790639058e20c8eb482c3209c0c0415da9c60574002410f84be45b2052c023014a058c0b0841d021e06540b681a5075505b66c68dc3051237ca087c023014a043c0b1c4190149058605284190046096c05240db81525dba068c70510b9029606894d701a2036c0528385084a001411f95b723a605b20abc0051306085c567827d02923ec2052c0db02c2010c0e080d10b5602dc2d383b3036a02940ab8fdb1aa650c20abc385084a08fc00281bd0322055c1878a7d04be085c5678803030e05245174161ab62358c3e08e1c82af341c122842481a3034406dc1c1002d034606d80d12b72358a0a0c97d05121c6a068c0db0f8250ec0e681c10f821efc0ed89fd02ae06d406d842108460ecc17f80d12c2a07b44f340d1884610841d9802318fa0c3c0e681c10f821efc0ed89fd02ae278c0da82ff0b8616e42df80db032206540de95c1170e470c0a080d102c21154332936f04ad034621084232bb620e47f180d12daa4dbc9aa89bf0b6905863f19629176a0ce445f820705862eea0abcbf11979036e0e084210846073400b807905ae076c1d986c101b6576c66b8e1d0b8e0c5c8f2851b13e2088206dc01700f24af406d83172cb5036e0ed8017039a0b5c4fe87e30d0a1bfc325807907661b042dc85bf18fa0e540da842108460c740828157004637ac06d825700da058c0f98025050e09dc7688f091df63cfc195816083e70a2414582271e4a09dc7668e37239e0a7a0b1cdeb138a058c0f98293062107ce3118227202a135c71b879510ca232c4d14163804a131c84a90c921620c940b0c7c714be2fcc7b48ad481b7005c03c80230d0a3f0c1d98c7d23c208b40f9963102c2264411283110526036c7b54161827e204417a82891df62ed20abc16302c2055c33143119e023bf43e28ef285eb3a841448e9a85af01e43f9801685571b3c872416d82da0b9a03cc307002e0bfc17c830f05ae0aac15f82b5061a56dc0da81bd0046474c17a86cf24620a4c7d89159228614a403c89b50ec6052414e42f5a24e44347d5928f0d850b8e32194470d720b8c6a142d7856a) (q (ReplayFast.packedGroup 6 0x24c0a880c5013201cc5d2409382a2031404c81730126015401680730859024e0b9809907b2024c0db81bf14462a2c43f8cf2812705cc0a88099005a024c37280c50a762a048b49235119a288c91e91f3233505ce04c818102e6024c00e824d01320f14165424d81322c4c57e41738302031404c83d902a217940398173116e314a0b9c099018a14ecb3d8af902e645a20c0c151018a02640db91f3012601cc7c78a5d22c605ce466923d08c1054604c8151036e024c0b98181079e349a0c0c173013205440db8093241e2e0a0b9c3c50131054604c8151037e024c0b983c5081d05ce0a88ad9030205cc57c41818a7603120b9c099079e06fc04985770ff10546005809902e62b640c0815115f9060604c8ab907820b2a0b9c173030202646038a63024a2e0c10fc9bb08c10606979809882e7002c04c8151803a070a062c00b01320604062801d037e06dc16a8a85043e05ccad28150843f5c7c04c4181813248540c0418f824a067a0c0c0990126093460483cf03022bfc0d98a8705aa160c3fc418181320934604809302ee21e202ac01d00a905ce04c8a2315fe06fc062415181322ae45f38ba68133002c04c809302a217746138c2322d2233c912817312da30b20b9c00b0132024c0a885dd184e45a44679225184605cc99d8bf482e7002c0b98099012605442ee936323e606045e64151801602640498173036629bc2c181810016063c6138099012605cc0d98a6f0b061a9c468882d119a48f44e589c7179a087c0828ce111de30b43ae8761172247cc5fa83e5287e1f542a987810dd605440a7860500ea507210fc00b031e309c04c809302e606cc53785830d4e233c9128985043e1d7c61691f317ea4cec611421f801602cc04c809302e606cc5378583043e47cc00f8bf4843f002c04c80930ba205cc0d98a6f0b061a9c46792250f921b140c78c270cfe14ac46888db119a48f461687e726d21de49c092af28120f1c3cd86df1856052440c86690e7a02e4272893a831f002c04c809302e606cc53785830d4e234446d88cf244a233491e85d102f2272429d811f185a1f9c4c293690ef24e0405983c70dbe063c5e68139103202e4150809f043e1d6495787c90f3630ac36286690e7a1cfc27293bc843f002c29f9265266e01142ae8e9300421fd4385418f801602640b981b3012629bc2c18181af362e420bac0dd199105ce0058ae70132024c5c887cb0a8d02660058c23013206040df8a6f036e2b9c092888f172202f6060942d0dda590a04cc00b184606dc57381bf14de02640058c23036e2b9c29b8c2b0d964b6c6a78b908133113c616402d80160314049821f0b9a15dc8b488cd119e48f444e9225036648dc12f8acb031e26744cf83db10f248d4a628073022e4a4c2d4817302ea1fa452e80990a362f643c0877f0eaa1b847d780bd0d9612dc016933884bf031414b824c843f06cc0bf918d012609dc062829718c1063e57f924117c1031610f81b32aba097c531836927422e0a039c25f012614ec14a91f3052e01cc5118a8107b615dc8b49293119a154c8da942d148d01ce8f9807315f227bc4f683db078a18aa039c00b2cda234441688cf244a19fc466923d0ba2160c1bd82f923e61bfc8ad80c50eb21d843ae831d0f96041494991870faa14b40a781510f0210a4015836500e61a6c1e288b71a4e1f3c6b0828b031e3c7a039caa9163e21e4375817300e50316b3688cf244a0f14ade4073acda236444388cd10f253140ba8073163e25c4062933880e70d949158831131201ca14bc1170359081eb36835b040d0a56049829507aa28cc4fa429581260a545bb8a572cda236444383d913e90a560d9853b04ee45a4466923d246e2b2cb428b7684ef2be45bf8bdc84bf1e4412f809306fa2494466923d246e257c5bb426d85921a3a12fc24d043f087c049424d8126093457f825f24de233212fd16718a909362f183c503662a1c9168be1258a0fcc126800b02fe0be43f392bd21ca0a841bb8f371ce909361ab91f105f2495c95e8fc31b321332049c00b01263194614824d15060da49d08ba2849b09340d98afa849b002c1268c288127002c614824d15f6024c0d98a828127002c049825f17bd024e0058c290126301412691f315f5024e0058093185206cc45d8afa8127002c6148a8301263194198973a81272a0c1368bdf01262e8a136c00b04bf30a412dc2d51f1d024e049800b016630a4164966b04ba0efc4408859052a1b4462840938016070c09e8c290a76317ca3c837b0f122a0c1e7966b04ba0efc43f88811f1221d433f8b59074224cc177835106a6456c04981ab0452378a126cb131745089e00582e8843f4da400587ca842f07f49b44211acda081e4f988d883fb16042e892a9080648320fbc00b0fda00120f9c6d1004906060f98c59030206dc57b4181801630940f98c59003a316c0df818114fd07ce0fe853b2d1a1a9c00581fd03ee300c0f98af7184a233491e91f3246e2f6a0fec00b18ba160461286a711b2221c0f98af7036629fc1b490e883ef002c61281f315ee06cc53f966d11b2221cb358ba083e731346968ba0834b1ca439581a483df396c72741e5807200f4a8041dd878a472a0e0c94f29e211b41b08c10835f4e5431f8fc92bd1008e0d78347067a008a0deca110f6906d60f790ac834b443473a84692229) (ReplayFast.packedGroup 6 0x385c73c84d91279013e0478537037e093c01680491c221444027841f09960e941dd807708663a148bf8e7c809f09fc29b81bf049e01240478e110a2217940db802d0b0a130c03b8e850a6613f4210804f069909fe06d808f0052062439092032a01093e06d80490052062428884530b264814a978d15008a540206dc08f0a2206dca0b80da809300a40c485110bb2162c486824f08a6489c024871f0e6e4b349d69500849f1444486808f0052062447195010e4a06dc06d95b72375023e0148189036e22e401481890a9614444ed8b8701c6585456040298bb600a2027c3ef279900a6014824f031214442d3804f03e608fcabf85110312093c01485a7009e07cc11f80010bbe00b48ef84a318223304636846708da09fc73f404f99da1d02014c24f0a2207340c48029011e1d04378804f05c6010c5c380b717c612840ed8c6a85c7093c0c48511011e1d0437883a9120a35341338453037e3fc2027c24f0312144404787410de61bc4171804e8017002c1a7459b80162df22cbc00b14790ab600582ac8ad7002c54a45698016180a2a6c00b0f1d0e76005839c8a7b002cb8b442f801610ba29ac00b194514ce00591b68a57002c29e452180162a5a28dc00b2e2513c600588d489af002ca1544cf80164c0a265c00b2329131e005935c8987002c8f5423b801608ea260c00b115112fe00589148973002c9e044b7801649f2254c00b098112960059370890b002c9bf445d8016262a135c00b04d5116e00589de889f002c5a6442b80162572175c00b05d5070e00581c2884b002c5a34423801630ba210c00b15d1107e0058c36883b002c5e74419801630d220bc00b13a5103e00589ce8807002c6194401801627421ffc00b187d0ff60058c3887f7002c61e43f780162e521fac00b14e50fc60058b4887db002c5fc43e780162baa1f2c00b17a10f8e0058c3a87bf002c5fd43dd801629d21e4c00b18810eee0058c448763002c5a743af80162a9a1d5c00b14e10e960058a7a8743002c53b439f801629521c9c00b14690e3e0058c008713002c59c438780162f0a1c2c00b17ed0dd60058a6086e3002c5fe436f801626ca1b6c00b0fc90d8600587e886bf002c3f5435980160fea1a8c00b17010d360058b928697002c58e434780162e5a1a0c00b17310cf60058b9a8677002c5ba433180162912195c00b15e50ca60058aee864f002c578432580162bb2188c00b15ad0bd60058ab685e3002c51042ef80160ff2173c00b18950b960058c48853f002c621426980162ffa072c00b17a5013e005802d011e093c288935b04d2039402786732d7e007461b404f801614440df829f009e00745a240e58a2206fc14f8e571c3203947424269837e0252047c00b0a2200a404780010bbe06dc0bf9660811f170c3e084dd0dee515a014c08f0376477c000824f031214442ef81bb005a06fc0db802905cd06ee94d87252309023e127851103121d0437886f305ca0ea437d826908b6114c004802d23be06ec0df808f05cd06ee28881bb182d0b960c495ad001606dc51e83fb17790b8e0e684530b26123c8e9864915ea2f52127c51126b6177c12782e305ca16f42e182ef048e0904482804325810bbe31e86a511d2196c27042e58a22137c26e871f28ad0b8e17180a90a22177c88242e38b4e093c288818907521cdc12085f90b2e0254288935b121a093c0c497710bf2165c14f8e92849f4a6c38f851108a6136c9ad80030b6e0734341869d0b261384250824f0b8a4a6c38f8593037e06dc0cc8c892b0a0c5ca75952e849f002c0e685df0086064465c878b0ea61d340df8392831314440c48637049e4e2436d424f8a220624394855b2d610706123824f06421a6c127824723560c620c4c1c10b86171428882e32afe00b4172890d2cce06dc17385db0bf2156c9c485570bbe0624174c00b192d0b9e00583fb147a150a0e0c51105ca176c2fc855b271206dc171957f121a599c01684db09ba1c7496393790382190c527800b07f628f441142e58a221cc438c82e508560b9c00c948881b7036c26f42e785ca1444171957f0e62545c01686b9291212e48ef8c111f7a11ac4d042e58e321cc4171957f0a22102cad881c12a2e1adc35a85db06750b8e17282e30e3200e416b93ad25990b8e17282e30c1e285c0f6915d05ad0246048805919050b9628882e50e621c642f8842b05ce006490042e7885614442ef8643007a52b436d819d2712311c42942e58a220b94173889108121d12173c2e50812144417342e58a22190c17282e79d3e5454a7642e58c860b9200cc6b904ce5454004801925f90b9638e8c3085c71444486943705af06fc9b742d3a6b245420eac73129d9052e9db916d04f61b5c0ea814a85971ca461842b5801616e42df87e70e7a1af40c895d48563002c3f342a58eb20a868f3802c853f002c4a942958c1a35da13bc3c50049097e3a7969483830704126c493005907ce00582e480ff0e2c03f408b811600b2024c049107506160c283f324a5063e9eb802c83034a5c3978c1082e7002c5ce41518db203161e281f281330f5c939409380160fda039c3c1000900b601682d5013100b600580c502e60544016809900e6024c8f98ab90f96063c52341738132024c0b98151005a024c523402d813206fc01641739f1e2dda039c09900e600740498ba480e7))) (q (ReplayFast.packedGroup 6 0x39a105c0e70b6a027c0ca8215239216ec105421581ce169c2da420b91fe38c20dac02505ae044c0a4820a82c7058c84c40e7838a06d407384d90505039e0da9501075200941388de3038a119439a82150456032428780e685072da48564215855a009413881c50e6a0a8c10a822a836b06d436c420f9f42424c1079098836b09c40da81c481cf00b48ef833508d6039c78d41b58e5e06d2138ce4f1c060a2c1418271004a389ca568e3e850b0b6416182d5067a0c7c1428e750e5e09ce012904104e6010c2d58e3e850b0b4418f80e1000a04343978025050a0aec2d38e31239216ec268819509990aee19c95b91e990ad68568e75002e03842d38f8281a701ac1138b870e661c9c94b902d224a3f4401682bb0146143c0698f82821b043439d82b505461cbc0fc42b5821a17dc15a43359c9e128485242b58546010c086872f004a1c8c39d86ff2b720ad422f82d7066a273480a4335866a429481e90a90c464be219ac27301c24eb47ab42b5805a477c28a83b7077612f435682b505af33d472742b58b660cdc157903c85470434397873b004a0ad4016828b0e761cbc012822b08d60b5c07382a31e350b5e15190a0856b009411586230dfe117c15182ad0ca219e447288e710922234145852f0586404cb5290a08517393c1458e02855b38d480a80e71d990a8ea808295a3a646f44ab825684a756742e4410d821a0c7c2da81c5008a027c12981cd23be474ca58858d2da24742129c10d0b6a071404f825300ca1d0436e8e30838b07144768fb4838b393c73680eb1c05060688e8e75042a40b2086c1f3014f0c7c053802d23be037c0048045021a1cc40aa94d2821b00943d18f6d08da043206fd1df27e24d1403040a7863e078406f802f014e060490c858d08820354b6889af034e37340e282398e620e420e2c54b047a145a0c0c02f23a6060400380090886034c22985b7173e1b6c2a54181a3a60ae4226864500c1037e18f818123a6037c1fc95f300c1037e8e981c504321e8c51280e301be380a10cc9d5057107160e282948303117c90c858d135e08640c08731034b39d424191148303078401281810e4a439411e833483030c7c37f81810546069475142198b1a125c2b389af23ae0c7c220843f0a3e5b5c2d580b71296280c05089fd0eca009411c929b0e4a086211cc23904aa01842178fd0847308f429d82b483c31bfc1ab803704720c7c0f087250e6200940f98255115e474c8ef92190b1a117c4d782a3046e47d40c081a501c63dfa151ce6d204a444c88783bd0c46239497c884920ca550c68b8f7883c3447473a902d222a038c074846d00a63e0c79380a722060784427880d2ece06447d54239806e0d5c39d87330e4e447473a902d004a4494029865103e6095411183450779088e22f91df252d044601b81110e761c94398802504330c7c01486ff036e03540c082191ef206947bf42198052007425b41a581c603a47a88f7b1d3a188c11c80450b563d5a0c0ce351ce639b44078e1482b309540f94111805200dc1ab81bf0bb606dc94d802d0222477c12a801d0559044601b9296821b03ec71340378e6e39d481687370e42449439c91150dfe1cb401286ad25de3e0c6e18dc101d23c9c0538d07013e3f44a0b91a1006e2ab204bc34b0dda0fc204ac3172a0218fc16b40918bea2502032c0650e521b62032c1f32a9201942ef85e11a3635cc6d882190a360b54397844f07e213d46d6406581220d840488195031a07cc0db85f50bee025408885b519b655fc2038064812b06fc98b809508ae101cb2c88608123025c01c8091037e3a0204bc72f03e6044423185b519b625244cb855b08a6025a048c72f032207cc01c8159021a00b4151840b012a4b5ca9682231a4206ccafa809082b30054acc8167262d0436397810d080e0644aa4818102ce056418c81a50641101e2b0851f07f2123a0d2c63f032a063442985511fc60ac20c0c10d0e5e064498b845700b6123cb2c899708f2132c8e1410d8e5e04340b483f921a60ac2048c299005a1cbc38c81a5030202443818407069513662fb836089971e941584111805a102c088897f063d088e0c08fb7034a088c81344ab8d960eaa111c2230426405219fc33f1a0e28aa250c46b2141118e088824c834b437486f846721c1060685190a508ce4282088c1a50301042e80a90a92a6e212c40f810b0222424c18790ee877739cc885846b22310ede71a902308d6409a1a7c3f507560f741d086d11a390c7e2498c1100590b8e0e681d101a23f4216bd50123aa5222160c3c1272d0a6eabf802c8107020c016428f8a4a23ca13fc361000909de4ab831e84bb0dec87c41f1876e07c44fe425987160962127d2a122c10816229802c839f1b3413b41bb8b2600b20c4d6df0059036e1b8935107bd035e0e780070022018c14d408f877e0974160903c80e343c41029030809312ac0384029809200a40c4808f005a176c0db80d71c62152cb1381ba81af023c01681b7009231eca0b93aa811f117c04780490a2206fc0db8ff119c5023e024802903120b5c2a5404f88423e441a64049831214442ef85e5011e384402480db049e06fc2ed8537036e013c13f84c3005a161403b828f0a6613f4231851d08420d343bc812501ae50b2147ce2b1d0e0a3c736427f805a132c1d28173065601dc05f83ef193e) (q (ReplayFast.packedGroup 6 0x21b4a4d802c80e70d84033828b05220a540398ae2852b14ec5879169119a48f491b8a5d06f6233c33f85770ba20be48ad8295063a1d641e29216852b0c5cb3c429180ce20cc145c53b00ce0c9c14f85770d4e2334142d68506790a0eb2b8c2084f3307463c427581764cac606420384063a32139c5c30b8a02bc1dc42718ac258ca129c5c3093e1b4a122c69f005908e6289802c80e301c47fe423585aa0b0c16c833c84630bcc129422b92c22d54143826f1dc50896722846708da390a10ad08120f611a47234027892600b410a8225004e3952112c46708da394a10ac493042a00b2111c00305020a1c6fd4215a17a395c23490b883e307c4001420f846e46f2105c873222901463d580508397000c0e58493005a391413a86fc8407451c235913e8193032400141ffa102451413e910e83f300040cb41e1800607840fc84691ff609d483d41f98836000a0f0ce290005029e120823f0137000c04d8e6f014e11a413e907a834b0efc001413f834a078409f90a083ef271409f90391e3d07c61128cb7197507860d2813f052642ea0e4c23f03e506d623585ee828b051488a41a59dee3cc41448f1a830f0bbc17c83588303143401641638b0e20ac29641618bca0074261415f840634f20a0c42d049e019a088c017295a27a2086cb5d0561042e36c82a881db0f1407640fd8a02173cbc740fb87860e3a076c3c306e103a65088cd71989039e1c5831881c309ac7189501014647242ed88fe81bf0bfc18c407b9eda1e8c0018493005a11b4233807a81a7011422f84490c1250ec45c89db08da2772064ce4504fa25bc89e40a79d1e11a48a0409b88da119c73f827d1c8502162a1824c80fb27f4174407b9c0e0a4c73f4053a4ce0dec1e397270a761e2417c939d02fe495c91c91f10fe64b0caeb924d02461b043df8a1303e25374951875907b60f6455f8a1d1542014c535807b08622544016405380da0f6c1ec8053249a40645508ac524720a5c09181871439014e30a924c80630214018404b8b9a4d5a020c3492185009e85b846b2179000e00182270006009c04d81f280571c9c1134027804e000c01581f3009600de118943b2b5a18442d58b87008207fc17c8318804f000c0158027006e0c7c06982270006009c0f9820100a604343774037800607cc11a8201006e089a025c04b00fa000c012827920de01ac01282790006009c837831f013b1cdc113407d8006012c03e82270e6e3f4203ec02700060c7c27286b3044d012e02986d8805700ac025800300a601f439d82a880fb012c0298003004e259418f4053804e014c001404b804e000c025802b00a71ccc396831e8097000c113802700fa0c7c00187270e760094029804b0302088c886911d1e4e449426483bc80fb000c12081f280a7000c11481f28097012c8838cd1004e000c0f9824100a5012e001804b0d725d54013804b0006014e33a831e8097380c0138003004a39d4025806b063d012e00182911c4e1cdc43b40278006009c01281f30402014c04e804b1c060a447138229047a0324730404b813a014c00181f30402009c025854b045208f406485168097012c029800303e60804113941700f9012e04e8053000607cc100802701d2029c114823d009603260888226814f332c3d1404b9356437c02582270a26037a04ec053000607cc013809d0a96026c13f409d80a6000c0f98201004e0094015941701360aa4459809d052201f407d409d9d7203a4713409b840208a411e8241021a026a03ecf270e6e1cec392810d1e3e3c74236807d005a5dcc064407d81c603a474e4053800607cc1008027004a014c68385fb0c9225348e991df023e14ec2c6807d014e1cec04dc1e121c901f60fb81bf27060db4b5884e52a9a39d40a48faa80a701149d685ab004e22e456080e313b6000c013806b1fa101463d68254804f009c015c2270005009e01380030e6608e2013c003004e1b64399872d1291009e205800308ae114c23b86d90e6252840d240038006039c01583f90a3e102c02286d909e6014401389490e521a74ad58016804f039c013800280a319044a5856708ae280c3b2402f892a00b2015c02b063e000c31b802f0006039c02980511ae635c453c40538006039c64c8c9b14f101460768dad1b5629e2017c0030e5242b488a80ed1ce900ae00180e7004e1b6400140278e5e0ad2001c0e703f2009cadc8002804f039c2d381f88007014c81e8339013a393c02881c9005e039c0fc826b0006009c17b8b870322044c04d802b040212b2015c0e700a6393c028903d005e428401581f904d6000c01382f7066a42940af807d09a6058c07e83072125026e72790a1005610a4852880910161fbc4468161137900be0298e4f03f2082c073802f19b246f419c91df23a62324100819100a2117c24091c1061e083a029c0e703f209ac001802705ee0a140178cd906720384139400383f2009407385570a3e148c6b88ca52446000c1d682d501c20a140168cef2b56091431e819100ee4de48b5843b07ba1a6c04d8140804f085407381f9008606440ca92c10456009c14a90a5202a009416b81f901ce4284a9185a70531009e01282d704564054029903d0226009c0fc820b1452039c4cc82450c7a0cfc0da825f0d7642a4157810a8457009416b81f901ce03842d38338842b039cadc81f983f2) (ReplayFast.packedGroup 6 0x19b45f38279036e094c2e8850b0c2a129c3ac8b890533098c5ea4279810e050c0e185db037617e40c08adb10ce2b720cfc279033e2b9213cc087036e094c8b188cd247a11845c7419f810e049410f8b8e825f01b401641218baa4ed2026d4a302422464a5b82d70099021e13c8087037e094a043c279036609e40978973010d04be04385e5025e2b6a08cc119033d05a640d88a482cf0de4bbc40878366179429a80870622045c29d813307be0e1c8b488cd236a506c1a84087870a06cc2f285350a760f7c036831102d2021c0b341698a0245a446888970aee172c219875908ea19a44cd865d070d059e08b81670366179429a853b05da14041ef916911b2206c0b4826b00da0c440458389053e02cc50a82c10eb219741c3878913360a644bb42eda3a64f2422642c18bca29ac218916911b2206c46792250b9a05a40d9853500da0c4428085cb01160e2414f84af0f910a7e07c93f705be0fb4141c04b055a09a213cc27904a60dd41e2939a84f309e402a837484f30dd437f815114c909b60bc81c2841314ec59e41b5a2d2234c47e857702924d4447790470f8a06d405641a38b2258fa099c59d260104be12983c512e6068c5c240f3878a03cc0d9812f04f24e14129812f04da290a097c2530b06049c1ad8279135a098c5ea8759242d03ce09780f3245a287a079c12f053e094ca2d80f314d904be0978167000504be13c829f064604cc00185dd0b22528c13581192c92348428f817b12b2004c097862f0506022cb17820916862cfc552417b8bba1644a518d2127de3602099c2532ef24a743ac81190b221774191819902e205ec4ac94b7141a04ccb9b80810afe1e5c46688d1236a236c8b7964d15c90a7e29d827984f20d6c14f82c107a23512160c253053e09e41ad81b314ce15dc2e6921b118d0a7e129829f15be068c5c4429f84a615dc1919485267909e61918253058209e414f42c183660b049168a668583094c1ea924a853f103456f4279a90a492a134c2bb04bb0814174425386e240ac4918c0a840f19a4174419f8bba06620a0c3d3024e067a077c20509c101ce05682050059019e03a836501de104405c83c72db9012e025829f00ce01cc0d98269040e186c4ff959903720afc60e83570eb2249c0a081fd14ba286409e825c840f0b040258073036610b4134829f00ce081c4b98bae840f081c52e829f00ce09a4b3688d91036221c4688897119a48f42c180730592257cb3583d92456504c3ea84110eea153c3bf87810dbe1bac1ab8149256a0cfc6068b411842270c4e08c1d04f20424927847104a602e410284e2840f0a7c033820704d10b06025829f06c209a41e28faa809701cc14f8067036610b42c1810504d2047c9fc85eb11a220b4a368a5d0322012c1be834480970a7c033826927f217ac46c888706c20f0416082ed2cd63c9c5dc84af00950d1614f806704d225cc606433f853e019c5c680c318250cf6065907c85db09a4b358bae853f06dc0394269853e09a436c848505d90a7e03981b70a560a7c8f98072867306dc1b0429f94ba0cf429d8073036e019c14f857706710cf603981b70a550ce6bcd833c866f081426e4237839a08da19ac88b000504a62eb81288033074400c43279006440a18ed06100050c1e00084a2809715dc02541f583ea000a12ec78904b906e60e681b885ff117c2cf42fb88be111217bc45f08950bce22f8446805b125c01642e9891e00b2173c49100590b5e220802c8577143c01642b588fa00b2157c69d00590ab634c802c8113022401642a38d1600b214cc47f00590a56349802c850b11ec0164283891200b213ac48d00590206040802c810f021c01642638b1a00b20fdc4570059065e22a802c815b1664016407b84ca1844131801103f608cc00188dd093256b46588197015a5844b0b8d65231e1824004894b00d601ea10dd2bd076900ce019821a817b0f5c8f7809881230f140014073812201cc1ed83c5124646e45d7409180e60544583407380e606fc21682750afa149c2f285db08b60c9c09280bd076201d420c82830b2614f49388a5d0f120dec14288291136053c08287fd11860fecb288453286e1eac343832104a6474c8c0809112aa5872148c37b0522217a05ec283064e09d403985e50a7a1a7c20c81bf085a049414a806d2afe02f214ac69f083206fc21681250afa149c14a876d286e02f61fd84ed017a0cf214ac69f0b2604949518a5d281a4dd441680c1029e0fec0828109286d0a4617d89d6850701cc01681bf04ea10b419384a5083211742be82830a9e496c9918894851749a49c681710b52226c8d1819884eb09d414f80730bca14ec29e4283ac120cf213cc4590d1109d613c827516262ee213ac073037e10b409285e5051614eca7587590506497c41a922504ea597c63c428b80e606fc1ed842d0bb614ec9f294eb2b6e594c1b684310eb202cc48696512cae139464091b318f24c7c24e85d7096509e6587853b00e606fc2168b1706d24e84561407380e608be0a181c280e710b40398067045e0a2c13c8b170f9a20049b4427980ce2cfc3e68a5d04f21972145c42d045e01cc033832705ce1f3493a422f80e614ac0398067045e185458b422f80ce15dc29385d1167e0f6c949933d28161dd452e8c21026a2d9c08b837905f21d6445a8cb506a631e48e9822f0b96))))) (q (q (q (ReplayFast.packedGroup 6 0x181c3b981f3047a0904114823f0c5e14c40cb816d038605bc2b8802a82db13940f9823f036605b42b887750f1a06c41e38175047602441724175a8aa4f3a0b6c1f3048208a4015c02b0ccd056e1a18607048208fca1881510c5e14c40944151848208fc053824c829306540c68191006e07cc0a8823f0452090411e804314fa0cbc9c980b70ede070c04f82ed02920d0c3c393ff0cce157c05681b1014e2114a18414994fa191c187814d13f205220a8c14d0ab23f444dc834304d60e2c42981bc829b074c0e680e68293002c11f83c3000504be0e581e1049904a60cb802c80a31bfc113403781464684a0b8037000209ac2454037abea56c4051822704ce4684a0b95ad00c200dc0f9826b02fe122c0ad87fb00a24ba201bc03703e5048e382873f0095044e2af856f05d10366157824506bd034627e8507080502667e59488810f0abc02540678766002a026c2210dce08aa00ec2ad0095002e00e8253010e019c03a800b009a082406c806906f60344089804b05c2142c04c813d0bc61e2403b804b015a0d8413f87bb036a43d46d082850ae5044e043801d04a6160c026800b01b2019c03a806900ee02b406882ad0d4e236410492a3110e1d6458d88ef05920f640b64099810e00741298583009a019c03b80ad0016036403a806901a22a94092809900960ab46a485d10d4e0cb469f88cf04124a8c0a494388133002c043806700ea2a9400e825301a2458c46691b5013100760438067001601d4068801d009606dc0918aa480cf044c0db800b00ce0344089801d00962a940438123824a087c58d409981322c6a089c25300ce002c06883c5241e2c6a033c06704a606dc06882db010e019c129811300960d9444181231262118455a412380ce094c026853b01a20b6c0438365110e201c0db81230afa4a9c09282c51569048e043888315bd044e00e80d080cf044c46c881b00cd044eb36808680cf021c0688113025e140402681290b0609ac16d836500160364443880708224a9c0a683c70246041403380b3142a2f143c4837b24a104be2c182db06ca458412788d111b20f1c416881b254e109c0918a0082530b6c1b2855f015a141c3cb824f11b20f1c40d83cd2db9044e2f2822f010d03460058389010e01d41c280d104a60d44163829c81b7281c06d8205007600e450a857281a30e1402685db01a24d6c0db804b0622140c3658d4f06a1036e5038205262a023426e85bd12250346043800b071201d40a180d1005206040258a0705be19c406d82eb1cad036e02680db0a7618ea06dc0d1030201341c281130866036a089c08700160e2403a80d10286060450385f71d0503461c2800b07120fb4068823900960b7cb7f40d187da01342ca80d9070e1e2404386af0fb606dc3c98310803716c4b20400b8016013400d80d12d16094c1c283c5241e2e12068c00b070a012c1e286cd0db2009200dc0d9178a002e06c800b070e25cc0a8801d04a5002e026853b00160f7c4b981512d16094a005c04d0a760e043c480b50036474c00580d100961b54113850305b2427477e90bb086602b412282a10f760c5c09495ad022504a604381492ac215ec12940d1809a021c2be968b04a61404adf88cf113a5cd4ae384330549002e2e980870afa02d402686c500161b6200dc5d3010e15f4026853b016a034400d81290d8a1b641fc800b8d365a2c12995bf12d6233c219889d015a09a44b9800a825303440268c0f044e5a2c1298fd10a021cec4ed40d1809a0e040438889181e0afc113807b0d365a2c12a81df04a5006e2a5948903aa1b62006c01b001a07340e880d1016e152a079c205025d036e29d83de81b3021c07980d9036e094c2c1979b06a1036607983110646021ca4280d928c2094a06cc0f301b6013404385db0fb600a40c4838507da030406c40f381b6007407940db81b6012c04382e11f1d036e094804b0622036c0db825281b7021c285916111a220b44678127009a14ec1ef80db24fe05d41c240db810e142c8b088d1105a5dd41c4804d048a02b429d83df0716233c2c18127070a036c0ba814f11de01b43ac91af005d05d644e850b2b8e0506294973481b7013429d83df0bca10c48e980db14b629aa094c04b010e04a412980f30b0631c41a841298096021c0cd8323290a05049c687d9113623e41f681290302081493493750b4616a405c84e1070a1b7c0ba949e8253021c0a0819b06460134a42938d105201e4093850924fe43ec08294e507be49a42d481290709002e1f6800b25cd062611c8188809b021c026819f04a659b446c888721d227d41b492808333177408f8198833f01340cf8139803a012a026c38f009a17940db831101760e12026c38f0ef2021c2c4819f0096094c15885d128261a9c1e388cd119e234446c923d113a489446d881b27021b7c29a8279070e04f409c96dd017201341ef84c119c24c643e4879b02921b14334873f0e7a0afc8bc404d817205e404385dd023e0664059869502f2177408f819901660dbc131804d19f637dc218838523160fb213cc0870b121a9c46888db0ba24ccca5c9229053e0f7a0cfc19f071e1de4043827904a606dc188960906a109e6043838f0b1217448b188cd119e234491e922511b64abc3ac84c10bba051c14c419f833e1bfc1b68278853f1d6414c4279810e56943bc836905c2) (ReplayFast.packedGroup 6 0x142b281790bc6064c07a4009800a04ec68b81d1036e06440578005027604f407f85710ade15942af81b302f2178c0c985c90eb600240888061012a07cc05082a90482083c04c40a18e5a1d9404cc0a1005d025601d808d2d8a08fc1b982a901f60c6a030c227022100260308009000a02bc0c8813b0366025401d808d2e920abc04c8113046e540408f8b268133001409d81b300765d2404682af0aca05e42f181930b921b040e881910ae215bc39787232a0208b40ed82650cce31d204ac061001200140db81910ade157c04a81e30e5e1cd401786812a0102560c88bed120a5404394811f023a0ae4111802680c3002400281790bc606440db813b036613dc28c8bed012a01847048e5480c3064c2b885650abe00ec04680612a022184650835e80c315c42af8243048e1ee41af4009836e0d84002813b036e06442f18193013206cc39887370e76159447f87a300c2289400487bd066a5d240894099862e089c08681f2810b4b3c79740679ee6425c06e8f0a80c7037c0334005adba018c00281652dba018c01d81b3262a0014121805903220262002c00501520212002d6dd00c601640d9803b2e924c5400281b701b102a6b6e806300b206cc01d9315032208b41198098810b5b740318059010a073419e808500c65b7401d81b3262a08fc0c9819102f2178cb68919d03b60ea40ce80f4810b018cb6e803b03664c5412885e30322064c0028059044e1cec90080a905ba4414b684063800a047c0c981912dba178c09480ab0e6e02141838fcb00c60324184815881a71cdc3dc82b0819304a405596dd0322047c00280d3010b1cdc39d920102120c3400591d3049a021418f8399072e089482940abadba04740948005032606440db81790bc61524064811524020ea418983170e5204b406b82b120fa02ac8d4930a825b095ca6d411581920474b6e81150a9237dc0948005032606440db81790bc602a40aa9501061a0c4c18b94cb00164ebc2ab856305621ee439a81c5192a04b47948c9c825b10141cb818b1b21032608e96dd022a15246fb8129000a047c0c881b701920ea4084872f0e52002c0e282b9004e093404284050732062c0f5412986720012084c9e52401040615682bb00e5037e08490d6800b04740c981912dba05e42f1800501be02a4a03815503f21c5a06fc1792dba06440c980df001604a41d940df8bc60e5406f8dc102023394837830d1109037e1ca80df1e5e04b413d9076825b372c2f1810181524eba06fc3950bc604b4054810101be4eba080c0a90bc604046e6830900c6079c9d7412d872e0e6482b8129861a53b2073c1d303a251a40058ce501ce04261cc839720ad039e0e981d128d2002c86b8ce481bf36541cb8dca81a705e470d40c981524682053c24d0143078c10184fd1361026e147802080fb065c151802e805300a402540458bf24ca40dd4037835a002a000c0c9014e01e40c8803703e600040e480390492566418c8cc3044e1cec39293ed1582011403e82f9056206dc0df8161176a0d8c1b4839c80fb064418c82b1036e165c0c389f6808b589497e4001813a032403c8195032200dc06f822703e61cec03e824d008a003405b809f030609341358001047a076c8e980a127fa14c409489fc80fb000c03e804505e618bc06987712bd901f604d807c81bf056c001409d813a01e2064cf5f00f1029e064819100f200dc0a88f5f00d61eac3ac81f3021214ec06f823f0086029c08740df83e614ec1c5814d0f22080415f80e713b6089c37f87250d2e037c0018025007208cc35689a925de4eb456040df8dfe2c844ed815b01be0be40ab89db0caa04bc01c81ed25fa04b40c5893717d1055e28385010cfa239c3b1888d14d623bc01a8627087105460f98191021214ec1c5826b00f206540c6803706420004021806b02a21cc44304151848208fc05380ad235e00b2053c241047e0bdc05340c9819201e2087d1d3049903263ed8226814f054403ec0c903fd01e601580a703e600dc0c8818d032a06dc087807d0db205347e8859507164ffc9b38241061e33344fc80790b2e0c9a03ed6b30b2a053450b81890d365a2c39982ef07164d9c29d876727fe195403e800b060a25642cb9055047e28b413e8002821f029c0f9971b014e07cc53e803702ad029e01581bf036e06540c68191006e05ac053810f02af1b647e8410f8bbe07cc1908fd10492092c56987650e6604ba053d26b0bbe07cc059800102ae062401491d30606029a07ac8530db5029e0f9823f000608f412082bf021e029c5da854d01ea204c45384e70122107a0abc23f047a090400085df03b62184087815701220e920b5c02b036e06340c8803703e605ac000823f047a03ec0ab81bf0bca0244261416b9fa21b6456980fa829300e45a59748805705240c68191006e07cc01585591fa21b644dc873301f60c849ed824907f204ba07dc26b035d00ae1718149032a06340c8803703e6000411f8241047a010c00180b7005603ec187864713f2056e1e1800a81f7076c07d826b014103ee00189fd04be002c3e181a5021e03ea015c043016e027c0f9823f000608f41208149032a06340c880370402181c32583430056043c8e188271f62450c748915302d64562015c1f3047a0d0c56786130c0e0904114877302b600ac29c82631dce1c9c68f402b8c26)) (q (ReplayFast.packedGroup 6 0x5a145bc4081ad2e45a202bc04712e6013a02ac04f006e25cc59f80550a764dd405f8bb0806f00dc02782d512e624dc566403780ae013c08b8135026600dc27880c912160b541df909f046607ca02bc1170176015c69085dd0b225924054813506f2068c08d862f010213c40da40a99566013a02bc0bb078e015c2c0804f27f217ac46788d9244a221c095841306ae0d9c09780c7009e0efc0d282d5022e04d417e80a92c7904be08b804f06421d6492a40a980520c3c8e9959322da02a41aa822d03e643bc555412b81760f1c08b812b026a0de40da816f05fa50ca095c04f156602ea063d0e912e60d7456640bb80ae013cb4d892480af013c4b98b0880ab490c5bf404f8052013c194805509760394976892f242204ac014942d06810156014804f068200a402783290016077c0b6817710f6100a027c04f00ae01540b9834d0b9e1404a05865d03be0cea02ac04f017e015469693750839015602b804f02ce04d405d85dd00aa107c1c1811b018e05f421140bb9a5a1d8cbd0916880af193c02740559a5a013e02a88cf0842571c3ac929d009e12a202ad1670841013e21085010a760c94a1488cf113a5cd44618431086607bc1f34047838600a60df85db008e056c0db85e50052015426140298272176c023815b0bca015c014804f0176031c0b9404f8bb6011c0ad81b70272013c20f4057836e015c09c842080af04e40db85db008e056c195802912ce0bd2014c1b70052015c09c83e680af176c023815b0052015c09c83fe80af04bc01485e50176015c211412f8bb6011c0ad81bf036e00a42f28a27268e2a22023c139008d015eb238ba8808f011c0df81b7005205542108423075611442c393a90b4a15541ab841f0cd204bc42f80570839055602384e5037e176c0db80290bca05541f383f5017601dc09283ff025e05841fe85d30866058c082829105160f920b0c02902aa17940db83e7017614ec1ff4155808e06dc0aa93e926620bd20aac8ab112e011c22881bf036e0554178858700ee4c84a2988150649055645888ad125a06fcb3a8331103620f403b93b903424fdc08280b30395051605c81588223052404840df82223ad206ec1610289002e0c38328801313cc06e8115068652b406f864302aa002c004830f27b6474a0fcc521056204420edc1db181d061e0c3840283df02b4141418781760b92074c22b087a52b411040cf940e02340fd82e88137026c06740319b02187c0748031030e1da417f406786ca01d403340b194520c6c9fd80b11bee45d204cc1ab0009009e12281fb005d002e013800a80ff1bfc03f404b8132012a0f6c6ff1a3d01ee1ca807a8203040402541eb8dfe14620f3d2b5001503a6074800a81db0e54076410b8dfe042a0f0c2590095077e14b800a806300c4005415d82ba012a0e0c1c1009506160c2800a814b029400541db8596012a0eac3950b35074e459804a83a30e542b541cd8c3a012a0e5c987001507163ff800a837b1fcc005417d82fa012a0daccb5001506be54f804a835b0df4005419f872a26920cec6ff16d9066e37f84848333086c0054197ae36012a0c9d221009506367e1800a83132d7402541878602002a0c1d1f3001505fe9c4804a82f758a4025416f96ce002a0b6c395066505ae37f95e682cb543c0254161a94a012a0add35b00950566962800a82af0e548dd415593f2002a0a8c7c100150536130800a825f1f6c025412d8e72012a094c7370095048e399804a82331cc402541158e5e012a086c72500950426391804a81ff1c8402540fb8e3a012a07ac719009503ae34d804a81cf1cb402540df8e52012a06ec17f0015036617c800a81831bfc1b64093872a024a057c3f30015009e0e6830d13f10026001802704de002202dc05b02620232055c6410a3e0fe4055407f81ce035402586f9024602bc15f82eb0b2e05fc13985c90f82036403f8f8d01820af45da94632dfe2af206cc0d522ae3e5436580c1a5b202fc0608ba881af09b40cc40d38dfe0d82064c39506b102c671883a70ea102be89a913b0e0244e2055c51f29062852054c7890561003e2f1800e81430aec0254081839a0204501817b023102160f78e5880cf019c73080851c4a0a340008e00810b019c0508e3d010a028436c8e3c81433984a568e67052656e470040958e76012a042c7311cd1019e18e8e4d00ce398c0758e010b4e31ba004c0090499019e726808500ce08d2042ce4d1cce0a2473040678e5e39a2031cc4f0015011e11c804a801f177c0e14009844a0852002c0050ade00240db80670016028400780471f8658a41b040478326011c0e88005027604f407f85650bc61d6c8d6907c801f011c0c88063001e511c11389e8801f018c050804703a20644004811d001e105474482a880c7028402381d103220024002813b0366018c4bc811d22ea1c9c0074067808e001409d8fcb008e0e54a668395001200142b7856502f2064c02385e323124eba031c03b2e920aec8ba4061841a019c1cb8084808f06dc0c88005023a0024a548cd5039a011c9008360808f0024002813b01ce0644a54907c801300240c88095013202540c881b700c2002400285710ade15942af85e3039a011c058827300160c3403185710abe0c5c18980d280c7018c67240a1834e001204cd20129d90256113806183220024a4483a90c86) (q (ReplayFast.packedGroup 6 0x17441d294c70b021de4905403b800e00a41588055006e012416483d9013a430472e90b501c6226201cc00700aa00a402380390bba035cb248bd527ea02cca5187590c5e00ec01e8049842e294201ec00700aa01ec16483d926d22a44549857b014203ca01dc00700aa17441d583a50a0228149b4858106620af49dd4039808e0044466923d000e015401b803900da00f4010803a807b004446c881b119a48f4003805507560e94198850127024d2c15e82a701ed00ee46c881b110e233491e8a51152248dcb3582c90a02297c0a280f68073011c0068010805b0044466923d00aa00864af861514950046014800719fe50bc02a400d800e233c912809107560f744b683a4800f0154006807d008e281c056801d0a76001c0468039007e00f401d81ef00ae17b4008805905d2008402e878300920dec0168e8b128a01a2024c7bb0ffa04640264021801a01f40238a07003a001c046803f00b2044c00880550a7607bc02b85ed007200ec50a803d015a00dc2f181e5005a01ac84d8021009201c44ec8213043a337a02ec055008e003403e8a07000e023401f81ef00ae14ec036801d00b2044c0314059802201f40068047000e023401c803b142a171c503801d015a00dc2f182b50ae606a40d3805903ca04543dd87b3061601840de40598022015403e800d008e001c046853b140e00fc0f780570bda0074056802d012a1eea008c05500fa00340238007011a14ec503803f03de015c03685710eea018a003c53b001a01f40238a07015a015401b85e3000e004c00a813b00b25b741e3801101424bf406d86df0eea1f5c497926122ce1aa2008c037027601f402c96dd078e14ec023805500ae17b4466923d00221dd43e9401180aa011c02b807d00be00dc09d80070a760034503801d015a178c2b98011019e36ac593844d0eda21ba008c0370276003403e8047140e02b402f85e30ae6015402c853b00ae17b402e801d0f223234041802d002202246c5815f1ba633f469e8de5146e28ec21a8cdc8113045460740118022001c18980b71429020e006807d008e281c056805d003a01543dc87bb0eda02546c0893900d501f601b81b3012201f408083f500f60cc203ec0550756459c467889d0a0214ec1ee84332e6901ee02a85a10dda13a41d5406b872628c42d08a3880af140427a8a88805f0074126402d91b2221c466923d006e06cc1ab837b005a0cc49c5839e805b0afc80f8410804300dc0d98055075629249e7920f119a48f41d583c1246e060c52c400d806e03ac006802d036614ec010802f0499008601680370366015c1c5853b001a0084075805523a6012c12a9417043201ec15487a30306043428084f511ae137c5444057805a0034010805501d614ec0f080e923a6141c126402d8042003402a802d01d21404283808b07560f149078a48805b08fc0259417005a00c60e9820a805b0154280850709ea022c54482051bcd00360108057004e037c006811503c9009e04a81c900d5003602b80270142008401b80df001a06cc00d974900be01640bd400d80ae008401480df022a540411681e909ca0574084800d004e028407580370bc600141e381172e9200b4008813b00be01643ba85732da6199c083819f0061015e01380a1006e06cc29d802f8122015a013c02101d600a40f180ad004e15bc03e802f0a760e2c041407d806e009c006802903c60224098813b027a04dc2b8856f0aca02b4272802101d601540bc85e30a760e2c0c48ca127f21eec3b38095022a04240ae950105ba0c3c11681a906fe199c0cc85411481009e01481e3015a139401080eb006e05e42f181b30a760e2c013806d056a018c3ba85732f221eec3dc85af0b7a285404a83170461009e010853b0716020c01b802903c606cc00680ad09ca03ac100879100fa00bc013856d27261ee404a811502ba28440f0813f03ee07c40ec830f062e358408180b5029a06941a74083a3a6258c04a806b82460aa2031c055006e05e401683c7036202e42f688d9103603dc07882d5016a0eaa016c17500a9008604d80ad01d600dc0d9853b071600b4041803900d61db4af9809f0ade15c409b813d02261eec08a8109012a28a401080a3181e17cc187866700c60f840498bbc813f026c29d806b2be607bc0168039006e06cc0598055006e00a405b834f013e0b54b6e83c7078a349a035c09b005a01b41c5853b006e06cc05680b301d600a402a87b90ada01ac0f782e909ca17b446c8169069d01ae01c853b03220bb2016c38b0a76026c05680eb0152065c3dc856d005a00bc03589628153026c0018101071603ac457853b006e06cc05680b300521db4af9807d049a00bc9c98115012a303c0ec830f016e028c03183bf069d026e01b81b30a76044402bc0550afe141c9fc85e9119e19fc44e83ab07ba15e40a093ca80ab00a40238a8d0742071c526404f840a02b408081ef007e026a023c1b3006f00a4023804f006e015402b81df01522c145688c57246d02a602a805703be013c01484bb05aa0f1495c892317c9015e29d91d9071a045c0278057009e00a45828081879e248a02bc3c11abe0e8c48b943480ab00a402a8c77160a2cfc027405580aa013c014924c80ab248c0274037808e00dc027805512e60f6c59f8547176101560238055006e013c29d80570ec645a4466808103be) (ReplayFast.packedGroup 6 0x4da47e68ce680270084009849b000e160c00685d10bd6233c44e8039003a0d3201cc49b000e160c00685d10bd6233c44e979b003a1072010c0130936001c2c1800d0ba217ac467889d002a008400e841e8043004c0038583001a17442f588cf244a4da41e380211f664cec1a6402181b2063200ec50121650056056801d2545004e00a80a1004200e400685d1005e001c2c1801300860fdc696979b1f660f9c0ac83e480731744050802f015a007427280070b0600342e885eb119a48f402183f71a5a5e6c1f383e51cbe05641c0943f005a0fc2010c0a1007600843ba80a101aa174401c802e807702e400685d1005e001c2c185eb119a48f4009877926961f4401d83f7054e5b3201dc0070b0617442f5803b005d0086056801d0f72007405680a10172174401784e50042028406a8039800e160c2f588cf113a233491e88c3000e160c00683f72f3650fc0c183e48043001c2c1800d0ba217ac46688a70a9e1e0c016843707ca0e041f84015800e160c00685d10bd6233491e801508020d340179685066e063c21080cb019a1b7c4fd87d1083e1dd40274015802a001c0a180290a02070c0078021066e05940c780cb013203740dc820502fe0334065817900520ac407a8101009e07bc2c781e50f52474c05840218a02001c2c1800d0ba217ac46c881b119a48f4014804307ee5e6c1f28021056202b400e8e5f07020fc403a82c7005a00e407b82bd0fa1008600680070b065e6c1f285d10bd6233491e90c11f9a0b1c1ff819307e100562e8802101f6048c0c7802f0232048c07d800d0052062c8a780070286070c07385d10b0600f41fb979b002a0f940578159225e54541599084807b001c2c1803c804300842e880a1005e0284096809509ca0afc0038583001a010c1fb8d2d2f360f9c1f2801502b202e4b664015800e160c00685d10bd6233491e943f09de1dd400a83fe8087001c2c185d1007b17ac01dd2d3119d00be006842309d60d32010c0070b0600342e885eb119a48f4010802f031e1b7c07f82d30a0227ec3e8841f0eea0052017c00d0052062c1694021800e00340a18029056204340c7818b038600841e3800527d607cc094800103a608fc0874021800e0034014818b056202b409485830ba217ac466923d000200e401081d3047e23dc0174039801a00a40c580070b061744a37802d8ba2001c3ba85530f720d5c6ad4021801a025c3ea4019801a00a41a084031a8e0f8a009c00d000e05cc06183fe802300340038029089e0dac172400d8026001c0a1802905aa070c0bc853b01ae0ac4135800d0021005605687b28027004c12d80068027004c8ec809100da0f14014801517ca491c491401585aa001c2c1829d243e32a2009c3c50026001c00a8019005a59b446c8887004248bc594402d800e00a45b78bbf07b23e2200cc015002600a400c8c77007200b401482b1215900e6014927680330b548ec80070052050c00a8cff118e070c1e38377002a04f400282fd2c7a0f3c06c4015a3b2001c014878906f600542be80191952014c1e781e680430b3c003401986f61e248ec8007028600a400c802106ca0b6c03390e52132281c0e18129015a079c3dc81d5247d00868ec801900522d7c16a81f3018a02d485680651de50066048801904660084016c0c5016a046403c8f2680430dec3c4800700522eb405e922f07b22c1443f813d03ce21d44bd835280330b54075837b0f12001c0a180290386079c0ea8923106e427c5d687590356023c96492a302ae2d6c4318c68802b00a400a8019161a46e45db401992e61d8a00ac37b0f12079c04087628027024400a806d000e0da400988df25621d8a00ac00706d2084400380290f2207744da4013802a24449308907247a001c014966d2696491c0c28013004100563c880290562005400383690f2200a406f802d03e619a401c8c6701f6048c01d8d690096092410c8019014d00ee06f81f3047a52b40a540398052037c0f98569047a0aaa016c0070ef21e82010c0d902b202bc04c81c4802b1e440bc826b00520b5400a82b10023065403c80111b16214c243401580520ac4006c0a3001a02da009c79100520544158800d016e028c008c079002e545c243400d808601e400b4007808e001c3bc800d0aea157c02a803702f200441d58501297e4ecc46683c7247a00140d880b9066207447e6979b01fa0e7c05985c70309004602a85d1000e00342ae8037298e4a449b488cd247a07f43ac83c7000a407c01080d904ee079a003c00d0aea15740038055006e0e9454885d10a0252fc69988d914be221c00883c103ce29441ab907e8023001c02a83a5241e2942006c037007200ec023800d020a001400888d111b6233491e8029000e33fc3348055005a577454c8a912796021c00a400d8076011c0088013001900b61ee83a50ebe509a00ac01111b2221c466923d0052001c67f8055006e00b451f8a51241e0f04bcd83d9058a1f4c52f83570eea079a009c03b0072070401c803d008e4c545b28037007a016cb6e83c7008e023400a801300760044466923d0052001c67f805527f2178c15887d50dbe4bf402b8ddd12261dd4a37403d806e06cc01d80390022047401e81c1001900f6003802903e607e402181da807700e4334800700aa00dc01485dd0366035c5ea93f529461d64a7e93350076)))) (q (q (ReplayFast.packedGroup 6 0x22402f802900a2431a00fc01101ca0d04006938b004e010a00dc0110026025c02e8037229d005e04a8010800f001c00680bf07de318a008c0050022005c0db8420802f00440df83ab024a0d34a16917b0071004620180110ba200bc29d87632852233c91280170eb2007c3e4401780360024212802d08060044017853b0ec650a4468882d0ba200f401083ab002e5dd4362841d00e20dec3c480308037100c017838b0012006c3da403580121ed200dc53b0ec60044a1488d311fa006a017c4030ba2004420f8dd911a2236c4679225119a48f42c0802f075600d43b1875f008100d646d841f0bba01a41318bd50eb20102017c4030366135a010c403002250a446988fd11a2225c46d88cf0cfe15dc2e8840f084a00b401d83ab007a107c649875f005e013c0eb928700f21e6c356803500424f9a01ec011285223348da85770366108401e841d011e0d3201ec1b30842077ca08834c80771094201801106ae17440a1808100ea133c20f87890062281c04c8e8c80630044a1488d311fa02b43dd801b8cd2015a00bc4030022005c20f853b0ec650a4468882d01360e341bd838b07561074bba8424802f100c00885d11bb2234400d87630bba047c01e826317aa005c04d401b8ba2376446888db119e19fc2c0840f19261d7c98c803b03ae1e7403e877d0eee1dec01a8031084a10744628377003643da04dc089003e43da04ac2b1000300740448029265a0004865407f81aa12dc02e80371f15014e1ee8325068e01dc029402b9da6033c0558dd6802f005c005802b062a0252015c01700fe0ac418a80890056303a03fc315011200040704017862a0e2c3d681f3002d010e96a8042808f19040238409031d000e03f8002813307b4001409783d6000a022c045000501460288002812b042c00140938956000a048c9010005023e6388002811b17bc0014089abd6000a043c2b700050216648800281074f1c00140819756000a03ed5fb000501ee47a800280f3356400140718bce000a035c4b5000501a60a3800280cf47fc0014065a5f6000a031c4b9000501860ce800280bf066c001405d898e000a02dcd4f00050166388800280af587c00140558fb2000a029d4230005013e38a8002809b5cbc001404badfe000a024d6cf0005011e0b58002808733240014041a55e000a01ec505000500ee997800280734a340014037aa3a000a018c66b000500be3378002805b0b7c001402985b2000a013c6e50005008e371800280431b24001401f8d9a000a00ec6cb0005006e3638002803313ec001401589fe000a009c503000500462858002801f1c3c001400d859a000a005c0c1000500260698002800f001400185030a16100c0df83ab036e108409289eb0699001600195eb039d000e00381430052070c0068005000e160c00180090039000e00380050b06000c3ac801f035900260029167119e57840014005801a00a420186d10bae000c3ac87c9005200341a082c3000a002c17284030da202d40018759000e247448f88db10b645c407281ad01da57da002c00d005214ec1e4800d0052100c36880030eb202d469d80070afa175c3e48121124210c445181ef11860f8a001c009006e04f40bc800f001a00a4001844f00260f24201800702860014503801505ca0044158875f105e1de48b28969078e12bc0d883cb1e850016003800f001a00a4001844f00ea004c1e4800505ca0ac44a340058012001400a40098052003c00680e50006113c003886b06810016007800d0052000c22782d103e6001c03a814301a2281c72a8085022a3972001c007005208bc0068029001e004c1e4800305ca1d7c00281ad01da0ac48934005801a00a4007840300260f243af800701ca45c4ae5890880070034014800f080602d4368801307920e2c0cb8003039a06bc0868341004a03b40d680e507d64e2c00c8929113a19fc000919f1e5606ac0774003801a00a400780eb032e100c36880130036474c01080e5000a000c0768009005200341a083eb0586006402081ee80430034014800f080606b4150834103aa03441f4400580da0034014800f080602d400983c9000e050c002834107d60b0c00c846f029207ba002c007024e0034014800f00260f242be8105000a053c1e38b50803703ac1c58c0f03c20c841288343000a008cae44013800e006c00980770531006e2ee83572c15004e08f85dd001a00a40078403000e14fc8e0843104c60344692889f2e69003e009801b0052003406880070286003c50381490042037c07481c3022a078c0f283a92e92033402f941702f5008611f80270061003e00380770b06003400782bf053a00761a6979b0839003e00380770052003406885830ba217ac46c881b003a530c72e8e550172003c0f1401d80520034068800700ee000c144828104de0a1c71580f103c602e400780171d2252b4725400f800e050c0078109022a09c40f88b0303e9006e00381430052070c009801b000e01dc014800d01a2160c2e885eb11b2206c05a80f1017213e40ac401b801a105c2078007002601dc01480d10b0617442f588d9103623444168897119a48f41a6802f2d0a10840bc813d003a107c01094c301f202e405981b102b20f1ca1f87d50aa6153c3bf87810dbe1bac93f847308e20414334802d0036218a010c00d05860d3200ec0072702) (q (ReplayFast.packedGroup 4 0x165400580130bbe050c00e8dd7000e09143d787a70f564f4476940078022004c00185f7036e01fc0088007024a004c00185f700521654005806d036e081412e843100461b7c01580110bae0074258800f113e22843e8882d123e1dd42a2815324121f22011c20509b6283c0774007836e001c01382f4800f004400580290b2a000c2fb800704ba00fc2188205002600746eb8dd5004a4524011802b8936137405c806a804700440db842b0bae007401485950016004c2ed85df028612c4007889b11421f443ea88c1123e1dd41cd81710f9215cc01586bd0eb20292003c011036e175c04883e68007004401485950016004c2ed81b70bbe5acc0c082750006018c1f385d71bde37c48a9849d0046012c2628049005a05c4bc0865f075d000e008800b00da001c01496b304ea06042ca85db036e177c00e8df100060fdc1e38054805300a4008400b805e01dc019800b006100ce008802f00ee004c0db8143006617dc00e853b1d0e014c2198e7d0c820bea019c02f00ee00c6044805f1d2100be008802f0022176c022800b002606dc00e807f002206ec009820505360b9c12287af052a1eac02391bd1d0e452c7ff90f300de18cc0198fad0a76520a017c5f7000100a60058000801f0044494892d113a23f4258800f0862081a010c05d006e) (ReplayFast.packedGroup 3 0xbc2003c011048a19a40048007002a003e0f984bf2181001e008800307420d04030802700b223e491e803903660ca2001c0110006004c003800b8132022402f80092299001e008800703e612fc00181430386004c004801b2182002c1a0801f010a019c26a8158801700440018017001212fc00985cf0b0652fc46788d3244a23f400e807b0f9202341a587590cd2246c5e0833a800f00440018013003a175c04a838b001202b412280350f761d643ba87c9122e248491e926101064f3c1a040038016050c00180070bee0044044805f016a05247a040078022000c00581430112052403240038112004400185f70052))) (q (ReplayFast.packedGroup 2 0x3c0ef800f003e00442e7801d001a0cec0098929125e489493087c928521d6494e8346802748cc0d982f4801b0034008400f8022000c19883a1001b009c006807b010e40d447c40078022005c0048205015a000c003807305d2011c009914d001e022c04940178022000c0df83310126004c00ac1b700b6) (q (ReplayFast.packedGroup 1 0xc00781b705e205dc0268330800f004400380190006002c0df833101260052005c011000e006400540078022001c00b8094800f008400b800709ca) (ReplayFast.packedGroup 0 0x140088003037e00240004003800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35665 : (runProg 6 (evenMask 217) (s35665,get4 s35665 0) p35665).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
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
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4603 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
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
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 53] [40] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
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
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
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
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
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
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h62 h63 h64 h78 h80 h87 h90 h94 h102 h126 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u86 := (R u22 Z1095 22)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u62 (R u45 Z3108 45) 62) 63)
  have good : Claims4 f s35665 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3327,(R Z7478 u64 64),(R u1 Z3 1)⟩,⟨Z989,(R Z4636 u102 102),Z989,Z989⟩,⟨Z1625,Z5714,Z1625,Z1625⟩,⟨(R u49 Z2499 49),Z6721,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z176,Z3615,Z7618,Z176⟩,⟨(R u22 Z1106 22),Z5023,(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z1874,Z5847,Z1874,Z1874⟩,⟨Z2659,Z6866,Z2659,Z2659⟩⟩,⟨⟨(R u65 Z440 65),Z3831,(R Z7774 u94 94),(R u65 Z440 65)⟩,⟨(R u90 Z1287 90),(R Z5285 u102 102),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u8 Z2064 8),Z6182,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2841,Z6980,Z2841,Z2841⟩⟩,⟨⟨(R u109 Z657 109),(R Z4379 u87 87),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1448,(R Z5532 u87 87),Z1448,Z1448⟩,⟨(R u43 Z2248 43),Z6476,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u63 (R u43 Z3016 43) 63),(R Z7143 u94 94),(R u63 (R u43 Z3016 43) 63),(R u63 (R u43 Z3016 43) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3417,(R Z7531 u94 94),(R u65 Z34 65)⟩,⟨Z1006,Z4927,Z1006,Z1006⟩,⟨(R u80 Z1670 80),Z5747,(R u80 Z1670 80),(R u80 Z1670 80)⟩,⟨Z2522,Z6780,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z225 65),Z3675,(R Z7653 u94 94),(R u65 Z225 65)⟩,⟨Z1154,(R Z5194 u87 87),Z1154,Z1154⟩,⟨(R u109 Z1931 109),Z6008,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2676,Z6897,Z2676,Z2676⟩⟩,⟨⟨(R u90 Z505 90),Z3878,(R Z7792 u94 94),(R u90 Z505 90)⟩,⟨(R (R u90 Z1359 90) u94 94),(R Z5333 u87 87),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6332,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2873,(R Z7005 u94 94),Z2873,Z2873⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z4480,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R Z1488 u61 61),(R Z5552 u87 87),(R Z1488 u61 61),(R Z1488 u61 61)⟩,⟨(R u45 Z2299 45),(R Z6566 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3077 u64 64),(R Z7229 u94 94),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3489,Z7571,(R u65 Z66 65)⟩,⟨Z1028,(R Z4967 u87 87),Z1028,Z1028⟩,⟨Z1772,Z5774,Z1772,Z1772⟩,⟨(R u113 Z2554 113),Z6810,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u8 Z309 8),Z3722,(R Z7677 u64 64),(R u8 Z309 8)⟩,⟨(R u22 Z1203 22),(R Z5230 u87 87),(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨Z2008,Z6062,Z2008,Z2008⟩,⟨(R u113 Z2725 113),Z6942,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z559,Z4080,Z7823,Z559⟩,⟨Z1393,Z5369,Z1393,Z1393⟩,⟨(R u43 Z2210 43),Z6402,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2889,(R Z7033 u64 64),Z2889,Z2889⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z4537,(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨(R u62 Z1523 62),(R Z5581 u87 87),(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u109 Z2324 109),(R (R Z6598 u64 64) u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 Z3151 109),Z7413,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3555,(R Z7597 u94 94),(R u65 Z125 65)⟩,⟨Z1088,Z5002,Z1088,Z1088⟩,⟨Z1840,Z5804,Z1840,Z1840⟩,⟨(R u113 Z2614 113),(R Z6839 u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u8 Z359 8),Z3773,(R Z7736 u94 94),(R u8 Z359 8)⟩,⟨(R u8 Z1221 8),Z5263,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2047,Z6112,Z2047,Z2047⟩,⟨(R u63 Z2789 63),Z6964,(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨(R u80 Z603 80),Z4220,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1422,(R Z5393 u102 102),Z1422,Z1422⟩,⟨(R u107 Z2232 107),Z6438,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u62 Z2963 62),Z7105,(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z941,Z4576,Z941,Z941⟩,⟨(R u63 Z1585 63),Z5677,(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6676,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3310,(R Z7444 u94 94),Z3310,Z3310⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3351,(R Z7485 u64 64),(R u65 Z20 65)⟩,⟨Z993,Z4660,Z993,Z993⟩,⟨Z1636,Z5722,Z1636,Z1636⟩,⟨(R u113 Z2507 113),Z6725,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z183,Z3620,(R Z7626 u64 64),Z183⟩,⟨(R u22 Z1110 22),(R Z5029 u102 102),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨Z1879,Z5863,Z1879,Z1879⟩,⟨Z2663,Z6871,Z2663,Z2663⟩⟩,⟨⟨Z474,Z3859,(R Z7778 u94 94),Z474⟩,⟨(R u90 Z1336 90),(R Z5289 u102 102),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u8 Z2068 8),Z6210,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2847,Z6988,Z2847,Z2847⟩⟩,⟨⟨(R u109 Z664 109),(R Z4385 u87 87),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u90 Z1453 90),(R Z5536 u87 87),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u43 Z2252 43),Z6486,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u107 Z3035 107),(R Z7157 u64 64),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3432,(R Z7535 u94 94),(R u1 Z38 1)⟩,⟨Z1016,Z4931,Z1016,Z1016⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5756,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2526 49),Z6786,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3682,(R Z7657 u94 94),(R u65 Z232 65)⟩,⟨Z1158,Z5199,Z1158,Z1158⟩,⟨Z1955,(R Z6028 u64 64),Z1955,Z1955⟩,⟨Z2680,Z6905,Z2680,Z2680⟩⟩,⟨⟨(R u43 Z525 43),Z3882,Z7797,(R u43 Z525 43)⟩,⟨Z1365,(R Z5337 u87 87),Z1365,Z1365⟩,⟨Z2175,(R Z6346 u64 64),Z2175,Z2175⟩,⟨Z2877,Z7010,Z2877,Z2877⟩⟩,⟨⟨(R u80 Z756 80),Z4495,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1505,(R (R Z5559 u87 87) u102 102),Z1505,Z1505⟩,⟨(R u45 Z2310 45),(R Z6574 u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3085,(R Z7261 u94 94),Z3085,Z3085⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3498,Z7575,(R u65 Z70 65)⟩,⟨Z1032,(R (R Z4971 u87 87) u102 102),Z1032,Z1032⟩,⟨(R Z1780 u102 102),Z5780,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2558 113),Z6814,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z326,Z3737,Z7683,Z326⟩,⟨(R u8 Z1209 8),Z5248,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R Z2020 u47 47),Z6072,(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨(R u62 Z2745 62),Z6946,(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨Z579,Z4096,Z7837,Z579⟩,⟨Z1403,Z5375,Z1403,Z1403⟩,⟨(R u43 Z2216 43),Z6412,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u49 Z2902 49),(R Z7044 u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4554,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1573,Z5658,Z1573,Z1573⟩,⟨(R u109 Z2328 109),Z6620,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),Z7417,(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3575,(R Z7601 u94 94),(R u65 Z130 65)⟩,⟨(R Z1093 u86 86),Z5007,(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1850,(R Z5818 u102 102),Z1850,Z1850⟩,⟨Z2628,(R Z6847 u64 64),Z2628,Z2628⟩⟩,⟨⟨(R u8 Z366 8),Z3795,(R Z7747 u64 64),(R u8 Z366 8)⟩,⟨(R (R (R Z1251 u72 72) u86 86) u87 87),(R Z5269 u102 102),(R (R (R Z1251 u72 72) u86 86) u87 87),(R (R (R Z1251 u72 72) u86 86) u87 87)⟩,⟨Z2051,Z6122,Z2051,Z2051⟩,⟨(R u63 Z2801 63),Z6968,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R u80 Z609 80),Z4236,(R u80 Z609 80),(R u80 Z609 80)⟩,⟨Z1432,Z5404,Z1432,Z1432⟩,⟨(R u107 Z2236 107),(R Z6448 u64 64),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u90 Z2982 90),Z7112,(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨Z959,Z4595,Z959,Z959⟩,⟨Z1589,Z5688,Z1589,Z1589⟩,⟨(R (R Z2457 u16 16) u47 47),Z6690,(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨(R (R Z3314 u126 126) u127 127),(R Z7453 u94 94),(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3388,(R Z7500 u64 64),(R u65 Z24 65)⟩,⟨Z997,Z4684,Z997,Z997⟩,⟨(R (R Z1650 u16 16) u64 64),Z5733,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2511 113),Z6736,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3639,(R Z7632 u64 64),(R Z190 u72 72)⟩,⟨(R u22 Z1114 22),(R Z5033 u102 102),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1885,Z5978,Z1885,Z1885⟩,⟨Z2667,(R Z6880 u64 64),Z2667,Z2667⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3863,(R Z7783 u94 94),(R (R Z485 u14 14) u26 26)⟩,⟨(R u90 Z1343 90),Z5300,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2083,Z6300,Z2083,Z2083⟩,⟨(R Z2862 u64 64),Z6994,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R Z4400 u87 87),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨Z1459,(R Z5542 u87 87),Z1459,Z1459⟩,⟨(R u107 Z2272 107),Z6510,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3052,(R Z7169 u64 64),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3439,Z7552,(R u1 Z42 1)⟩,⟨Z1020,(R Z4938 u87 87),Z1020,Z1020⟩,⟨Z1731,(R Z5762 u102 102),Z1731,Z1731⟩,⟨(R u49 Z2530 49),Z6794,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z244,Z3688,Z7663,Z244⟩,⟨Z1162,Z5205,Z1162,Z1162⟩,⟨Z1964,Z6044,Z1964,Z1964⟩,⟨(R u49 Z2694 49),Z6932,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u107 Z545 107),Z3886,Z7808,(R u107 Z545 107)⟩,⟨Z1383,Z5357,Z1383,Z1383⟩,⟨Z2195,Z6356,Z2195,Z2195⟩,⟨Z2881,Z7018,Z2881,Z2881⟩⟩,⟨⟨Z776,Z4504,Z776,Z776⟩,⟨Z1510,(R (R Z5563 u87 87) u102 102),Z1510,Z1510⟩,⟨(R u109 Z2315 109),(R Z6584 u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3097,(R Z7289 u64 64),Z3097,Z3097⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3506,Z7580,(R u1 Z89 1)⟩,⟨Z1037,(R Z4976 u87 87),Z1037,Z1037⟩,⟨(R u43 Z1789 43),(R Z5791 u102 102),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2579 49),Z6821,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z348 u72 72),Z3760,(R Z7701 u94 94),(R Z348 u72 72)⟩,⟨(R u22 (R u8 Z1213 8) 22),Z5253,(R u22 (R u8 Z1213 8) 22),(R u22 (R u8 Z1213 8) 22)⟩,⟨Z2026,Z6084,Z2026,Z2026⟩,⟨(R u62 (R u22 Z2754 22) 62),Z6955,(R u62 (R u22 Z2754 22) 62),(R u62 (R u22 Z2754 22) 62)⟩⟩,⟨⟨(R Z588 u16 16),Z4112,(R Z7842 u64 64),(R Z588 u16 16)⟩,⟨Z1409,Z5379,Z1409,Z1409⟩,⟨(R u43 Z2223 43),Z6420,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u113 Z2928 113),(R Z7086 u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4558 u102 102),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1577,Z5665,Z1577,Z1577⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6638,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R Z7422 u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u8 Z147 8),Z3585,Z7605,(R u8 Z147 8)⟩,⟨(R u22 Z1098 22),(R Z5013 u102 102),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z1859,(R Z5824 u102 102),Z1859,Z1859⟩,⟨Z2647,(R Z6852 u94 94),Z2647,Z2647⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z3818,Z7754,(R (R u8 Z375 8) u16 16)⟩,⟨(R Z1275 u26 26),Z5273,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u8 Z2056 8),(R Z6136 u94 94),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2816,Z6972,Z2816,Z2816⟩⟩,⟨⟨Z618,Z4277,Z618,Z618⟩,⟨(R Z1437 u26 26),Z5412,(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u107 Z2240 107),(R Z6458 u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u90 Z2992 90),(R Z7117 u64 64),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨Z971,Z4600,Z971,Z971⟩,⟨Z1599,Z5698,Z1599,Z1599⟩,⟨(R u80 Z2477 80),(R Z6698 u64 64),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3318,(R Z7458 u94 94),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3397,Z7507,(R u65 Z28 65)⟩,⟨Z1002,Z4710,Z1002,Z1002⟩,⟨(R u80 Z1659 80),Z5739,(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u113 Z2516 113),Z6743,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z194,Z3656,(R Z7643 u94 94),Z194⟩,⟨Z1149,Z5044,Z1149,Z1149⟩,⟨Z1889,(R Z5994 u94 94),Z1889,Z1889⟩,⟨Z2671,Z6888,Z2671,Z2671⟩⟩,⟨⟨(R u78 Z498 78),Z3874,(R Z7788 u94 94),(R u78 Z498 78)⟩,⟨(R (R u90 Z1354 90) u94 94),(R Z5328 u87 87),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R (R Z2099 u72 72) u102 102),(R Z6314 u94 94),(R (R Z2099 u72 72) u102 102),(R (R Z2099 u72 72) u102 102)⟩,⟨Z2868,(R Z7001 u94 94),Z2868,Z2868⟩⟩,⟨⟨(R (R u78 Z722 78) u94 94),Z4472,(R (R u78 Z722 78) u94 94),(R (R u78 Z722 78) u94 94)⟩,⟨Z1468,(R Z5546 u87 87),Z1468,Z1468⟩,⟨(R u107 Z2276 107),(R Z6536 u94 94),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3072,(R Z7218 u94 94),Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3464,Z7567,(R u65 Z62 65)⟩,⟨Z1024,Z4945,Z1024,Z1024⟩,⟨Z1754,Z5768,Z1754,Z1754⟩,⟨(R u113 Z2550 113),Z6801,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z300,Z3712,Z7668,Z300⟩,⟨Z1166,(R Z5226 u87 87),Z1166,Z1166⟩,⟨Z1968,Z6052,Z1968,Z1968⟩,⟨(R u113 Z2714 113),(R Z6937 u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u107 Z554 107),Z4056,(R Z7814 u64 64),(R u107 Z554 107)⟩,⟨Z1389,Z5363,Z1389,Z1389⟩,⟨Z2203,Z6386,Z2203,Z2203⟩,⟨Z2885,(R Z7026 u64 64),Z2885,Z2885⟩⟩,⟨⟨(R u80 Z809 80),(R Z4524 u102 102),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R Z1516 u94 94),(R Z5573 u87 87),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2320 109),(R Z6590 u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3102,Z7404,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3528,(R Z7588 u94 94),(R u65 Z115 65)⟩,⟨Z1041,(R Z4994 u102 102),Z1041,Z1041⟩,⟨(R u107 Z1827 107),Z5797,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2603 113),Z6825,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z352 u87 87),Z3764,(R Z7729 u64 64),(R Z352 u87 87)⟩,⟨(R u22 (R u8 Z1217 8) 22),Z5259,(R u22 (R u8 Z1217 8) 22),(R u22 (R u8 Z1217 8) 22)⟩,⟨Z2038,Z6094,Z2038,Z2038⟩,⟨(R (R (R Z2784 u86 86) u102 102) u126 126),Z6960,(R (R (R Z2784 u86 86) u102 102) u126 126),(R (R (R Z2784 u86 86) u102 102) u126 126)⟩⟩,⟨⟨(R u80 Z596 80),Z4208,(R Z7851 u64 64),(R u80 Z596 80)⟩,⟨Z1418,Z5385,Z1418,Z1418⟩,⟨(R u107 Z2227 107),Z6430,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2946,Z7099,Z2946,Z2946⟩⟩,⟨⟨(R u90 Z923 90),Z4568,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨(R u63 Z1581 63),(R Z5672 u102 102),(R u63 Z1581 63),(R u63 Z1581 63)⟩,⟨(R u109 Z2356 109),Z6660,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u63 (R (R Z3237 u47 47) u61 61) 63),Z7429,(R u63 (R (R Z3237 u47 47) u61 61) 63),(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3595,Z7612,(R u8 Z160 8)⟩,⟨(R u22 Z1102 22),Z5017,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1867,(R Z5832 u102 102),Z1867,Z1867⟩,⟨Z2651,Z6857,Z2651,Z2651⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z3826,(R Z7768 u64 64),(R (R u8 Z379 8) u16 16)⟩,⟨(R u90 Z1281 90),Z5279,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2060,Z6156,Z2060,Z2060⟩,⟨(R (R Z2837 u87 87) u127 127),Z6976,(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4293,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u90 Z1442 90),(R (R Z5524 u87 87) u102 102),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u43 Z2244 43),Z6466,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u63 (R u43 Z3005 43) 63),(R Z7139 u94 94),(R u63 (R u43 Z3005 43) 63),(R u63 (R u43 Z3005 43) 63)⟩⟩,⟨⟨(R Z984 u87 87),Z4612,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R Z1621 u127 127),Z5710,(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨Z2482,Z6713,Z2482,Z2482⟩,⟨Z3323,Z7468,Z3323,Z3323⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3328,Z7479,(R u1 Z9 1)⟩,⟨Z990,(R Z4640 u102 102),Z990,Z990⟩,⟨Z1626,Z5718,Z1626,Z1626⟩,⟨(R u49 Z2502 49),(R Z6722 u94 94),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z177,Z3616,Z7619,Z177⟩,⟨(R u22 Z1107 22),Z5024,(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z1875,Z5853,Z1875,Z1875⟩,⟨Z2660,(R Z6868 u64 64),Z2660,Z2660⟩⟩,⟨⟨Z455,Z3842,(R (R Z7775 u64 64) u94 94),Z455⟩,⟨Z1293,(R Z5286 u102 102),Z1293,Z1293⟩,⟨(R u8 Z2065 8),Z6186,(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2843,(R Z6981 u64 64),Z2843,Z2843⟩⟩,⟨⟨(R u109 Z659 109),(R Z4380 u87 87),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1449,(R Z5533 u87 87),Z1449,Z1449⟩,⟨(R u43 Z2249 43),Z6478,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u63 (R u43 Z3018 43) 63),(R (R Z7144 u64 64) u94 94),(R u63 (R u43 Z3018 43) 63),(R u63 (R u43 Z3018 43) 63)⟩⟩⟩,⟨⟨⟨Z35,Z3418,(R Z7532 u94 94),Z35⟩,⟨Z1007,Z4928,Z1007,Z1007⟩,⟨(R u80 Z1671 80),(R Z5753 u102 102),(R u80 Z1671 80),(R u80 Z1671 80)⟩,⟨(R u49 Z2523 49),Z6781,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3677,(R Z7654 u94 94),(R u65 Z226 65)⟩,⟨Z1155,Z5196,Z1155,Z1155⟩,⟨(R Z1939 u102 102),Z6012,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2677,Z6898,Z2677,Z2677⟩⟩,⟨⟨Z512,Z3879,(R (R Z7793 u64 64) u94 94),Z512⟩,⟨Z1360,(R Z5334 u87 87),Z1360,Z1360⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6334,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2874,(R Z7006 u94 94),Z2874,Z2874⟩⟩,⟨⟨(R (R Z749 u16 16) u47 47),(R Z4484 u102 102),(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨(R Z1489 u61 61),(R Z5554 u87 87),(R Z1489 u61 61),(R Z1489 u61 61)⟩,⟨(R u45 Z2301 45),(R Z6568 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3078 u64 64),Z7234,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3493,Z7572,(R u65 Z67 65)⟩,⟨Z1029,(R Z4968 u87 87),Z1029,Z1029⟩,⟨Z1773,Z5775,Z1773,Z1773⟩,⟨(R u113 Z2555 113),Z6811,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u8 Z310 8),Z3724,Z7678,(R u8 Z310 8)⟩,⟨(R u22 (R u8 Z1204 8) 22),(R Z5231 u87 87),(R u22 (R u8 Z1204 8) 22),(R u22 (R u8 Z1204 8) 22)⟩,⟨Z2015,Z6064,Z2015,Z2015⟩,⟨(R u113 Z2726 113),Z6943,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z565,Z4084,(R Z7829 u64 64),Z565⟩,⟨Z1394,Z5370,Z1394,Z1394⟩,⟨(R u43 Z2212 43),Z6404,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2890,(R Z7036 u64 64),Z2890,Z2890⟩⟩,⟨⟨(R u80 (R Z828 u72 72) 80),Z4539,(R u80 (R Z828 u72 72) 80),(R u80 (R Z828 u72 72) 80)⟩,⟨(R u62 (R u22 Z1528 22) 62),Z5653,(R u62 (R u22 Z1528 22) 62),(R u62 (R u22 Z1528 22) 62)⟩,⟨(R u109 Z2325 109),(R (R Z6600 u64 64) u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3153 u126 126) u127 127),(R Z7414 u94 94),(R (R Z3153 u126 126) u127 127),(R (R Z3153 u126 126) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3559,(R Z7598 u94 94),(R u65 Z126 65)⟩,⟨(R (R Z1089 u86 86) u87 87),Z5003,(R (R Z1089 u86 86) u87 87),(R (R Z1089 u86 86) u87 87)⟩,⟨Z1843,Z5807,Z1843,Z1843⟩,⟨(R u113 Z2616 113),Z6842,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u8 Z360 8),Z3774,(R Z7737 u94 94),(R u8 Z360 8)⟩,⟨Z1245,Z5264,Z1245,Z1245⟩,⟨Z2048,Z6116,Z2048,Z2048⟩,⟨(R u63 Z2795 63),Z6965,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R u80 Z604 80),(R Z4224 u102 102),(R u80 Z604 80),(R u80 Z604 80)⟩,⟨Z1423,(R Z5394 u102 102),Z1423,Z1423⟩,⟨(R u107 Z2233 107),Z6440,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z2970 u26 26),(R Z7109 u94 94),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨Z954,Z4580,Z954,Z954⟩,⟨Z1586,(R Z5681 u102 102),Z1586,Z1586⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6682,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R (R Z3311 u126 126) u127 127),Z7448,(R (R Z3311 u126 126) u127 127),(R (R Z3311 u126 126) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3352,(R Z7488 u64 64),(R u65 Z21 65)⟩,⟨Z994,Z4664,Z994,Z994⟩,⟨(R Z1647 u64 64),(R Z5727 u102 102),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u113 Z2508 113),Z6727,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z187,Z3632,Z7627,Z187⟩,⟨(R u22 Z1111 22),(R Z5030 u102 102),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z1881,Z5956,Z1881,Z1881⟩,⟨Z2664,Z6872,Z2664,Z2664⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3860,(R Z7779 u94 94),(R (R Z480 u14 14) u26 26)⟩,⟨(R u90 Z1337 90),Z5295,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u8 Z2069 8),Z6218,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2852,(R Z6991 u64 64),Z2852,Z2852⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),(R Z4388 u87 87),(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨(R u90 Z1454 90),(R Z5537 u87 87),(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u107 Z2269 107),(R Z6490 u64 64),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u107 Z3041 107),Z7160,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3433,(R Z7536 u94 94),(R u1 Z39 1)⟩,⟨Z1017,Z4932,Z1017,Z1017⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5757,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2527 49),Z6787,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3683,(R Z7658 u94 94),(R u65 Z233 65)⟩,⟨Z1159,Z5202,Z1159,Z1159⟩,⟨Z1956,Z6030,Z1956,Z1956⟩,⟨Z2681,(R Z6908 u94 94),Z2681,Z2681⟩⟩,⟨⟨(R u43 Z531 43),Z3883,Z7798,(R u43 Z531 43)⟩,⟨Z1371,Z5352,Z1371,Z1371⟩,⟨Z2176,(R Z6348 u64 64),Z2176,Z2176⟩,⟨Z2878,Z7012,Z2878,Z2878⟩⟩,⟨⟨(R u80 Z758 80),Z4496,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1506,(R (R Z5560 u87 87) u102 102),Z1506,Z1506⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),(R Z6578 u94 94),(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,⟨Z3089,(R (R Z7264 u64 64) u94 94),Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3500,Z7576,(R u65 Z71 65)⟩,⟨Z1033,(R Z4973 u87 87),Z1033,Z1033⟩,⟨Z1781,Z5783,Z1781,Z1781⟩,⟨Z2575,(R Z6817 u64 64),Z2575,Z2575⟩⟩,⟨⟨Z341,Z3756,(R Z7684 u64 64),Z341⟩,⟨Z1210,Z5249,Z1210,Z1210⟩,⟨(R Z2021 u47 47),Z6074,(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨(R u62 Z2748 62),Z6947,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨Z581,Z4100,Z7838,Z581⟩,⟨Z1404,Z5376,Z1404,Z1404⟩,⟨(R u43 Z2217 43),(R Z6414 u94 94),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u49 Z2908 49),Z7069,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4555,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1574,Z5660,Z1574,Z1574⟩,⟨Z2329,(R Z6626 u64 64),Z2329,Z2329⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),Z7418,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨Z139,Z3579,(R Z7602 u94 94),Z139⟩,⟨(R Z1094 u87 87),Z5008,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1853,(R Z5819 u102 102),Z1853,Z1853⟩,⟨Z2639,(R Z6849 u94 94),Z2639,Z2639⟩⟩,⟨⟨(R u8 Z369 8),Z3797,Z7748,(R u8 Z369 8)⟩,⟨(R (R Z1252 u72 72) u87 87),Z5270,(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨Z2052,Z6124,Z2052,Z2052⟩,⟨(R u63 Z2802 63),Z6969,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R u80 Z610 80),Z4240,(R u80 Z610 80),(R u80 Z610 80)⟩,⟨Z1433,Z5405,Z1433,Z1433⟩,⟨(R u107 Z2237 107),Z6450,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2986,Z7114,Z2986,Z2986⟩⟩,⟨⟨Z960,Z4596,Z960,Z960⟩,⟨(R u63 Z1590 63),Z5693,(R u63 Z1590 63),(R u63 Z1590 63)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),Z6692,(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨(R Z3315 u127 127),(R Z7455 u94 94),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3392,Z7502,(R u65 Z25 65)⟩,⟨Z998,Z4694,Z998,Z998⟩,⟨(R (R Z1651 u16 16) u64 64),Z5734,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u113 Z2512 113),Z6738,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z191,Z3641,(R Z7634 u94 94),Z191⟩,⟨(R u22 Z1115 22),Z5039,(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z1886,Z5980,Z1886,Z1886⟩,⟨Z2668,(R Z6883 u64 64),Z2668,Z2668⟩⟩,⟨⟨(R u90 Z488 90),Z3866,(R Z7784 u94 94),(R u90 Z488 90)⟩,⟨(R u90 Z1347 90),Z5303,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2092,Z6302,Z2092,Z2092⟩,⟨(R Z2864 u64 64),Z6995,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R Z4404 u87 87),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨Z1464,(R (R Z5543 u87 87) u102 102),Z1464,Z1464⟩,⟨(R u107 Z2273 107),Z6518,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3061,Z7170,Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3460,Z7553,(R u1 Z43 1)⟩,⟨Z1021,Z4940,Z1021,Z1021⟩,⟨Z1742,(R Z5763 u102 102),Z1742,Z1742⟩,⟨(R u49 Z2531 49),Z6796,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z247,Z3707,Z7664,Z247⟩,⟨Z1163,(R Z5223 u87 87),Z1163,Z1163⟩,⟨Z1965,Z6046,Z1965,Z1965⟩,⟨(R u113 Z2708 113),Z6933,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u107 Z547 107),(R Z3918 u87 87),Z7809,(R u107 Z547 107)⟩,⟨Z1384,Z5358,Z1384,Z1384⟩,⟨Z2198,Z6364,Z2198,Z2198⟩,⟨Z2882,(R Z7021 u64 64),Z2882,Z2882⟩⟩,⟨⟨(R u80 (R u78 Z804 78) 80),Z4514,(R u80 (R u78 Z804 78) 80),(R u80 (R u78 Z804 78) 80)⟩,⟨(R Z1513 u94 94),(R Z5568 u87 87),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2316 109),(R Z6585 u94 94),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3099,Z7399,Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3519,Z7583,(R u1 Z91 1)⟩,⟨Z1038,Z4991,Z1038,Z1038⟩,⟨(R u107 Z1815 107),(R Z5792 u102 102),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2588 49),Z6822,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3761,(R (R Z7704 u64 64) u94 94),(R (R Z349 u72 72) u87 87)⟩,⟨(R u22 Z1214 22),Z5254,(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2029,Z6086,Z2029,Z2029⟩,⟨(R (R Z2781 u102 102) u126 126),Z6956,(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨(R Z590 u16 16),Z4192,(R Z7845 u64 64),(R Z590 u16 16)⟩,⟨Z1410,(R Z5382 u102 102),Z1410,Z1410⟩,⟨(R u43 Z2224 43),Z6422,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u113 Z2934 113),Z7091,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4559 u102 102),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1578,Z5667,Z1578,Z1578⟩,⟨(R u45 Z2334 45),(R Z6650 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),Z7424,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨Z149,Z3586,Z7607,Z149⟩,⟨(R u22 Z1099 22),Z5014,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1862,(R Z5825 u102 102),Z1862,Z1862⟩,⟨Z2648,(R Z6853 u94 94),Z2648,Z2648⟩⟩,⟨⟨(R u8 Z376 8),Z3821,Z7755,(R u8 Z376 8)⟩,⟨(R Z1276 u26 26),Z5274,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2057,Z6140,Z2057,Z2057⟩,⟨Z2819,(R Z6973 u94 94),Z2819,Z2819⟩⟩,⟨⟨(R u45 Z631 45),Z4280,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R Z1439 u26 26),(R Z5521 u87 87),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨(R u107 Z2241 107),(R Z6460 u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z2993 u126 126),(R Z7127 u64 64),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨Z972,Z4601,Z972,Z972⟩,⟨Z1610,Z5699,Z1610,Z1610⟩,⟨(R u80 Z2479 80),(R Z6700 u64 64),(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3319,(R Z7459 u94 94),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3399,Z7508,(R u65 Z29 65)⟩,⟨Z1003,Z4921,Z1003,Z1003⟩,⟨Z1660,Z5740,Z1660,Z1660⟩,⟨(R u113 Z2517 113),(R Z6747 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3671,Z7647,(R u1 Z200 1)⟩,⟨Z1151,Z5047,Z1151,Z1151⟩,⟨Z1890,(R Z5996 u94 94),Z1890,Z1890⟩,⟨Z2672,Z6889,Z2672,Z2672⟩⟩,⟨⟨Z500,Z3875,(R Z7789 u94 94),Z500⟩,⟨(R (R u90 Z1355 90) u94 94),(R Z5329 u87 87),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R (R Z2101 u72 72) u102 102),(R Z6316 u94 94),(R (R Z2101 u72 72) u102 102),(R (R Z2101 u72 72) u102 102)⟩,⟨Z2869,(R Z7002 u94 94),Z2869,Z2869⟩⟩,⟨⟨Z724,Z4476,Z724,Z724⟩,⟨Z1469,(R Z5547 u87 87),Z1469,Z1469⟩,⟨(R u107 Z2277 107),Z6540,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R Z3073 u64 64),Z7219,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3465,Z7568,(R u65 Z63 65)⟩,⟨Z1025,Z4946,Z1025,Z1025⟩,⟨Z1755,Z5769,Z1755,Z1755⟩,⟨(R u113 Z2551 113),Z6806,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u8 Z302 8),Z3713,Z7669,(R u8 Z302 8)⟩,⟨Z1167,(R (R Z5227 u87 87) u102 102),Z1167,Z1167⟩,⟨Z1969,Z6054,Z1969,Z1969⟩,⟨(R u113 Z2718 113),Z6938,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u107 Z556 107),Z4060,(R Z7816 u64 64),(R u107 Z556 107)⟩,⟨Z1390,Z5366,Z1390,Z1390⟩,⟨Z2204,Z6392,Z2204,Z2204⟩,⟨Z2886,Z7027,Z2886,Z2886⟩⟩,⟨⟨(R u80 Z810 80),Z4528,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R Z1517 u94 94),(R Z5574 u87 87),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2321 109),(R Z6592 u94 94),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3103,Z7405,Z3103,Z3103⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3531,Z7589,(R u65 Z116 65)⟩,⟨Z1042,Z4997,Z1042,Z1042⟩,⟨(R u107 Z1828 107),Z5798,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2604 113),Z6827,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u8 Z354 8),Z3765,(R Z7733 u94 94),(R u8 Z354 8)⟩,⟨(R u8 Z1218 8),(R Z5260 u102 102),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2043,(R Z6098 u64 64),Z2043,Z2043⟩,⟨(R (R (R Z2785 u86 86) u102 102) u126 126),Z6961,(R (R (R Z2785 u86 86) u102 102) u126 126),(R (R (R Z2785 u86 86) u102 102) u126 126)⟩⟩,⟨⟨(R u80 Z597 80),Z4212,(R Z7852 u64 64),(R u80 Z597 80)⟩,⟨Z1419,Z5387,Z1419,Z1419⟩,⟨(R u107 Z2228 107),Z6432,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u62 Z2947 62),Z7100,(R u62 Z2947 62),(R u62 Z2947 62)⟩⟩,⟨⟨(R u90 Z924 90),Z4570,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨(R u63 Z1582 63),Z5673,(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6666,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3307,Z7430,Z3307,Z3307⟩⟩⟩,⟨⟨⟨Z161,Z3596,Z7613,Z161⟩,⟨(R u22 Z1103 22),Z5018,(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z1869,Z5838,Z1869,Z1869⟩,⟨Z2652,Z6858,Z2652,Z2652⟩⟩,⟨⟨Z406,Z3827,(R Z7770 u94 94),Z406⟩,⟨(R u90 Z1283 90),Z5280,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2061,Z6160,Z2061,Z2061⟩,⟨(R (R Z2838 u87 87) u127 127),Z6977,(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4295,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u90 Z1443 90),(R Z5526 u87 87),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u43 Z2245 43),Z6470,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u43 Z3007 43),(R Z7140 u94 94),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R Z985 u87 87),(R Z4624 u102 102),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R (R Z1622 u87 87) u127 127),Z5711,(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u49 Z2490 49),Z6716,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3324,Z7469,Z3324,Z3324⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3337,(R Z7482 u64 64),(R u1 Z18 1)⟩,⟨Z991,Z4652,Z991,Z991⟩,⟨Z1627,Z5720,Z1627,Z1627⟩,⟨(R u49 Z2505 49),Z6723,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z181,Z3618,(R Z7622 u64 64),Z181⟩,⟨(R u22 Z1108 22),Z5025,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1876,Z5854,Z1876,Z1876⟩,⟨Z2661,Z6869,Z2661,Z2661⟩⟩,⟨⟨Z459,Z3854,(R Z7776 u94 94),Z459⟩,⟨Z1306,(R Z5287 u102 102),Z1306,Z1306⟩,⟨Z2066,(R Z6198 u94 94),Z2066,Z2066⟩,⟨Z2844,(R Z6983 u94 94),Z2844,Z2844⟩⟩,⟨⟨(R u109 Z660 109),(R Z4382 u87 87),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u90 Z1450 90),(R (R Z5534 u87 87) u102 102),(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u43 Z2250 43),Z6480,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u107 Z3028 107),Z7149,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3420,(R Z7533 u94 94),(R u1 Z36 1)⟩,⟨Z1008,(R Z4929 u102 102),Z1008,Z1008⟩,⟨(R Z1673 u94 94),Z5754,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u49 Z2524 49),Z6783,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3679,(R Z7655 u94 94),(R u65 Z227 65)⟩,⟨Z1156,Z5197,Z1156,Z1156⟩,⟨Z1946,Z6014,Z1946,Z1946⟩,⟨Z2678,(R Z6900 u64 64),Z2678,Z2678⟩⟩,⟨⟨(R u43 Z519 43),Z3880,(R (R Z7795 u64 64) u94 94),(R u43 Z519 43)⟩,⟨Z1361,(R Z5335 u87 87),Z1361,Z1361⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6336,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2875,(R Z7007 u94 94),Z2875,Z2875⟩⟩,⟨⟨(R Z750 u47 47),Z4488,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R Z1490 u61 61),(R Z5555 u87 87),(R Z1490 u61 61),(R Z1490 u61 61)⟩,⟨(R u45 Z2306 45),(R Z6570 u94 94),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3079,(R Z7256 u64 64),Z3079,Z3079⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3495,Z7573,(R u65 Z68 65)⟩,⟨Z1030,(R Z4969 u87 87),Z1030,Z1030⟩,⟨(R Z1778 u102 102),Z5776,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2556 113),Z6812,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z317,Z3733,(R Z7681 u64 64),Z317⟩,⟨Z1206,(R Z5232 u87 87),Z1206,Z1206⟩,⟨(R Z2017 u47 47),(R Z6066 u94 94),(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨Z2734,Z6944,Z2734,Z2734⟩⟩,⟨⟨Z568,Z4088,Z7833,Z568⟩,⟨Z1395,Z5373,Z1395,Z1395⟩,⟨(R u43 Z2213 43),Z6406,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2891,Z7040,Z2891,Z2891⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4544,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u62 (R u22 Z1534 22) 62),(R Z5655 u102 102),(R u62 (R u22 Z1534 22) 62),(R u62 (R u22 Z1534 22) 62)⟩,⟨(R u109 Z2326 109),Z6612,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u62 Z3176 62),Z7415,(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3561,(R Z7599 u94 94),(R u65 Z127 65)⟩,⟨(R (R Z1090 u86 86) u87 87),(R Z5004 u102 102),(R (R Z1090 u86 86) u87 87),(R (R Z1090 u86 86) u87 87)⟩,⟨Z1847,Z5808,Z1847,Z1847⟩,⟨(R u113 Z2617 113),Z6843,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u8 Z363 8),Z3793,(R (R Z7740 u64 64) u94 94),(R u8 Z363 8)⟩,⟨(R (R (R Z1248 u72 72) u86 86) u87 87),Z5265,(R (R (R Z1248 u72 72) u86 86) u87 87),(R (R (R Z1248 u72 72) u86 86) u87 87)⟩,⟨Z2049,Z6118,Z2049,Z2049⟩,⟨(R u63 Z2796 63),Z6966,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z605,Z4228,Z605,Z605⟩,⟨Z1430,Z5399,Z1430,Z1430⟩,⟨(R u107 Z2234 107),Z6442,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2975,Z7110,Z2975,Z2975⟩⟩,⟨⟨Z957,(R Z4589 u102 102),Z957,Z957⟩,⟨(R u63 Z1587 63),(R Z5682 u102 102),(R u63 Z1587 63),(R u63 Z1587 63)⟩,⟨Z2435,(R Z6686 u64 64),Z2435,Z2435⟩,⟨(R (R Z3312 u126 126) u127 127),Z7449,(R (R Z3312 u126 126) u127 127),(R (R Z3312 u126 126) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3357,(R Z7492 u94 94),(R u65 Z22 65)⟩,⟨Z995,Z4676,Z995,Z995⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z5728 u102 102),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2509 113),Z6729,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z188 u72 72),Z3633,Z7628,(R Z188 u72 72)⟩,⟨(R u22 Z1112 22),(R Z5031 u102 102),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z1882,Z5960,Z1882,Z1882⟩,⟨Z2665,(R Z6873 u64 64),Z2665,Z2665⟩⟩,⟨⟨(R Z483 u26 26),Z3861,(R (R Z7781 u64 64) u94 94),(R Z483 u26 26)⟩,⟨(R u90 Z1341 90),Z5298,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2080,(R Z6230 u64 64),Z2080,Z2080⟩,⟨Z2853,(R Z6992 u94 94),Z2853,Z2853⟩⟩,⟨⟨(R u80 (R u78 Z699 78) 80),(R (R Z4392 u87 87) u102 102),(R u80 (R u78 Z699 78) 80),(R u80 (R u78 Z699 78) 80)⟩,⟨(R u90 Z1455 90),(R Z5538 u87 87),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u107 Z2270 107),(R Z6492 u64 64),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u107 Z3045 107),(R Z7166 u64 64),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3434,(R (R Z7538 u64 64) u94 94),(R u1 Z40 1)⟩,⟨Z1018,Z4933,Z1018,Z1018⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5758,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2528 49),Z6788,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3684,(R (R Z7659 u64 64) u94 94),(R u65 Z237 65)⟩,⟨Z1160,Z5203,Z1160,Z1160⟩,⟨Z1959,Z6032,Z1959,Z1959⟩,⟨(R u49 Z2682 49),Z6913,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z533,Z3884,Z7803,Z533⟩,⟨Z1381,Z5353,Z1381,Z1381⟩,⟨Z2177,Z6350,Z2177,Z2177⟩,⟨Z2879,Z7013,Z2879,Z2879⟩⟩,⟨⟨Z764,Z4498,Z764,Z764⟩,⟨Z1507,(R (R Z5561 u87 87) u102 102),Z1507,Z1507⟩,⟨(R u109 Z2313 109),(R Z6580 u94 94),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3091,Z7279,Z3091,Z3091⟩⟩⟩,⟨⟨⟨Z87,Z3503,(R Z7577 u64 64),Z87⟩,⟨Z1034,(R Z4974 u87 87),Z1034,Z1034⟩,⟨(R Z1782 u102 102),(R Z5789 u102 102),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u49 Z2576 49),Z6819,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z344,Z3758,(R Z7686 u64 64),Z344⟩,⟨(R u8 Z1211 8),(R Z5250 u102 102),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R Z2022 u47 47),Z6078,(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨(R u62 (R u22 Z2749 22) 62),(R Z6950 u94 94),(R u62 (R u22 Z2749 22) 62),(R u62 (R u22 Z2749 22) 62)⟩⟩,⟨⟨(R Z586 u16 16),Z4104,(R Z7839 u64 64),(R Z586 u16 16)⟩,⟨Z1407,Z5377,Z1407,Z1407⟩,⟨(R u43 Z2218 43),(R Z6416 u94 94),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u113 Z2921 113),(R Z7073 u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4556,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1575,Z5663,Z1575,Z1575⟩,⟨(R u45 Z2330 45),(R Z6628 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),Z7419,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨Z141,Z3581,(R Z7603 u94 94),Z141⟩,⟨(R u22 Z1096 22),Z5009,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1856,(R Z5820 u102 102),Z1856,Z1856⟩,⟨Z2645,(R Z6850 u94 94),Z2645,Z2645⟩⟩,⟨⟨(R u8 Z372 8),Z3799,Z7750,(R u8 Z372 8)⟩,⟨(R (R Z1253 u72 72) u86 86),Z5271,(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨(R u8 Z2053 8),Z6132,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R u63 Z2807 63),(R Z6970 u64 64),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z611,Z4244,Z611,Z611⟩,⟨(R Z1434 u26 26),Z5408,(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u107 Z2238 107),Z6454,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u90 Z2987 90),Z7115,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z962,Z4597,Z962,Z962⟩,⟨(R u63 Z1591 63),Z5694,(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),Z6694,(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨(R Z3316 u126 126),(R Z7456 u94 94),(R Z3316 u126 126),(R Z3316 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3393,(R Z7503 u94 94),(R u65 Z26 65)⟩,⟨Z999,Z4696,Z999,Z999⟩,⟨Z1656,Z5735,Z1656,Z1656⟩,⟨(R u113 Z2513 113),(R Z6739 u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z192 u72 72),Z3653,Z7639,(R Z192 u72 72)⟩,⟨(R u22 Z1119 22),Z5042,(R u22 Z1119 22),(R u22 Z1119 22)⟩,⟨Z1887,Z5982,Z1887,Z1887⟩,⟨Z2669,Z6886,Z2669,Z2669⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3868,(R (R Z7786 u64 64) u94 94),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u90 Z1348 90),Z5304,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R (R Z2097 u72 72) u102 102),Z6304,(R (R Z2097 u72 72) u102 102),(R (R Z2097 u72 72) u102 102)⟩,⟨(R Z2865 u64 64),Z6997,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R Z4408 u87 87),(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨Z1466,(R Z5544 u87 87),Z1466,Z1466⟩,⟨(R u107 Z2274 107),(R Z6530 u64 64),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3067,(R Z7171 u64 64),Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3462,Z7561,(R u1 Z44 1)⟩,⟨Z1022,Z4942,Z1022,Z1022⟩,⟨Z1748,(R Z5764 u102 102),Z1748,Z1748⟩,⟨(R u49 Z2532 49),(R Z6797 u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u22 (R u8 Z263 8) 22),Z3708,(R Z7666 u64 64),(R u22 (R u8 Z263 8) 22)⟩,⟨Z1164,(R Z5224 u87 87),Z1164,Z1164⟩,⟨Z1966,Z6048,Z1966,Z1966⟩,⟨(R u113 Z2712 113),Z6934,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u107 Z548 107),Z3926,(R Z7811 u64 64),(R u107 Z548 107)⟩,⟨Z1385,Z5359,Z1385,Z1385⟩,⟨Z2201,(R Z6366 u94 94),Z2201,Z2201⟩,⟨Z2883,Z7023,Z2883,Z2883⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),Z4516,(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨(R Z1514 u94 94),(R Z5569 u87 87),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2317 109),(R Z6586 u94 94),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3100,Z7401,Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3521,Z7584,(R u1 Z100 1)⟩,⟨Z1039,Z4992,Z1039,Z1039⟩,⟨(R u107 Z1818 107),(R Z5793 u102 102),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2591 49),Z6823,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z3762,Z7708,(R (R Z350 u72 72) u87 87)⟩,⟨(R u22 (R u8 Z1215 8) 22),Z5255,(R u22 (R u8 Z1215 8) 22),(R u22 (R u8 Z1215 8) 22)⟩,⟨Z2032,Z6088,Z2032,Z2032⟩,⟨(R (R Z2782 u86 86) u126 126),(R Z6958 u64 64),(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4200 u87 87),(R Z7847 u64 64),(R Z591 u16 16)⟩,⟨Z1411,Z5383,Z1411,Z1411⟩,⟨(R (R u43 Z2225 43) u47 47),Z6426,(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨(R u113 Z2937 113),Z7095,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z883,(R Z4560 u102 102),Z883,Z883⟩,⟨(R u63 Z1579 63),Z5668,(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6657,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R Z7425 u94 94),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3589,Z7608,(R u8 Z158 8)⟩,⟨(R u22 Z1100 22),Z5015,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1863,(R Z5828 u102 102),Z1863,Z1863⟩,⟨Z2649,(R (R Z6855 u64 64) u94 94),Z2649,Z2649⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z3823,(R Z7758 u64 64),(R (R u8 Z377 8) u16 16)⟩,⟨(R Z1278 u26 26),(R Z5277 u102 102),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u8 Z2058 8),Z6152,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R Z2834 u127 127),Z6974,(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨(R u45 Z633 45),(R Z4284 u102 102),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u90 Z1440 90),(R Z5522 u87 87),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨Z2242,Z6462,Z2242,Z2242⟩,⟨Z2999,(R Z7137 u94 94),Z2999,Z2999⟩⟩,⟨⟨Z982,Z4603,Z982,Z982⟩,⟨(R Z1619 u87 87),Z5708,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u80 Z2480 80),(R Z6710 u64 64),(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3320,(R (R Z7460 u64 64) u94 94),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3412,(R Z7522 u94 94),(R u65 Z30 65)⟩,⟨Z1004,(R Z4923 u87 87),Z1004,Z1004⟩,⟨(R u80 Z1661 80),Z5743,(R u80 Z1661 80),(R u80 Z1661 80)⟩,⟨(R u113 Z2518 113),Z6758,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3672,Z7648,(R u1 Z206 1)⟩,⟨Z1152,Z5048,Z1152,Z1152⟩,⟨(R u45 Z1892 45),Z5998,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2673,(R Z6892 u94 94),Z2673,Z2673⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z3876,(R (R Z7790 u64 64) u94 94),(R u90 (R u78 Z502 78) 90)⟩,⟨(R (R u90 Z1356 90) u94 94),(R Z5330 u87 87),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6320,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2870,(R Z7003 u94 94),Z2870,Z2870⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z4477,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨Z1471,(R Z5548 u87 87),Z1471,Z1471⟩,⟨(R u107 Z2278 107),Z6552,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R Z3074 u64 64),Z7223,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3467,(R Z7569 u94 94),(R u65 Z64 65)⟩,⟨Z1026,Z4947,Z1026,Z1026⟩,⟨Z1756,Z5770,Z1756,Z1756⟩,⟨(R u113 Z2552 113),Z6808,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u8 Z305 8),Z3716,Z7673,(R u8 Z305 8)⟩,⟨Z1168,(R Z5228 u87 87),Z1168,Z1168⟩,⟨Z1996,Z6056,Z1996,Z1996⟩,⟨(R u113 Z2719 113),Z6940,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4068 u87 87),Z7819,(R u107 Z557 107)⟩,⟨Z1391,Z5367,Z1391,Z1391⟩,⟨Z2205,(R Z6398 u64 64),Z2205,Z2205⟩,⟨Z2887,(R Z7030 u64 64),Z2887,Z2887⟩⟩,⟨⟨(R u80 (R u78 Z815 78) 80),Z4532,(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨Z1518,(R Z5577 u87 87),Z1518,Z1518⟩,⟨(R u109 Z2322 109),(R Z6594 u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3104,Z7406,Z3104,Z3104⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3533,Z7593,(R u65 Z117 65)⟩,⟨(R u22 Z1044 22),Z4998,(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨Z1833,Z5799,Z1833,Z1833⟩,⟨(R u113 Z2605 113),(R Z6828 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u8 Z356 8),Z3767,(R Z7734 u94 94),(R u8 Z356 8)⟩,⟨Z1219,Z5261,Z1219,Z1219⟩,⟨Z2044,(R Z6100 u64 64),Z2044,Z2044⟩,⟨(R (R (R Z2786 u86 86) u102 102) u126 126),(R Z6962 u94 94),(R (R (R Z2786 u86 86) u102 102) u126 126),(R (R (R Z2786 u86 86) u102 102) u126 126)⟩⟩,⟨⟨Z599,Z4214,Z599,Z599⟩,⟨Z1420,(R Z5391 u102 102),Z1420,Z1420⟩,⟨(R u107 Z2229 107),Z6434,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u62 Z2952 62),Z7101,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R Z932 u86 86),Z4572,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1583,Z5674,Z1583,Z1583⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6670 u64 64),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3308,Z7432,Z3308,Z3308⟩⟩⟩,⟨⟨⟨Z165,Z3613,Z7615,Z165⟩,⟨(R u22 Z1104 22),(R Z5021 u102 102),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1870,Z5843,Z1870,Z1870⟩,⟨Z2653,Z6863,Z2653,Z2653⟩⟩,⟨⟨(R u1 Z414 1),Z3829,(R Z7771 u94 94),(R u1 Z414 1)⟩,⟨(R u90 Z1284 90),Z5281,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u8 Z2062 8),(R Z6166 u64 64),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R (R Z2839 u87 87) u127 127),Z6978,(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4296,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1446,(R Z5527 u87 87),Z1446,Z1446⟩,⟨(R u43 Z2246 43),Z6472,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u43 Z3009 43),(R Z7141 u94 94),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z986,(R Z4632 u102 102),Z986,Z986⟩,⟨(R (R Z1623 u87 87) u127 127),Z5712,(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u49 Z2492 49),Z6718,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3325,Z7474,Z3325,Z3325⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3339,Z7483,(R u65 Z19 65)⟩,⟨Z992,Z4656,Z992,Z992⟩,⟨Z1630,Z5721,Z1630,Z1630⟩,⟨(R u113 Z2506 113),Z6724,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z182,Z3619,Z7623,Z182⟩,⟨(R u22 Z1109 22),Z5026,(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨Z1878,Z5857,Z1878,Z1878⟩,⟨Z2662,Z6870,Z2662,Z2662⟩⟩,⟨⟨Z463,Z3858,(R Z7777 u94 94),Z463⟩,⟨(R u90 Z1335 90),(R Z5288 u102 102),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u8 Z2067 8),Z6204,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2846,Z6984,Z2846,Z2846⟩⟩,⟨⟨(R u109 Z663 109),(R Z4384 u87 87),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u90 Z1452 90),(R Z5535 u87 87),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u43 Z2251 43),Z6482,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u107 Z3033 107),(R Z7151 u64 64),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3427,(R Z7534 u94 94),(R u1 Z37 1)⟩,⟨Z1009,Z4930,Z1009,Z1009⟩,⟨Z1678,Z5755,Z1678,Z1678⟩,⟨(R u49 Z2525 49),(R Z6784 u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3680,(R Z7656 u94 94),(R u65 Z231 65)⟩,⟨Z1157,Z5198,Z1157,Z1157⟩,⟨Z1949,(R Z6026 u64 64),Z1949,Z1949⟩,⟨Z2679,Z6904,Z2679,Z2679⟩⟩,⟨⟨(R u43 Z522 43),Z3881,(R (R Z7796 u64 64) u94 94),(R u43 Z522 43)⟩,⟨Z1362,(R Z5336 u87 87),Z1362,Z1362⟩,⟨Z2155,Z6340,Z2155,Z2155⟩,⟨Z2876,(R (R Z7008 u64 64) u94 94),Z2876,Z2876⟩⟩,⟨⟨(R u80 Z755 80),Z4493,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1503,(R Z5556 u87 87),Z1503,Z1503⟩,⟨(R u45 Z2308 45),(R Z6572 u94 94),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3083,(R Z7260 u94 94),Z3083,Z3083⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3496,Z7574,(R u65 Z69 65)⟩,⟨Z1031,(R Z4970 u87 87),Z1031,Z1031⟩,⟨(R Z1779 u102 102),Z5779,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2557 113),Z6813,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z320,Z3735,Z7682,Z320⟩,⟨(R u8 Z1207 8),Z5247,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R Z2018 u47 47),(R Z6068 u94 94),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨(R u62 Z2736 62),(R Z6945 u64 64),(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨Z573,(R Z4092 u102 102),(R Z7836 u64 64),Z573⟩,⟨Z1397,(R Z5374 u102 102),Z1397,Z1397⟩,⟨(R u43 Z2214 43),Z6410,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2892,Z7041,Z2892,Z2892⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4553,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1572,Z5657,Z1572,Z1572⟩,⟨(R u109 Z2327 109),Z6616,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u62 Z3177 62),Z7416,(R u62 Z3177 62),(R u62 Z3177 62)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3572,(R Z7600 u94 94),(R u65 Z128 65)⟩,⟨(R (R Z1091 u86 86) u87 87),Z5006,(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z1849,Z5811,Z1849,Z1849⟩,⟨Z2626,Z6844,Z2626,Z2626⟩⟩,⟨⟨(R u8 Z365 8),Z3794,Z7744,(R u8 Z365 8)⟩,⟨(R (R (R Z1250 u72 72) u86 86) u87 87),Z5268,(R (R (R Z1250 u72 72) u86 86) u87 87),(R (R (R Z1250 u72 72) u86 86) u87 87)⟩,⟨Z2050,Z6120,Z2050,Z2050⟩,⟨Z2797,Z6967,Z2797,Z2797⟩⟩,⟨⟨(R u80 Z608 80),Z4232,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1431,Z5403,Z1431,Z1431⟩,⟨(R u107 Z2235 107),(R Z6446 u64 64),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u90 Z2976 90),Z7111,(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z958,(R Z4592 u102 102),Z958,Z958⟩,⟨(R u63 Z1588 63),(R Z5683 u102 102),(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨(R (R Z2456 u47 47) u64 64),(R Z6688 u64 64),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨(R (R Z3313 u126 126) u127 127),(R Z7452 u64 64),(R (R Z3313 u126 126) u127 127),(R (R Z3313 u126 126) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3359,Z7493,(R u65 Z23 65)⟩,⟨Z996,Z4680,Z996,Z996⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z5729 u102 102),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2510 113),(R Z6730 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3637,(R Z7629 u64 64),(R Z189 u72 72)⟩,⟨(R u22 Z1113 22),(R Z5032 u102 102),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z1884,Z5972,Z1884,Z1884⟩,⟨Z2666,Z6874,Z2666,Z2666⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3862,(R Z7782 u94 94),(R (R Z484 u14 14) u26 26)⟩,⟨(R u90 Z1342 90),Z5299,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2081,Z6298,Z2081,Z2081⟩,⟨(R Z2861 u64 64),Z6993,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u78 Z702 78),(R Z4396 u87 87),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1457,(R Z5539 u87 87),Z1457,Z1457⟩,⟨(R u107 Z2271 107),(R Z6498 u94 94),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R Z3047 u127 127),Z7167,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3437,Z7542,(R u1 Z41 1)⟩,⟨Z1019,Z4934,Z1019,Z1019⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5761 u102 102),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2529 49),Z6789,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3686,Z7662,(R u65 Z239 65)⟩,⟨Z1161,Z5204,Z1161,Z1161⟩,⟨Z1962,Z6042,Z1962,Z1962⟩,⟨(R u49 Z2688 49),(R Z6916 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u107 Z542 107),Z3885,(R Z7807 u64 64),(R u107 Z542 107)⟩,⟨Z1382,(R Z5355 u102 102),Z1382,Z1382⟩,⟨Z2178,Z6354,Z2178,Z2178⟩,⟨Z2880,(R Z7015 u64 64),Z2880,Z2880⟩⟩,⟨⟨Z767,Z4500,Z767,Z767⟩,⟨Z1509,(R (R Z5562 u87 87) u102 102),Z1509,Z1509⟩,⟨(R u109 Z2314 109),(R Z6582 u94 94),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3096,(R Z7282 u64 64),Z3096,Z3096⟩⟩⟩,⟨⟨⟨Z88,Z3505,(R Z7579 u94 94),Z88⟩,⟨Z1035,(R Z4975 u87 87),Z1035,Z1035⟩,⟨Z1784,(R Z5790 u102 102),Z1784,Z1784⟩,⟨(R u49 Z2578 49),(R Z6820 u94 94),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z3759,(R Z7700 u94 94),(R (R Z347 u72 72) u87 87)⟩,⟨(R u22 Z1212 22),Z5252,(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2025,Z6082,Z2025,Z2025⟩,⟨(R u22 Z2750 22),Z6951,(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨(R Z587 u16 16),Z4108,(R Z7841 u64 64),(R Z587 u16 16)⟩,⟨Z1408,Z5378,Z1408,Z1408⟩,⟨(R u43 Z2222 43),Z6418,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u113 Z2924 113),Z7078,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4557 u102 102),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u63 Z1576 63),(R Z5664 u102 102),(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨(R u45 Z2331 45),Z6630,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z7420,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3582,(R (R Z7604 u64 64) u94 94),(R u8 Z146 8)⟩,⟨(R u22 Z1097 22),Z5012,(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z1858,(R Z5823 u102 102),Z1858,Z1858⟩,⟨Z2646,(R Z6851 u94 94),Z2646,Z2646⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z3800,(R Z7753 u64 64),(R (R u8 Z374 8) u16 16)⟩,⟨Z1254,Z5272,Z1254,Z1254⟩,⟨Z2054,(R Z6134 u94 94),Z2054,Z2054⟩,⟨Z2810,Z6971,Z2810,Z2810⟩⟩,⟨⟨Z615,(R Z4260 u87 87),Z615,Z615⟩,⟨(R Z1435 u26 26),Z5409,(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u107 Z2239 107),Z6456,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u90 Z2988 90),Z7116,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨Z970,Z4599,Z970,Z970⟩,⟨(R u63 Z1592 63),Z5695,(R u63 Z1592 63),(R u63 Z1592 63)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R Z6697 u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨Z3317,(R Z7457 u94 94),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3395,Z7506,(R u65 Z27 65)⟩,⟨Z1000,Z4700,Z1000,Z1000⟩,⟨(R u80 Z1657 80),Z5738,(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R u113 Z2515 113),Z6742,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z193 u72 72),Z3654,(R Z7642 u64 64),(R Z193 u72 72)⟩,⟨(R u22 Z1120 22),Z5043,(R u22 Z1120 22),(R u22 Z1120 22)⟩,⟨Z1888,Z5992,Z1888,Z1888⟩,⟨Z2670,Z6887,Z2670,Z2670⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z3873,(R Z7787 u94 94),(R u90 (R u78 Z497 78) 90)⟩,⟨(R u90 Z1353 90),Z5307,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R (R Z2098 u72 72) u102 102),Z6312,(R (R Z2098 u72 72) u102 102),(R (R Z2098 u72 72) u102 102)⟩,⟨(R Z2866 u64 64),(R Z7000 u64 64),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u78 Z715 78),(R Z4412 u87 87),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1467,(R Z5545 u87 87),Z1467,Z1467⟩,⟨(R u107 Z2275 107),(R Z6534 u94 94),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3068,Z7215,Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3463,(R Z7563 u64 64),(R u1 Z45 1)⟩,⟨Z1023,(R Z4944 u102 102),Z1023,Z1023⟩,⟨Z1749,(R Z5765 u102 102),Z1749,Z1749⟩,⟨(R u113 Z2549 113),Z6800,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),Z3710,Z7667,(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨Z1165,(R Z5225 u87 87),Z1165,Z1165⟩,⟨Z1967,Z6050,Z1967,Z1967⟩,⟨(R u113 Z2713 113),Z6936,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u107 Z551 107),Z3946,Z7812,(R u107 Z551 107)⟩,⟨Z1388,Z5360,Z1388,Z1388⟩,⟨Z2202,Z6384,Z2202,Z2202⟩,⟨Z2884,Z7024,Z2884,Z2884⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),Z4520,(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨(R Z1515 u94 94),(R Z5572 u87 87),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2319 109),(R Z6588 u94 94),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3101,(R Z7402 u94 94),Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3527,(R Z7587 u64 64),(R u1 Z104 1)⟩,⟨Z1040,Z4993,Z1040,Z1040⟩,⟨(R u107 Z1819 107),Z5796,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2602 113),Z6824,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z3763,(R Z7711 u64 64),(R (R Z351 u72 72) u87 87)⟩,⟨(R u22 Z1216 22),Z5258,(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2035,Z6092,Z2035,Z2035⟩,⟨(R (R Z2783 u86 86) u102 102),Z6959,(R (R Z2783 u86 86) u102 102),(R (R Z2783 u86 86) u102 102)⟩⟩,⟨⟨(R u80 Z592 80),Z4206,(R Z7850 u64 64),(R u80 Z592 80)⟩,⟨Z1413,Z5384,Z1413,Z1413⟩,⟨(R u107 Z2226 107),Z6428,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2942,(R Z7098 u94 94),Z2942,Z2942⟩⟩,⟨⟨(R Z907 u26 26),Z4564,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1580,Z5669,Z1580,Z1580⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6658,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨(R (R u63 (R Z3236 u47 47) 63) u64 64),Z7428,(R (R u63 (R Z3236 u47 47) 63) u64 64),(R (R u63 (R Z3236 u47 47) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3591,(R Z7611 u64 64),(R u8 Z159 8)⟩,⟨(R u22 Z1101 22),Z5016,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1864,(R Z5829 u102 102),Z1864,Z1864⟩,⟨Z2650,Z6856,Z2650,Z2650⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z3825,(R Z7765 u64 64),(R (R u8 Z378 8) u16 16)⟩,⟨(R Z1279 u26 26),Z5278,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u8 Z2059 8),Z6154,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨(R (R Z2835 u87 87) u127 127),Z6975,(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩⟩,⟨⟨(R u45 Z634 45),Z4288,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u90 Z1441 90),(R Z5523 u87 87),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u43 Z2243 43),Z6464,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u43 Z3002 43),(R Z7138 u94 94),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R Z983 u87 87),Z4604,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R (R Z1620 u87 87) u127 127),(R Z5709 u102 102),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u80 Z2481 80),(R Z6712 u64 64),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3321,Z7464,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3413,Z7526,(R u65 Z32 65)⟩,⟨Z1005,Z4926,Z1005,Z1005⟩,⟨(R u80 Z1668 80),Z5744,(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨(R u113 Z2521 113),(R Z6763 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3674,(R Z7652 u94 94),(R u65 Z221 65)⟩,⟨Z1153,Z5051,Z1153,Z1153⟩,⟨(R u109 Z1930 109),Z6006,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2674,Z6895,Z2674,Z2674⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z3877,(R Z7791 u94 94),(R u90 (R u78 Z504 78) 90)⟩,⟨(R (R u90 Z1358 90) u94 94),(R Z5331 u87 87),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6330,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2871,(R Z7004 u94 94),Z2871,Z2871⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z4479,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨Z1477,(R (R Z5551 u87 87) u102 102),Z1477,Z1477⟩,⟨Z2294,Z6554,Z2294,Z2294⟩,⟨(R Z3075 u64 64),(R Z7226 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3488,Z7570,(R u65 Z65 65)⟩,⟨Z1027,Z4949,Z1027,Z1027⟩,⟨Z1771,Z5771,Z1771,Z1771⟩,⟨(R u113 Z2553 113),(R Z6809 u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u8 Z308 8),Z3719,Z7674,(R u8 Z308 8)⟩,⟨Z1201,(R Z5229 u87 87),Z1201,Z1201⟩,⟨Z2006,Z6058,Z2006,Z2006⟩,⟨(R u113 Z2720 113),Z6941,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u107 Z558 107),Z4076,(R Z7822 u64 64),(R u107 Z558 107)⟩,⟨Z1392,Z5368,Z1392,Z1392⟩,⟨Z2206,(R Z6400 u64 64),Z2206,Z2206⟩,⟨Z2888,Z7032,Z2888,Z2888⟩⟩,⟨⟨(R u80 (R u78 Z816 78) 80),Z4536,(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨(R u22 Z1521 22),(R Z5578 u87 87),(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u109 Z2323 109),(R (R Z6597 u64 64) u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 Z3150 109),Z7411,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3553,(R Z7596 u64 64),(R u65 Z118 65)⟩,⟨Z1068,Z4999,Z1068,Z1068⟩,⟨Z1837,Z5802,Z1837,Z1837⟩,⟨(R u113 Z2612 113),Z6833,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u8 Z357 8),Z3771,(R Z7735 u94 94),(R u8 Z357 8)⟩,⟨(R u8 Z1220 8),Z5262,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2046,Z6110,Z2046,Z2046⟩,⟨Z2787,Z6963,Z2787,Z2787⟩⟩,⟨⟨(R u80 Z602 80),Z4216,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1421,(R Z5392 u102 102),Z1421,Z1421⟩,⟨(R u107 Z2230 107),Z6436,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u62 Z2958 62),Z7103,(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨Z936,Z4574,Z936,Z936⟩,⟨Z1584,Z5675,Z1584,Z1584⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6674,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3309,(R Z7433 u64 64),Z3309,Z3309⟩⟩⟩,⟨⟨⟨Z175,Z3614,(R Z7617 u64 64),Z175⟩,⟨(R u22 Z1105 22),Z5022,(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1873,Z5844,Z1873,Z1873⟩,⟨Z2654,Z6865,Z2654,Z2654⟩⟩,⟨⟨(R u65 Z434 65),Z3830,(R Z7772 u94 94),(R u65 Z434 65)⟩,⟨(R u90 Z1286 90),Z5282,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2063,(R Z6168 u64 64),Z2063,Z2063⟩,⟨Z2840,Z6979,Z2840,Z2840⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4376 u87 87),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1447,(R Z5528 u87 87),Z1447,Z1447⟩,⟨(R u43 Z2247 43),Z6474,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u63 (R u43 Z3011 43) 63),(R Z7142 u94 94),(R u63 (R u43 Z3011 43) 63),(R u63 (R u43 Z3011 43) 63)⟩⟩,⟨⟨(R Z988 u87 87),(R Z4634 u102 102),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R (R Z1624 u87 87) u127 127),Z5713,(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R u49 Z2496 49),Z6719,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3326,Z7475,Z3326,Z3326⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35665 ok35665)
